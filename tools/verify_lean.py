#!/usr/bin/env python3
"""Verify Lean 4 proof files using Lean's kernel environment and axiom collector.

Runs `tools/audit_env.lean` inside Lean (`lean --run` or `lake env lean --run`)
so imports, local declarations (theorems, defs, instances, abbrevs, axioms,
inductives, private helpers, and macros), sorry warnings, kernel types, and
axioms come directly from Lean's kernel environment rather than regex scraping
or stdout parsing.

In `--compiled` mode, up-to-date Lake `.olean` artifacts and `.trace` logs
(verified via `lake build --no-build`) are audited across bounded Lean batch
processes (`--compiled-batch-size`); stale, unbuilt, synthetic-trace, or
non-Lake files automatically fall back to source elaboration unless
`--require-compiled` is set (which fails Lake-managed files fast instead of
falling back while still allowing standalone non-Lake files).
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import dataclasses
import json
import os
import pathlib
import subprocess
import tempfile
import threading
import time
from typing import Iterable, Sequence

if __package__:
    from .concept_contract import audit_digest, concept_role, require_pairs
else:
    from concept_contract import audit_digest, concept_role, require_pairs

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
BROAD_IMPORTS = frozenset({"Mathlib", "FormalConjecturesUtil"})
AUDIT_SCRIPT = pathlib.Path(__file__).resolve().with_name("audit_env.lean")
MAX_FRESHNESS_PROBES = 32
DEFAULT_COMPILED_BATCH_SIZE = 64
DEFAULT_CLAIM_AUDIT_MAX_BYTES = 128_000
DEFAULT_CLAIM_EXPR_MAX_CHARS = 4_000


@dataclasses.dataclass(frozen=True)
class VerificationResult:
    file: str
    passed: bool
    mode: str
    lean_version: str | None
    wall_seconds: float
    exit_code: int
    theorems: tuple[str, ...]
    types: dict[str, str]
    axioms: dict[str, list[str]]
    disallowed_axioms: dict[str, list[str]]
    missing_axiom_reports: tuple[str, ...]
    broad_imports: tuple[str, ...]
    errors: tuple[str, ...]
    stdout: str
    stderr: str
    claim_bodies: dict[str, str] = dataclasses.field(default_factory=dict)
    claim_definitions: list[dict[str, object]] = dataclasses.field(default_factory=list)
    external_claim_deps: dict[str, list[str]] = dataclasses.field(default_factory=dict)


@dataclasses.dataclass(frozen=True)
class _CompiledCandidate:
    file_path: pathlib.Path
    resolved: pathlib.Path
    lake_root: pathlib.Path
    module: str
    olean_path: pathlib.Path
    trace_path: pathlib.Path


@dataclasses.dataclass(frozen=True)
class _FallbackDetail:
    error: str
    exit_code: int = 1
    wall_seconds: float = 0.0
    stdout: str = ""
    stderr: str = ""


def _decode_subprocess_output(data: str | bytes | None) -> str:
    if data is None:
        return ""
    if isinstance(data, bytes):
        return data.decode("utf-8", errors="replace")
    return data


def _compiled_failure_result(
    file_path: pathlib.Path,
    *,
    requested: tuple[str, ...],
    lean_version: str | None,
    error: str,
    wall_seconds: float = 0.0,
    exit_code: int = 1,
    stdout: str = "",
    stderr: str = "",
) -> VerificationResult:
    return VerificationResult(
        file=str(file_path),
        passed=False,
        mode="lake-compiled",
        lean_version=lean_version,
        wall_seconds=round(wall_seconds, 3),
        exit_code=exit_code,
        theorems=requested,
        types={},
        axioms={},
        disallowed_axioms={},
        missing_axiom_reports=requested,
        broad_imports=(),
        errors=(error,),
        stdout=stdout,
        stderr=stderr,
    )


def find_lake_root(file_path: pathlib.Path) -> pathlib.Path | None:
    """Walk parent directories to find a Lake project root."""
    for parent in file_path.resolve().parents:
        if (parent / "lakefile.toml").is_file() or (parent / "lakefile.lean").is_file():
            return parent
    return None


def _resolve_lake_module(
    resolved: pathlib.Path, lake_root: pathlib.Path
) -> tuple[str, pathlib.Path, pathlib.Path] | None:
    """Map a `.lean` path under `lake_root` to its Lake module name and artifacts."""
    try:
        rel = resolved.relative_to(lake_root)
    except ValueError:
        return None
    if rel.suffix != ".lean":
        return None
    parts = rel.with_suffix("").parts
    if not parts or any(not p or p.startswith(".") for p in parts):
        return None
    mod_name = ".".join(parts)
    lean_lib_dir = lake_root / ".lake" / "build" / "lib" / "lean"
    olean_path = lean_lib_dir.joinpath(*parts).with_suffix(".olean")
    trace_path = lean_lib_dir.joinpath(*parts).with_suffix(".trace")
    return mod_name, olean_path, trace_path


def _detect_spec_role(
    resolved: pathlib.Path, lake_root: pathlib.Path | None
) -> tuple[str | None, str | None]:
    """Use the same owner and role for source, batch and the review renderer."""
    if lake_root is None:
        return None, None
    try:
        rel = resolved.relative_to(lake_root).as_posix()
    except ValueError:
        return None, None
    pkg, role = _parse_results_pkg_role(rel)
    if pkg is None or role == "helper":
        return None, None
    if "/" in pkg:
        return f"concept_{role}", pkg
    return role, pkg


def _get_lean_version(cmd_prefix: list[str], cwd: pathlib.Path | None) -> str | None:
    try:
        proc = subprocess.run(
            [*cmd_prefix, "--version"],
            cwd=cwd,
            capture_output=True,
            text=True,
            timeout=30,
            check=False,
        )
    except (OSError, subprocess.TimeoutExpired):
        return None
    if proc.returncode != 0:
        return None
    first = proc.stdout.strip().splitlines()
    return first[0] if first else None


def _get_lean_version_cached(
    cmd_prefix: list[str],
    cwd: pathlib.Path | None,
    cache: dict[tuple[tuple[str, ...], pathlib.Path | None], str | None] | None,
    lock: threading.Lock | None,
) -> str | None:
    if cache is None:
        return _get_lean_version(cmd_prefix, cwd)
    key = (tuple(cmd_prefix), cwd)
    if lock is not None:
        with lock:
            if key in cache:
                return cache[key]
    elif key in cache:
        return cache[key]
    version = _get_lean_version(cmd_prefix, cwd)
    if lock is not None:
        with lock:
            cache[key] = version
    else:
        cache[key] = version
    return version


def _result_from_raw_report(
    file_path: pathlib.Path,
    raw_report: dict[str, object],
    *,
    requested: tuple[str, ...],
    allowed_axioms: frozenset[str],
    allow_broad_mathlib: bool,
    allow_no_theorems: bool,
    mode: str,
    lean_version: str | None,
    wall_seconds: float,
    exit_code: int,
    stdout: str,
    stderr: str,
) -> VerificationResult:
    errors: list[str] = []

    imports = tuple(str(x) for x in raw_report.get("imports", []))  # type: ignore[arg-type]
    broad_imports = tuple(imp for imp in imports if imp in BROAD_IMPORTS)
    if not broad_imports:
        broad_imports = tuple(str(x) for x in raw_report.get("broad_imports", []))  # type: ignore[arg-type]

    compile_ok = bool(raw_report.get("compile_ok", False))
    has_sorry_warning = bool(raw_report.get("has_sorry_warning", False))
    reported_theorems = tuple(str(x) for x in raw_report.get("theorems", []))  # type: ignore[arg-type]
    target_theorems = requested if requested else reported_theorems
    checked_types = {
        str(k): str(v) for k, v in dict(raw_report.get("types", {})).items()  # type: ignore[arg-type]
    }
    raw_axioms = {
        str(k): [str(a) for a in v]
        for k, v in dict(raw_report.get("axioms", {})).items()  # type: ignore[arg-type]
    }
    local_disallowed_raw = {
        str(k): [str(a) for a in v]
        for k, v in dict(raw_report.get("local_disallowed_axioms", {})).items()  # type: ignore[arg-type]
    }
    claim_bodies = {
        str(k): str(v) for k, v in dict(raw_report.get("claim_bodies", {})).items()  # type: ignore[arg-type]
    }
    raw_claim_defs = raw_report.get("claim_definitions", [])
    claim_definitions = [
        dict(item) for item in raw_claim_defs if isinstance(item, dict)  # type: ignore[union-attr]
    ] if isinstance(raw_claim_defs, list) else []
    external_claim_deps = {
        str(k): [str(c) for c in v]
        for k, v in dict(raw_report.get("external_claim_deps", {})).items()  # type: ignore[arg-type]
    }
    spec_errors = [str(x) for x in raw_report.get("spec_errors", [])]  # type: ignore[arg-type]
    missing_list = [str(x) for x in raw_report.get("missing_requested", [])]  # type: ignore[arg-type]
    messages = [str(x) for x in raw_report.get("messages", [])]  # type: ignore[arg-type]
    if messages and not stderr.strip():
        stderr = "\n".join(messages) + "\n"

    if broad_imports and not allow_broad_mathlib:
        joined = ", ".join(broad_imports)
        errors.append(
            f"broad import not allowed ({joined}); use targeted Mathlib.* imports "
            "or pass --allow-broad-mathlib"
        )
    else:
        if not compile_ok or exit_code != 0:
            errors.append(f"Lean exited with status {exit_code}")

        if has_sorry_warning:
            errors.append("Lean reported a declaration using sorry")

        if not target_theorems and not allow_no_theorems:
            errors.append("no non-private theorem or lemma declarations found")

    checked_axioms: dict[str, list[str]] = {}
    disallowed: dict[str, list[str]] = {}

    for name in target_theorems:
        if name not in raw_axioms:
            if name not in missing_list:
                missing_list.append(name)
            continue
        used = raw_axioms[name]
        checked_axioms[name] = used
        bad = [ax for ax in used if ax not in allowed_axioms]
        if bad:
            disallowed[name] = bad

    for decl_name, bad_axes in local_disallowed_raw.items():
        filtered = [ax for ax in bad_axes if ax not in allowed_axioms]
        if filtered:
            existing = disallowed.get(decl_name, [])
            merged = list(dict.fromkeys([*existing, *filtered]))
            disallowed[decl_name] = merged

    if not (broad_imports and not allow_broad_mathlib):
        if missing_list:
            errors.append("missing axiom report for: " + ", ".join(missing_list))
        for name, bad in disallowed.items():
            errors.append(f"{name} uses disallowed axioms: {', '.join(bad)}")
        errors.extend(spec_errors)

    return VerificationResult(
        file=str(file_path),
        passed=not errors,
        mode=mode,
        lean_version=lean_version,
        wall_seconds=wall_seconds,
        exit_code=exit_code,
        theorems=target_theorems,
        types=checked_types,
        axioms=checked_axioms,
        disallowed_axioms=disallowed,
        missing_axiom_reports=tuple(missing_list),
        broad_imports=broad_imports,
        errors=tuple(errors),
        stdout=stdout,
        stderr=stderr,
        claim_bodies=claim_bodies,
        claim_definitions=claim_definitions,
        external_claim_deps=external_claim_deps,
    )


def _verify_file_source(
    file_path: pathlib.Path,
    *,
    requested: tuple[str, ...],
    allowed_axioms: frozenset[str],
    allow_broad_mathlib: bool,
    allow_no_theorems: bool,
    standalone: bool,
    lean_bin: str,
    lake_bin: str,
    timeout_seconds: int,
    audit_script: pathlib.Path,
    version_cache: dict[tuple[tuple[str, ...], pathlib.Path | None], str | None] | None = None,
    version_lock: threading.Lock | None = None,
) -> VerificationResult:
    resolved = file_path.resolve()
    lake_root = None if standalone else find_lake_root(resolved)
    if lake_root is not None:
        cmd_prefix = [lake_bin, "env", lean_bin]
        mode = "lake"
        cwd = lake_root
    else:
        cmd_prefix = [lean_bin]
        mode = "standalone"
        cwd = resolved.parent

    errors: list[str] = []
    if not resolved.is_file():
        errors.append(f"Lean file not found: {file_path}")
    if not audit_script.is_file():
        errors.append(f"Lean auditor script not found: {audit_script}")

    if errors:
        return VerificationResult(
            file=str(file_path),
            passed=False,
            mode=mode,
            lean_version=None,
            wall_seconds=0.0,
            exit_code=-1,
            theorems=requested,
            types={},
            axioms={},
            disallowed_axioms={},
            missing_axiom_reports=requested,
            broad_imports=(),
            errors=tuple(errors),
            stdout="",
            stderr="",
        )

    lean_version = _get_lean_version_cached(cmd_prefix, cwd, version_cache, version_lock)

    with tempfile.NamedTemporaryFile(
        mode="w",
        encoding="utf-8",
        suffix=".json",
        prefix="truth_mines_audit_",
        delete=False,
    ) as tmp:
        out_path = pathlib.Path(tmp.name)

    cmd = [*cmd_prefix, "--run", str(audit_script), str(resolved), str(out_path)]
    if allow_broad_mathlib:
        cmd.append("--allow-broad-mathlib")
    for name in requested:
        cmd.extend(["--theorem", name])
    if lake_root is not None:
        mod_info = _resolve_lake_module(resolved, lake_root)
        if mod_info is not None:
            cmd.extend(["--module", mod_info[0]])
        spec_role, spec_pkg = _detect_spec_role(resolved, lake_root)
        if spec_role is not None and spec_pkg is not None:
            cmd.extend(["--spec-role", spec_role, "--spec-pkg", spec_pkg])

    start = time.monotonic()
    exit_code = -1
    stdout = ""
    stderr = ""
    raw_report: dict[str, object] | None = None

    try:
        proc = subprocess.run(
            cmd,
            cwd=cwd,
            capture_output=True,
            text=True,
            timeout=timeout_seconds,
            check=False,
        )
        exit_code = proc.returncode
        stdout = proc.stdout
        stderr = proc.stderr
        if out_path.is_file():
            content = out_path.read_text(encoding="utf-8").strip()
            if content:
                raw_report = json.loads(content)
    except OSError as exc:
        errors.append(f"failed to run Lean verifier: {exc}")
    except subprocess.TimeoutExpired as exc:
        errors.append(f"Lean verification timed out after {timeout_seconds}s")
        stdout = exc.stdout.decode("utf-8", errors="replace") if isinstance(exc.stdout, bytes) else (exc.stdout or "")
        stderr = exc.stderr.decode("utf-8", errors="replace") if isinstance(exc.stderr, bytes) else (exc.stderr or "")
    except json.JSONDecodeError as exc:
        errors.append(f"malformed JSON from Lean auditor: {exc}")
    finally:
        try:
            out_path.unlink()
        except OSError:
            pass

    wall_seconds = round(time.monotonic() - start, 3)

    if raw_report is None:
        if not errors:
            errors.append(f"Lean auditor produced no report (exit status {exit_code})")
        return VerificationResult(
            file=str(file_path),
            passed=False,
            mode=mode,
            lean_version=lean_version,
            wall_seconds=wall_seconds,
            exit_code=exit_code,
            theorems=requested,
            types={},
            axioms={},
            disallowed_axioms={},
            missing_axiom_reports=requested,
            broad_imports=(),
            errors=tuple(errors),
            stdout=stdout,
            stderr=stderr,
        )

    return _result_from_raw_report(
        file_path,
        raw_report,
        requested=requested,
        allowed_axioms=allowed_axioms,
        allow_broad_mathlib=allow_broad_mathlib,
        allow_no_theorems=allow_no_theorems,
        mode=mode,
        lean_version=lean_version,
        wall_seconds=wall_seconds,
        exit_code=exit_code,
        stdout=stdout,
        stderr=stderr,
    )


def verify_file(
    file_path: pathlib.Path,
    *,
    theorems: Iterable[str] | None = None,
    allowed_axioms: frozenset[str] = ALLOWED_AXIOMS,
    allow_broad_mathlib: bool = False,
    allow_no_theorems: bool = True,
    standalone: bool = False,
    lean_bin: str = "lean",
    lake_bin: str = "lake",
    timeout_seconds: int = 300,
    audit_script: pathlib.Path = AUDIT_SCRIPT,
) -> VerificationResult:
    """Compile and audit a single Lean 4 file via Lean's kernel environment."""
    requested = tuple(theorems) if theorems else ()
    return _verify_file_source(
        file_path,
        requested=requested,
        allowed_axioms=allowed_axioms,
        allow_broad_mathlib=allow_broad_mathlib,
        allow_no_theorems=allow_no_theorems,
        standalone=standalone,
        lean_bin=lean_bin,
        lake_bin=lake_bin,
        timeout_seconds=timeout_seconds,
        audit_script=audit_script,
    )


def _check_modules_up_to_date(
    lake_root: pathlib.Path,
    lake_bin: str,
    modules: list[str],
    timeout_seconds: int,
) -> tuple[bool, str | None]:
    """Return `(up_to_date, fatal_reason)` from `lake build --no-build <modules...>`."""
    if not modules:
        return True, None
    try:
        proc = subprocess.run(
            [lake_bin, "build", "--no-build", *modules],
            cwd=lake_root,
            capture_output=True,
            text=True,
            timeout=timeout_seconds,
            check=False,
        )
    except subprocess.TimeoutExpired:
        return False, f"freshness check `lake build --no-build` timed out after {timeout_seconds}s"
    except OSError as exc:
        return False, f"freshness check `lake build --no-build` failed to run: {exc}"
    return proc.returncode == 0, None


def _partition_fresh_modules(
    lake_root: pathlib.Path,
    lake_bin: str,
    candidates: list[_CompiledCandidate],
    timeout_seconds: int,
    *,
    max_probes: int = MAX_FRESHNESS_PROBES,
) -> tuple[list[_CompiledCandidate], list[_CompiledCandidate], dict[pathlib.Path, str]]:
    """Certify up-to-date modules via `lake build --no-build`, isolating stale ones by bisection."""
    probes_used = 0
    fatal_reason: str | None = None
    stale_reasons: dict[pathlib.Path, str] = {}

    def split(
        items: list[_CompiledCandidate],
    ) -> tuple[list[_CompiledCandidate], list[_CompiledCandidate]]:
        nonlocal probes_used, fatal_reason
        if not items:
            return [], []
        if fatal_reason is not None:
            for item in items:
                stale_reasons.setdefault(item.resolved, fatal_reason)
            return [], list(items)
        if probes_used >= max_probes:
            for item in items:
                stale_reasons.setdefault(
                    item.resolved,
                    f"could not certify freshness for module {item.module}: "
                    f"exceeded maximum `lake build --no-build` probes ({max_probes})",
                )
            return [], list(items)
        probes_used += 1
        ok, fatal = _check_modules_up_to_date(
            lake_root, lake_bin, [c.module for c in items], timeout_seconds
        )
        if fatal is not None:
            fatal_reason = fatal
            for item in items:
                stale_reasons.setdefault(item.resolved, fatal)
            return [], list(items)
        if ok:
            return list(items), []
        if len(items) == 1:
            stale_reasons[items[0].resolved] = (
                f"compiled Lake artifacts for module {items[0].module} are stale or unbuilt "
                "(`lake build --no-build` failed)"
            )
            return [], list(items)
        mid = len(items) // 2
        fresh_l, stale_l = split(items[:mid])
        fresh_r, stale_r = split(items[mid:])
        return fresh_l + fresh_r, stale_l + stale_r

    fresh, stale = split(candidates)
    return fresh, stale, stale_reasons


def _run_compiled_batch(
    lake_root: pathlib.Path,
    batch: list[_CompiledCandidate],
    *,
    requested: tuple[str, ...],
    allowed_axioms: frozenset[str],
    allow_broad_mathlib: bool,
    allow_no_theorems: bool,
    lean_bin: str,
    lake_bin: str,
    timeout_seconds: int,
    audit_script: pathlib.Path,
    lean_version: str | None,
    _timeout_splits_remaining: list[int] | None = None,
    _oom_splits_remaining: list[int] | None = None,
) -> tuple[
    dict[pathlib.Path, VerificationResult],
    list[_CompiledCandidate],
    dict[pathlib.Path, _FallbackDetail],
]:
    """Audit a batch of certified-fresh Lake modules, bisecting on import collision, timeout, or OOM/signal kill."""
    if not batch:
        return {}, [], {}

    timeout_budget = (
        _timeout_splits_remaining
        if _timeout_splits_remaining is not None
        else [max(8, (len(batch) - 1).bit_length() * 2)]
    )
    oom_budget = _oom_splits_remaining if _oom_splits_remaining is not None else [len(batch)]

    manifest_items = []
    for c in batch:
        item: dict[str, object] = {
            "file": str(c.resolved),
            "module": c.module,
            "olean": str(c.olean_path),
            "trace": str(c.trace_path),
        }
        spec_role, spec_pkg = _detect_spec_role(c.resolved, lake_root)
        if spec_role is not None and spec_pkg is not None:
            item["spec_role"] = spec_role
            item["spec_pkg"] = spec_pkg
        manifest_items.append(item)

    with tempfile.NamedTemporaryFile(
        mode="w",
        encoding="utf-8",
        suffix=".json",
        prefix="truth_mines_manifest_",
        delete=False,
    ) as m_tmp:
        manifest_path = pathlib.Path(m_tmp.name)
        json.dump(manifest_items, m_tmp)

    with tempfile.NamedTemporaryFile(
        mode="w",
        encoding="utf-8",
        suffix=".json",
        prefix="truth_mines_batch_audit_",
        delete=False,
    ) as o_tmp:
        out_path = pathlib.Path(o_tmp.name)

    cmd = [
        lake_bin,
        "env",
        lean_bin,
        "--run",
        str(audit_script),
        "--compiled-batch",
        str(manifest_path),
        str(out_path),
    ]
    if allow_broad_mathlib:
        cmd.append("--allow-broad-mathlib")
    for name in requested:
        cmd.extend(["--theorem", name])

    start = time.monotonic()
    raw_batch: dict[str, object] | None = None
    fatal_exec = False
    timed_out = False
    exec_error: str | None = None
    exit_code = 1
    stdout = ""
    stderr = ""

    try:
        proc = subprocess.run(
            cmd,
            cwd=lake_root,
            capture_output=True,
            text=True,
            timeout=timeout_seconds,
            check=False,
        )
        exit_code = proc.returncode
        stdout = proc.stdout
        stderr = proc.stderr
        if out_path.is_file():
            content = out_path.read_text(encoding="utf-8").strip()
            if content:
                parsed = json.loads(content)
                if isinstance(parsed, dict):
                    raw_batch = parsed
        if proc.returncode not in (0, 1, 3):
            raw_batch = None
            exec_error = f"compiled batch audit exited with unexpected status {proc.returncode}"
        elif raw_batch is None:
            exec_error = f"compiled batch audit produced no valid JSON report (exit code {proc.returncode})"
    except subprocess.TimeoutExpired as exc:
        timed_out = True
        exit_code = -1
        stdout = _decode_subprocess_output(exc.stdout)
        stderr = _decode_subprocess_output(exc.stderr)
        exec_error = f"compiled batch audit timed out after {timeout_seconds}s"
        raw_batch = None
    except OSError as exc:
        fatal_exec = True
        exit_code = -1
        exec_error = f"failed to run compiled batch audit: {exc}"
        raw_batch = None
    except json.JSONDecodeError as exc:
        fatal_exec = True
        exec_error = f"invalid JSON from compiled batch audit: {exc}"
        raw_batch = None
    finally:
        for tmp_path in (manifest_path, out_path):
            try:
                tmp_path.unlink()
            except OSError:
                pass

    batch_wall = time.monotonic() - start
    resolved_map: dict[pathlib.Path, VerificationResult] = {}
    fallback: list[_CompiledCandidate] = []
    fallback_details: dict[pathlib.Path, _FallbackDetail] = {}
    unresolved: list[_CompiledCandidate] = []

    results_obj = raw_batch.get("results") if raw_batch is not None else None
    results_dict: dict[str, object] = results_obj if isinstance(results_obj, dict) else {}
    has_import_collision = raw_batch is not None and "batch_error" in raw_batch

    handled_count = sum(
        1
        for c in batch
        if isinstance(results_dict.get(str(c.resolved)), dict)
        and not bool(results_dict[str(c.resolved)].get("fallback_to_source", False))  # type: ignore[union-attr]
    )
    per_file_wall = round(batch_wall / max(1, handled_count), 3)

    for c in batch:
        entry = results_dict.get(str(c.resolved))
        if not isinstance(entry, dict):
            unresolved.append(c)
            continue
        if bool(entry.get("fallback_to_source", False)):
            fallback.append(c)
            fallback_details[c.resolved] = _FallbackDetail(
                error=(
                    f"compiled audit requested source fallback for module {c.module} "
                    "(synthetic or invalid .trace, .olean mismatch, or header parse error)"
                ),
                exit_code=1,
                wall_seconds=round(batch_wall / max(1, len(batch)), 3),
                stdout=stdout,
                stderr=stderr,
            )
            continue
        compile_ok = bool(entry.get("compile_ok", False))
        resolved_map[c.resolved] = _result_from_raw_report(
            c.file_path,
            entry,
            requested=requested,
            allowed_axioms=allowed_axioms,
            allow_broad_mathlib=allow_broad_mathlib,
            allow_no_theorems=allow_no_theorems,
            mode="lake-compiled",
            lean_version=lean_version,
            wall_seconds=per_file_wall,
            exit_code=0 if compile_ok else 1,
            stdout="",
            stderr="",
        )

    if unresolved:
        oom_or_signal = (not timed_out) and (not fatal_exec) and exit_code in (-9, 137)
        should_split_collision = has_import_collision and not fatal_exec and len(unresolved) > 1
        should_split_timeout = timed_out and len(unresolved) > 1 and timeout_budget[0] > 0
        should_split_oom = oom_or_signal and len(unresolved) > 1 and oom_budget[0] > 0
        if should_split_collision or should_split_timeout or should_split_oom:
            if should_split_timeout:
                timeout_budget[0] -= 1
            elif should_split_oom:
                oom_budget[0] -= 1
            mid = len(unresolved) // 2
            res_l, fb_l, det_l = _run_compiled_batch(
                lake_root,
                unresolved[:mid],
                requested=requested,
                allowed_axioms=allowed_axioms,
                allow_broad_mathlib=allow_broad_mathlib,
                allow_no_theorems=allow_no_theorems,
                lean_bin=lean_bin,
                lake_bin=lake_bin,
                timeout_seconds=timeout_seconds,
                audit_script=audit_script,
                lean_version=lean_version,
                _timeout_splits_remaining=timeout_budget,
                _oom_splits_remaining=oom_budget,
            )
            res_r, fb_r, det_r = _run_compiled_batch(
                lake_root,
                unresolved[mid:],
                requested=requested,
                allowed_axioms=allowed_axioms,
                allow_broad_mathlib=allow_broad_mathlib,
                allow_no_theorems=allow_no_theorems,
                lean_bin=lean_bin,
                lake_bin=lake_bin,
                timeout_seconds=timeout_seconds,
                audit_script=audit_script,
                lean_version=lean_version,
                _timeout_splits_remaining=timeout_budget,
                _oom_splits_remaining=oom_budget,
            )
            resolved_map.update(res_l)
            resolved_map.update(res_r)
            fallback.extend(fb_l)
            fallback.extend(fb_r)
            fallback_details.update(det_l)
            fallback_details.update(det_r)
        else:
            per_unresolved_wall = round(batch_wall / max(1, len(unresolved)), 3)
            for c in unresolved:
                fallback.append(c)
                if exec_error is not None:
                    reason = exec_error
                elif has_import_collision:
                    batch_err = str(raw_batch.get("batch_error", "")).strip() if raw_batch else ""
                    reason = (
                        f"compiled batch audit failed to load module {c.module}: {batch_err}"
                        if batch_err
                        else f"compiled batch audit failed to load module {c.module}"
                    )
                else:
                    reason = f"compiled batch audit omitted result for module {c.module}"
                fallback_details[c.resolved] = _FallbackDetail(
                    error=reason,
                    exit_code=exit_code,
                    wall_seconds=per_unresolved_wall,
                    stdout=stdout,
                    stderr=stderr,
                )

    return resolved_map, fallback, fallback_details


def verify_files(
    file_paths: Iterable[pathlib.Path],
    *,
    theorems: Iterable[str] | None = None,
    allowed_axioms: frozenset[str] = ALLOWED_AXIOMS,
    allow_broad_mathlib: bool = False,
    allow_no_theorems: bool = True,
    standalone: bool = False,
    compiled: bool = False,
    require_compiled: bool = False,
    compiled_batch_size: int = DEFAULT_COMPILED_BATCH_SIZE,
    jobs: int = 1,
    lean_bin: str = "lean",
    lake_bin: str = "lake",
    timeout_seconds: int = 300,
    audit_script: pathlib.Path = AUDIT_SCRIPT,
) -> list[VerificationResult]:
    """Verify multiple Lean 4 files, preserving input order.

    When `compiled=True` (or `require_compiled=True`), certified up-to-date Lake
    modules are audited across bounded batches (`compiled_batch_size`) via
    `.olean` + `.trace`. By default, stale, unbuilt, synthetic-trace, or
    non-Lake files fall back to source elaboration. When `require_compiled=True`,
    Lake-managed files fail fast instead of falling back to source elaboration,
    while standalone non-Lake files still verify in standalone mode.
    """
    paths = list(file_paths)
    if jobs < 1:
        raise ValueError("jobs must be >= 1")
    if compiled_batch_size < 1:
        raise ValueError("compiled_batch_size must be >= 1")
    if require_compiled and standalone:
        raise ValueError("require_compiled cannot be combined with standalone")
    if not paths:
        return []

    requested = tuple(theorems) if theorems else ()
    results: list[VerificationResult | None] = [None] * len(paths)
    version_cache: dict[tuple[tuple[str, ...], pathlib.Path | None], str | None] = {}
    version_lock = threading.Lock()
    source_indices: list[int] = []
    use_compiled = compiled or require_compiled

    if use_compiled and not standalone:
        if not audit_script.is_file():
            for idx, path in enumerate(paths):
                resolved = path.resolve()
                if require_compiled and resolved.is_file() and find_lake_root(resolved) is not None:
                    results[idx] = _compiled_failure_result(
                        path,
                        requested=requested,
                        lean_version=None,
                        error=f"missing audit script: {audit_script}",
                    )
                else:
                    source_indices.append(idx)
        else:
            by_root: dict[pathlib.Path, list[_CompiledCandidate]] = {}
            seen_by_root: dict[pathlib.Path, set[pathlib.Path]] = {}
            candidate_indices: dict[pathlib.Path, list[int]] = {}

            for idx, path in enumerate(paths):
                resolved = path.resolve()
                if not resolved.is_file():
                    source_indices.append(idx)
                    continue
                lake_root = find_lake_root(resolved)
                if lake_root is None:
                    source_indices.append(idx)
                    continue
                mod_info = _resolve_lake_module(resolved, lake_root)
                if mod_info is None:
                    if require_compiled:
                        results[idx] = _compiled_failure_result(
                            path,
                            requested=requested,
                            lean_version=None,
                            error=f"cannot map Lake file to a compiled module: {path}",
                        )
                    else:
                        source_indices.append(idx)
                    continue
                mod_name, olean_path, trace_path = mod_info
                missing_artifacts = [
                    label
                    for label, artifact_path in ((".olean", olean_path), (".trace", trace_path))
                    if not artifact_path.is_file()
                ]
                if missing_artifacts:
                    if require_compiled:
                        results[idx] = _compiled_failure_result(
                            path,
                            requested=requested,
                            lean_version=None,
                            error=(
                                f"compiled Lake artifact(s) missing for module {mod_name} "
                                f"({', '.join(missing_artifacts)}); build with lake before "
                                "verifying with --require-compiled"
                            ),
                        )
                    else:
                        source_indices.append(idx)
                    continue
                candidate_indices.setdefault(resolved, []).append(idx)
                seen = seen_by_root.setdefault(lake_root, set())
                if resolved not in seen:
                    seen.add(resolved)
                    by_root.setdefault(lake_root, []).append(
                        _CompiledCandidate(
                            file_path=path,
                            resolved=resolved,
                            lake_root=lake_root,
                            module=mod_name,
                            olean_path=olean_path,
                            trace_path=trace_path,
                        )
                    )

            for lake_root, candidates in by_root.items():
                fresh, stale, stale_reasons = _partition_fresh_modules(
                    lake_root, lake_bin, candidates, timeout_seconds
                )
                for c in stale:
                    if require_compiled:
                        reason = stale_reasons.get(
                            c.resolved,
                            f"compiled Lake artifacts for module {c.module} are not up to date",
                        )
                        for idx in candidate_indices[c.resolved]:
                            results[idx] = _compiled_failure_result(
                                paths[idx],
                                requested=requested,
                                lean_version=None,
                                error=reason,
                            )
                    else:
                        source_indices.extend(candidate_indices[c.resolved])

                if not fresh:
                    continue

                lean_version = _get_lean_version_cached(
                    [lake_bin, "env", lean_bin], lake_root, version_cache, version_lock
                )
                for start in range(0, len(fresh), compiled_batch_size):
                    chunk = fresh[start : start + compiled_batch_size]
                    compiled_results, batch_fallback, fallback_details = _run_compiled_batch(
                        lake_root,
                        chunk,
                        requested=requested,
                        allowed_axioms=allowed_axioms,
                        allow_broad_mathlib=allow_broad_mathlib,
                        allow_no_theorems=allow_no_theorems,
                        lean_bin=lean_bin,
                        lake_bin=lake_bin,
                        timeout_seconds=timeout_seconds,
                        audit_script=audit_script,
                        lean_version=lean_version,
                    )
                    for resolved, res in compiled_results.items():
                        for idx in candidate_indices[resolved]:
                            results[idx] = dataclasses.replace(res, file=str(paths[idx]))
                    for c in batch_fallback:
                        if require_compiled:
                            detail = fallback_details.get(c.resolved)
                            for idx in candidate_indices[c.resolved]:
                                results[idx] = _compiled_failure_result(
                                    paths[idx],
                                    requested=requested,
                                    lean_version=lean_version,
                                    error=(
                                        detail.error
                                        if detail is not None
                                        else f"compiled batch audit fell back for module {c.module}"
                                    ),
                                    wall_seconds=detail.wall_seconds if detail is not None else 0.0,
                                    exit_code=detail.exit_code if detail is not None else 1,
                                    stdout=detail.stdout if detail is not None else "",
                                    stderr=detail.stderr if detail is not None else "",
                                )
                        else:
                            source_indices.extend(candidate_indices[c.resolved])
    else:
        source_indices = list(range(len(paths)))

    source_indices = sorted(set(source_indices))

    if source_indices:
        def run_one(idx: int) -> tuple[int, VerificationResult]:
            return idx, _verify_file_source(
                paths[idx],
                requested=requested,
                allowed_axioms=allowed_axioms,
                allow_broad_mathlib=allow_broad_mathlib,
                allow_no_theorems=allow_no_theorems,
                standalone=standalone,
                lean_bin=lean_bin,
                lake_bin=lake_bin,
                timeout_seconds=timeout_seconds,
                audit_script=audit_script,
                version_cache=version_cache,
                version_lock=version_lock,
            )

        if jobs == 1 or len(source_indices) <= 1:
            for idx in source_indices:
                _, res = run_one(idx)
                results[idx] = res
        else:
            # Prime version cache once per unique (cmd_prefix, cwd) before fanning out.
            for idx in source_indices:
                resolved = paths[idx].resolve()
                if resolved.is_file() and audit_script.is_file():
                    lake_root = None if standalone else find_lake_root(resolved)
                    cmd_prefix = [lake_bin, "env", lean_bin] if lake_root is not None else [lean_bin]
                    cwd = lake_root if lake_root is not None else resolved.parent
                    _get_lean_version_cached(cmd_prefix, cwd, version_cache, version_lock)
            with ThreadPoolExecutor(max_workers=min(jobs, len(source_indices))) as pool:
                for idx, res in pool.map(run_one, source_indices):
                    results[idx] = res

    final_results: list[VerificationResult] = []
    for path, res in zip(paths, results, strict=True):
        if res is None:
            raise RuntimeError(f"internal error: verification result missing for {path}")
        final_results.append(res)
    return final_results




def _normalize_claim_audit_path(file_path: str, base_dir: pathlib.Path | None = None) -> str:
    raw = str(file_path or "").strip()
    if not raw:
        return ""
    p = pathlib.Path(raw)
    if base_dir is not None:
        try:
            resolved_base = base_dir.resolve()
            resolved_p = p.resolve() if p.is_absolute() else (resolved_base / p).resolve()
            if resolved_p.is_relative_to(resolved_base):
                return resolved_p.relative_to(resolved_base).as_posix()
        except OSError:
            pass
    posix = raw.replace("\\", "/")
    while posix.startswith("./"):
        posix = posix[2:]
    return posix


def _parse_results_pkg_role(rel_path: str) -> tuple[str | None, str | None]:
    concept = concept_role(rel_path)
    if concept is not None:
        pkg = concept.owner.removeprefix("TruthMines.").replace(".", "/")
        return pkg, {"Statement": "statement", "Theorem": "solution", "Proof": "helper"}[concept.kind]
    parts = pathlib.PurePosixPath(rel_path).parts
    if len(parts) < 4 or parts[0] != "TruthMines" or parts[1] != "Results":
        return None, None
    pkg = parts[2]
    if len(parts) == 4 and parts[3] == "Statement.lean":
        return pkg, "statement"
    if len(parts) == 4 and parts[3] == "Solution.lean":
        return pkg, "solution"
    if len(parts) >= 5 and parts[3] == "Statement" and parts[-1].endswith(".lean"):
        return pkg, "statement_sub"
    return pkg, "helper"


def _package_root(pkg: str) -> str:
    return f"TruthMines/{pkg}" if "/" in pkg else f"TruthMines/Results/{pkg}"


def _claim_short_name(pkg: str, decl_name: str) -> tuple[str, str, str]:
    sol_prefix = _package_root(pkg).replace("/", ".") + "."
    claim_prefix = sol_prefix + "Claim."
    if decl_name.startswith(claim_prefix):
        short = decl_name[len(claim_prefix):]
    elif decl_name.startswith(sol_prefix):
        short = decl_name[len(sol_prefix):]
    else:
        short = decl_name.rsplit(".", 1)[-1]
    return short, f"{claim_prefix}{short}", f"{sol_prefix}{short}"


def _truncate_expr(text: str, max_chars: int) -> str:
    cleaned = " ".join(str(text).split())
    if max_chars <= 0 or len(cleaned) <= max_chars:
        return cleaned
    suffix = " ... [truncated; see full source or claim-audit.json]"
    keep = max(16, max_chars - len(suffix))
    return cleaned[:keep].rstrip() + suffix


def build_claim_audit_data(
    results: Sequence[dict[str, object]],
    *,
    changed_files: Sequence[str] | None = None,
    downstream_files: Sequence[str] | None = None,
    smoke_only: bool = False,
    extra_downstream_summary: dict[str, object] | None = None,
    base_dir: pathlib.Path | None = None,
) -> dict[str, object]:
    """Build a deduplicated, structured kernel-expanded claim audit payload."""
    normalized_results: list[tuple[str, dict[str, object]]] = []
    seen_paths: dict[str, int] = {}
    for item in results:
        rel = _normalize_claim_audit_path(str(item.get("file", "")), base_dir=base_dir)
        if not rel:
            continue
        if rel in seen_paths:
            prev_idx = seen_paths[rel]
            prev = normalized_results[prev_idx][1]
            prev_score = (
                len(prev.get("claim_bodies") or {}),
                len(prev.get("claim_definitions") or []),
                len(prev.get("theorems") or []),
            )
            cur_score = (
                len(item.get("claim_bodies") or {}),
                len(item.get("claim_definitions") or []),
                len(item.get("theorems") or []),
            )
            if cur_score > prev_score:
                normalized_results[prev_idx] = (rel, item)
        else:
            seen_paths[rel] = len(normalized_results)
            normalized_results.append((rel, item))

    if changed_files is None:
        changed_set = {rel for rel, _ in normalized_results}
    else:
        changed_set = {
            norm
            for f in changed_files
            if (norm := _normalize_claim_audit_path(str(f), base_dir=base_dir))
        }

    changed_results_pkgs: set[str] = set()
    for rel in changed_set:
        pkg, _role = _parse_results_pkg_role(rel)
        if pkg is not None:
            changed_results_pkgs.add(pkg)

    pkg_items: dict[str, list[tuple[str, str, bool, dict[str, object]]]] = {}
    other_files: list[dict[str, object]] = []
    ds_files = 0
    ds_theorems = 0
    ds_failed = 0
    ds_failed_files: list[str] = []
    lean_versions: list[str] = []
    modes: dict[str, int] = {}

    for rel, item in sorted(normalized_results, key=lambda pair: pair[0]):
        lv = item.get("lean_version")
        if isinstance(lv, str) and lv.strip() and lv.strip() not in lean_versions:
            lean_versions.append(lv.strip())
        mode = str(item.get("mode", "unknown"))
        modes[mode] = modes.get(mode, 0) + 1

        is_changed = rel in changed_set
        pkg, role = _parse_results_pkg_role(rel)
        include_pkg_detail = (
            pkg is not None
            and (is_changed or ((pkg in changed_results_pkgs or "/" in pkg) and role in ("statement", "solution")))
        )
        if include_pkg_detail and pkg is not None and role is not None:
            pkg_items.setdefault(pkg, []).append((rel, role, not is_changed, item))
        elif is_changed:
            theorems = [str(t) for t in (item.get("theorems") or [])]
            types = {str(k): str(v) for k, v in dict(item.get("types") or {}).items()}
            axioms = {
                str(k): [str(a) for a in v]
                for k, v in dict(item.get("axioms") or {}).items()
            }
            disallowed = {
                str(k): [str(a) for a in v]
                for k, v in dict(item.get("disallowed_axioms") or {}).items()
            }
            errors = [str(e) for e in (item.get("errors") or [])]
            other_files.append(
                {
                    "file": rel,
                    "passed": bool(item.get("passed", False)),
                    "mode": mode,
                    "theorems": theorems,
                    "types": types,
                    "axioms": axioms,
                    "disallowed_axioms": disallowed,
                    "errors": errors,
                }
            )
        else:
            ds_files += 1
            ds_theorems += len(item.get("theorems") or [])
            if not bool(item.get("passed", False)):
                ds_failed += 1
                ds_failed_files.append(rel)

    if extra_downstream_summary:
        ds_files += int(extra_downstream_summary.get("files", 0) or 0)
        ds_theorems += int(extra_downstream_summary.get("theorems", 0) or 0)
        ds_failed += int(extra_downstream_summary.get("failed", 0) or 0)
        for ff in extra_downstream_summary.get("failed_files", []) or []:
            norm_ff = _normalize_claim_audit_path(str(ff), base_dir=base_dir)
            if norm_ff and norm_ff not in ds_failed_files:
                ds_failed_files.append(norm_ff)

    results_packages: list[dict[str, object]] = []
    for pkg in sorted(pkg_items):
        entries = pkg_items[pkg]
        audited_files: list[dict[str, object]] = []
        other_changed_pkg_files: list[str] = []
        claims_by_short: dict[str, dict[str, object]] = {}
        defs_by_key: dict[tuple[str, str, str], dict[str, object]] = {}
        ext_deps_map: dict[str, set[str]] = {}

        for rel, role, from_downstream, item in sorted(entries, key=lambda e: e[0]):
            errors = [str(e) for e in (item.get("errors") or [])]
            passed = bool(item.get("passed", False))
            mode = str(item.get("mode", "unknown"))
            if role in ("statement", "solution", "statement_sub"):
                audited_files.append(
                    {
                        "file": rel,
                        "role": role,
                        "passed": passed,
                        "mode": mode,
                        "from_downstream": from_downstream,
                        "errors": errors,
                    }
                )
            else:
                other_changed_pkg_files.append(rel)
                if errors or not passed:
                    audited_files.append(
                        {
                            "file": rel,
                            "role": role,
                            "passed": passed,
                            "mode": mode,
                            "from_downstream": from_downstream,
                            "errors": errors,
                        }
                    )

            if role not in ("statement", "solution"):
                continue

            raw_bodies = dict(item.get("claim_bodies") or {})
            raw_theorems = [str(t) for t in (item.get("theorems") or [])]
            raw_axioms = {
                str(k): [str(a) for a in v]
                for k, v in dict(item.get("axioms") or {}).items()
            }
            raw_disallowed = {
                str(k): [str(a) for a in v]
                for k, v in dict(item.get("disallowed_axioms") or {}).items()
            }

            if role == "statement":
                for decl_name, body in raw_bodies.items():
                    short, claim_full, sol_full = _claim_short_name(pkg, str(decl_name))
                    rec = claims_by_short.setdefault(
                        short,
                        {
                            "short_name": short,
                            "claim_name": claim_full,
                            "theorem_name": sol_full,
                            "proved": False,
                            "axioms": [],
                            "disallowed_axioms": [],
                            "body": "",
                        },
                    )
                    if str(body).strip():
                        rec["body"] = str(body)
            elif role == "solution":
                all_sol_names = list(dict.fromkeys([*raw_theorems, *[str(k) for k in raw_bodies.keys()]]))
                for decl_name in all_sol_names:
                    short, claim_full, sol_full = _claim_short_name(pkg, decl_name)
                    rec = claims_by_short.setdefault(
                        short,
                        {
                            "short_name": short,
                            "claim_name": claim_full,
                            "theorem_name": sol_full,
                            "proved": False,
                            "axioms": [],
                            "disallowed_axioms": [],
                            "body": "",
                        },
                    )
                    if decl_name in raw_theorems:
                        rec["theorem_name"] = decl_name
                        rec["proved"] = passed and (decl_name not in raw_disallowed)
                        rec["axioms"] = list(raw_axioms.get(decl_name, []))
                        rec["disallowed_axioms"] = list(raw_disallowed.get(decl_name, []))
                    if decl_name in raw_bodies and str(raw_bodies[decl_name]).strip() and not rec["body"]:
                        rec["body"] = str(raw_bodies[decl_name])

            for defn in item.get("claim_definitions") or []:
                if not isinstance(defn, dict):
                    continue
                dmod = str(defn.get("module", ""))
                dkind = str(defn.get("kind", "def"))
                dname = str(defn.get("name", ""))
                key = (dmod, dkind, dname)
                if key not in defs_by_key:
                    defs_by_key[key] = dict(defn)

            for mod_name, consts in dict(item.get("external_claim_deps") or {}).items():
                bucket = ext_deps_map.setdefault(str(mod_name), set())
                for c in consts or []:
                    bucket.add(str(c))

        sorted_defs = [
            defs_by_key[k]
            for k in sorted(defs_by_key, key=lambda key: (key[0], key[2], key[1]))
        ]
        sorted_ext_deps = {
            mod_name: sorted(consts)
            for mod_name, consts in sorted(ext_deps_map.items())
        }
        results_packages.append(
            {
                "package": pkg,
                "files": audited_files,
                "other_changed_files": sorted(other_changed_pkg_files),
                "claims": [claims_by_short[k] for k in sorted(claims_by_short)],
                "claim_definitions": sorted_defs,
                "external_claim_deps": sorted_ext_deps,
            }
        )

    downstream_count = ds_files
    if downstream_files is not None:
        downstream_set = {
            norm
            for f in downstream_files
            if (norm := _normalize_claim_audit_path(str(f), base_dir=base_dir))
        }
        downstream_count = max(downstream_count, len(downstream_set - changed_set))

    has_content = (not smoke_only) and bool(results_packages or other_files or ds_failed_files)
    return {
        "schema_version": 1,
        "smoke_only": bool(smoke_only),
        "has_content": has_content,
        "summary": {
            "changed_files": len(changed_set) if not smoke_only else 0,
            "results_packages": len(results_packages),
            "other_changed_files": len(other_files),
            "downstream_files": ds_files,
            "downstream_total_declared": downstream_count,
            "downstream_theorems": ds_theorems,
            "downstream_failed": ds_failed,
            "lean_versions": lean_versions,
            "modes": dict(sorted(modes.items())),
        },
        "results_packages": results_packages,
        "other_files": other_files,
        "downstream": {
            "files": ds_files,
            "theorems": ds_theorems,
            "failed": ds_failed,
            "failed_files": sorted(ds_failed_files),
        },
    }


def _format_claim_def_lines(defn: dict[str, object], max_expr_chars: int) -> list[str]:
    kind = str(defn.get("kind", "def"))
    dname = str(defn.get("name", ""))
    dtype = _truncate_expr(str(defn.get("type", "")), max_expr_chars)
    if kind == "def":
        dval = _truncate_expr(str(defn.get("value", "")), max_expr_chars)
        return [f"def {dname} : {dtype} := {dval}"]
    if kind == "inductive":
        lines = [f"inductive {dname} : {dtype}"]
        ctors = defn.get("ctors", [])
        if isinstance(ctors, list):
            for ctor in ctors:
                if isinstance(ctor, dict):
                    cname = str(ctor.get("name", ""))
                    cty = _truncate_expr(str(ctor.get("type", "")), max_expr_chars)
                    lines.append(f"  | {cname} : {cty}")
        return lines
    return [f"{kind} {dname} : {dtype}"]


def render_claim_audit_markdown(
    audit_data: dict[str, object],
    *,
    max_bytes: int = DEFAULT_CLAIM_AUDIT_MAX_BYTES,
    max_expr_chars: int = DEFAULT_CLAIM_EXPR_MAX_CHARS,
) -> str:
    """Render a bounded, 1-page kernel-expanded Markdown Claim Audit View."""
    summary = dict(audit_data.get("summary") or {})
    results_packages = list(audit_data.get("results_packages") or [])
    other_files = list(audit_data.get("other_files") or [])
    downstream = dict(audit_data.get("downstream") or {})

    has_concepts = any(isinstance(item, dict) and "/" in str(item.get("package", ""))
                       for item in results_packages)
    lines: list[str] = ["# Kernel-Expanded Claim Audit View", ""]
    if audit := audit_data.get("concept_audit"):
        rev = audit["revision"]
        pr_head = rev.get("pr_head")
        head_label = (
            f"PR head `{pr_head}` (merge commit `{rev['head']}`)"
            if pr_head and pr_head != rev["head"]
            else f"head `{rev['head']}`"
        )
        lines.extend([f"Verified {head_label} against `{rev['base']}`, tree `{rev['tree']}`.",
                      "See `claim-audit.json` in the same artifact for the full declaration inventory.", ""])
    changed_n = int(summary.get("changed_files", 0) or 0)
    pkg_n = int(summary.get("results_packages", len(results_packages)) or 0)
    ds_files = int(downstream.get("files", 0) or 0)
    ds_thms = int(downstream.get("theorems", 0) or 0)
    ds_failed = int(downstream.get("failed", 0) or 0)
    modes = dict(summary.get("modes") or {})
    lean_versions = list(summary.get("lean_versions") or [])

    if audit_data.get("smoke_only"):
        lines.append("- Smoke-only Lean check (no repository `.lean` source files changed).")
    else:
        mode_str = ", ".join(f"`{k}={v}`" for k, v in sorted(modes.items())) or "n/a"
        scope_parts = [f"`{changed_n}` changed file(s)"]
        if pkg_n:
            label = "audited package(s)" if has_concepts else "`Results/` package(s)"
            scope_parts.append(f"`{pkg_n}` {label}")
        if ds_files:
            ds_status = "all passed" if ds_failed == 0 else f"{ds_failed} FAILED"
            scope_parts.append(f"`{ds_files}` downstream file(s) / `{ds_thms}` theorem(s) ({ds_status})")
        lines.append(f"- Scope: {' · '.join(scope_parts)}")
        ver_str = f"`{lean_versions[0]}`" if lean_versions else "n/a"
        lines.append(f"- Lean: {ver_str} · Modes: {mode_str}")
    lines.append("")

    def _pkg_is_changed(pkg_obj: dict[str, object]) -> bool:
        if pkg_obj.get("other_changed_files"):
            return True
        return any(
            isinstance(fobj, dict) and not fobj.get("from_downstream")
            for fobj in (pkg_obj.get("files") or [])
        )

    def _pkg_has_failure(pkg_obj: dict[str, object]) -> bool:
        return any(
            isinstance(fobj, dict) and (not fobj.get("passed") or bool(fobj.get("errors")))
            for fobj in (pkg_obj.get("files") or [])
        )

    dict_packages = [p for p in results_packages if isinstance(p, dict)]
    changed_pkgs = [p for p in dict_packages if _pkg_is_changed(p)]
    failed_ds_pkgs = [p for p in dict_packages if not _pkg_is_changed(p) and _pkg_has_failure(p)]
    unchanged_passing_pkgs = [
        p for p in dict_packages if not _pkg_is_changed(p) and not _pkg_has_failure(p)
    ]
    if changed_pkgs or failed_ds_pkgs:
        detailed_packages = changed_pkgs + failed_ds_pkgs
    else:
        detailed_packages = dict_packages
        unchanged_passing_pkgs = []

    if detailed_packages:
        lines.append("## Package Claims" if has_concepts else "## Results Package Claims")
        lines.append("")
        for pkg_obj in detailed_packages:
            pkg = str(pkg_obj.get("package", ""))
            files_list = list(pkg_obj.get("files") or [])
            other_pkg_files = list(pkg_obj.get("other_changed_files") or [])
            claims = list(pkg_obj.get("claims") or [])
            claim_defs = list(pkg_obj.get("claim_definitions") or [])
            ext_deps = dict(pkg_obj.get("external_claim_deps") or {})

            lines.append(f"### `{_package_root(pkg)}/`")
            lines.append("")
            file_tags: list[str] = []
            for fobj in files_list:
                if not isinstance(fobj, dict):
                    continue
                fname = str(fobj.get("file", ""))
                short_f = fname.removeprefix(f"{_package_root(pkg)}/")
                st = "PASS" if fobj.get("passed") else "FAIL"
                tag = f"`{short_f}` ({st}, `{fobj.get('mode', 'unknown')}`"
                if fobj.get("from_downstream"):
                    tag += ", downstream"
                tag += ")"
                file_tags.append(tag)
            if file_tags:
                lines.append(f"- Audited spec/solution files: {', '.join(file_tags)}")
            if other_pkg_files:
                preview = ", ".join(
                    f"`{p.removeprefix(f'{_package_root(pkg)}/')}`"
                    for p in other_pkg_files[:6]
                )
                extra = f" (+{len(other_pkg_files) - 6} more)" if len(other_pkg_files) > 6 else ""
                lines.append(f"- Other changed package files ({len(other_pkg_files)}): {preview}{extra}")
            for fobj in files_list:
                if isinstance(fobj, dict):
                    for err in fobj.get("errors") or []:
                        lines.append(f"- **Error** (`{fobj.get('file', '')}`): {err}")

            if claims:
                lines.append("")
                lines.append("#### Claims & Proofs")
                lines.append("")
                for claim in claims:
                    if not isinstance(claim, dict):
                        continue
                    cname = str(claim.get("claim_name", ""))
                    tname = str(claim.get("theorem_name", ""))
                    proved = bool(claim.get("proved", False))
                    axioms = [str(a) for a in (claim.get("axioms") or [])]
                    disallowed = [str(a) for a in (claim.get("disallowed_axioms") or [])]
                    body = _truncate_expr(str(claim.get("body", "")), max_expr_chars)
                    if disallowed:
                        status_txt = f"**DISALLOWED AXIOMS**: `{', '.join(disallowed)}`"
                    elif proved:
                        ax_txt = ", ".join(axioms) if axioms else "none"
                        status_txt = f"proved (`axioms: {ax_txt}`)"
                    else:
                        status_txt = "statement only (`Solution.lean` not audited or failed)"
                    lines.append(f"- **`{tname}`** — {status_txt}")
                    if body:
                        lines.append("```lean")
                        lines.append(f"def {cname} : Prop :=")
                        lines.append(f"  {body}")
                        lines.append("```")
            else:
                lines.append("- Claims: *(no `Statement.lean`/`Solution.lean` claims in audited set)*")

            lines.append("")
            if claim_defs:
                lines.append(f"#### Non-Core Claim Definitions ({len(claim_defs)})")
                lines.append("")
                lines.append("```lean")
                cur_mod: str | None = None
                for defn in claim_defs:
                    if not isinstance(defn, dict):
                        continue
                    dmod = str(defn.get("module", ""))
                    if dmod != cur_mod:
                        if cur_mod is not None:
                            lines.append("")
                        lines.append(f"-- [{dmod}]")
                        cur_mod = dmod
                    lines.extend(_format_claim_def_lines(defn, max_expr_chars))
                lines.append("```")
            else:
                lines.append("- Non-Core claim definitions: *(none — all claim symbols come from Mathlib / Core / Lean stdlib)*")

            if ext_deps:
                lines.append("")
                lines.append("- **External non-Core claim dependencies** (audit carefully):")
                for mod_name, consts in sorted(ext_deps.items()):
                    joined = ", ".join(f"`{c}`" for c in consts)
                    lines.append(f"  - `{mod_name}`: {joined}")
            else:
                lines.append("- External non-Core claim dependencies: *(none)*")
            lines.append("")

    if unchanged_passing_pkgs:
        lines.append("## Unchanged Downstream Packages (All Passed)")
        lines.append("")
        pkg_roots = ", ".join(
            f"`{_package_root(str(p.get('package', '')))}/`" for p in unchanged_passing_pkgs
        )
        lines.append(
            f"- `{len(unchanged_passing_pkgs)}` unchanged downstream package(s) passed re-verification "
            f"(see `claim-audit.json` for full inventory): {pkg_roots}"
        )
        lines.append("")

    if other_files:
        thm_files = [f for f in other_files if f.get("theorems") or f.get("errors")]
        zero_thm_files = [f for f in other_files if not f.get("theorems") and not f.get("errors")]
        if thm_files or zero_thm_files:
            lines.append("## Changed Non-Results Public Theorems")
            lines.append("")
            for fobj in thm_files:
                fname = str(fobj.get("file", ""))
                st = "PASS" if fobj.get("passed") else "FAIL"
                thms = list(fobj.get("theorems") or [])
                types = dict(fobj.get("types") or {})
                axioms = dict(fobj.get("axioms") or {})
                errors = list(fobj.get("errors") or [])
                lines.append(f"### `{fname}` ({st}, `{fobj.get('mode', 'unknown')}`, {len(thms)} theorem(s))")
                lines.append("")
                for err in errors:
                    lines.append(f"- **Error**: {err}")
                if thms:
                    lines.append("```lean")
                    for tname in thms:
                        ax_list = axioms.get(tname, [])
                        ax_txt = ", ".join(ax_list) if ax_list else "none"
                        ty_txt = _truncate_expr(str(types.get(tname, "")), max_expr_chars)
                        lines.append(f"-- axioms: [{ax_txt}]")
                        lines.append(f"theorem {tname} : {ty_txt}")
                    lines.append("```")
                lines.append("")
            if zero_thm_files:
                preview = ", ".join(f"`{f['file']}`" for f in zero_thm_files[:8])
                extra = f" (+{len(zero_thm_files) - 8} more)" if len(zero_thm_files) > 8 else ""
                lines.append(f"- Changed non-Results files with 0 public theorems ({len(zero_thm_files)}): {preview}{extra}")
                lines.append("")

    if ds_files > 0 or ds_failed > 0:
        lines.append("## Downstream Verification")
        lines.append("")
        status_note = "all passed" if ds_failed == 0 else f"**{ds_failed} failed**"
        lines.append(f"- Downstream ripple verified: `{ds_files}` file(s), `{ds_thms}` theorem(s) — {status_note}.")
        for ff in downstream.get("failed_files") or []:
            lines.append(f"  - Failed downstream file: `{ff}`")
        lines.append("")

    text = "\n".join(lines).rstrip() + "\n"
    encoded = text.encode("utf-8")
    if max_bytes > 0 and len(encoded) > max_bytes:
        notice = (
            f"\n\n> _Truncated to {max_bytes} bytes; inspect `claim-audit.json` or source files for full output._\n"
        )
        fence_close = "\n```"
        reserve = len(notice.encode("utf-8")) + len(fence_close.encode("utf-8"))
        cutoff = max(0, max_bytes - reserve)
        prefix = encoded[:cutoff].decode("utf-8", errors="ignore").rstrip()
        if prefix.count("```") % 2 == 1:
            prefix += fence_close
        text = prefix + notice
        if len(text.encode("utf-8")) > max_bytes:
            text = text.encode("utf-8")[:max_bytes].decode("utf-8", errors="ignore")
    return text


def merge_claim_audit_fragments(
    paths: Sequence[pathlib.Path],
    *,
    expected_concepts: str | None = None,
    base_dir: pathlib.Path | None = None,
) -> dict[str, object]:
    """Merge one or more CI claim-audit fragment files (or directories) into a single audit payload."""
    json_files: list[pathlib.Path] = []
    for p in paths:
        if p.is_dir():
            json_files.extend(sorted(f for f in p.rglob("*.json") if f.is_file()))
        elif p.is_file():
            json_files.append(p)

    strict = expected_concepts not in (None, "none")
    revision = None
    if not json_files:
        if strict:
            raise ValueError("Missing concept audit fragments")
        return build_claim_audit_data([], changed_files=[], downstream_files=[], smoke_only=True, base_dir=base_dir)

    all_results: list[dict[str, object]] = []
    all_changed: list[str] = []
    all_downstream: list[str] = []
    has_explicit_changed = False
    smoke_flags: list[bool] = []
    ds_files = 0
    ds_theorems = 0
    ds_failed = 0
    ds_failed_files: list[str] = []

    for jf in json_files:
        payload = json.loads(jf.read_text(encoding="utf-8"))
        if strict:
            if (not isinstance(payload, dict) or payload.get("version") != 1
                    or not isinstance(payload.get("revision"), dict)
                    or (revision is not None and revision != payload["revision"])
                    or payload.get("smoke_only") is not False
                    or any(not isinstance(payload.get(k), list) for k in ("changed", "downstream", "results"))):
                raise ValueError(f"Invalid or stale audit fragment {jf}")
            revision = payload["revision"]
            planned = [p for p in payload["changed"] + payload["downstream"] if concept_role(p)]
            reported = [r["file"] for r in payload["results"] if concept_role(r["file"])]
            if sorted(planned) != sorted(reported):
                raise ValueError(f"Concept results differ from shard plan in {jf}")
        if not isinstance(payload, dict):
            continue
        raw_results = payload.get("results", [])
        if isinstance(raw_results, list):
            for item in raw_results:
                if isinstance(item, dict):
                    all_results.append(item)
        if "changed" in payload:
            has_explicit_changed = True
            for f in payload.get("changed") or []:
                all_changed.append(str(f))
            for f in payload.get("downstream") or []:
                all_downstream.append(str(f))
            smoke_flags.append(bool(payload.get("smoke_only", False)))
        else:
            smoke_flags.append(False)

        ds_sum = payload.get("downstream_summary")
        if isinstance(ds_sum, dict):
            ds_files += int(ds_sum.get("files", 0) or 0)
            ds_theorems += int(ds_sum.get("theorems", 0) or 0)
            ds_failed += int(ds_sum.get("failed", 0) or 0)
            for ff in ds_sum.get("failed_files") or []:
                ds_failed_files.append(str(ff))

    inventory = require_pairs(all_changed + all_downstream, all_results)
    if expected_concepts is not None:
        if inventory and not strict:
            raise ValueError("Unexpected concept audit fragments")
        observed = audit_digest(all_changed + all_downstream, inventory, revision or {})
        if observed != expected_concepts:
            raise ValueError("Concept audit differs from the planned files, claims or revision")
    smoke_only = bool(smoke_flags) and all(smoke_flags)
    data = build_claim_audit_data(
        all_results,
        changed_files=all_changed if has_explicit_changed else None,
        downstream_files=all_downstream if has_explicit_changed else None,
        smoke_only=smoke_only,
        extra_downstream_summary={
            "files": ds_files,
            "theorems": ds_theorems,
            "failed": ds_failed,
            "failed_files": ds_failed_files,
        },
        base_dir=base_dir,
    )

    if strict:
        if not data.get("has_content"):
            raise ValueError("Empty concept audit view")
        data["concept_audit"] = {"version": 1, "revision": revision, "digest": expected_concepts}
    return data


def _positive_int(value: str) -> int:
    try:
        parsed = int(value)
    except ValueError as exc:
        raise argparse.ArgumentTypeError(f"invalid integer value: {value!r}") from exc
    if parsed < 1:
        raise argparse.ArgumentTypeError("value must be >= 1")
    return parsed


def _build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Verify Lean 4 files for clean compilation, allowed axioms, and targeted imports."
    )
    parser.add_argument("--expected-concepts", help="Expected concept audit digest from the unsharded planner")
    parser.add_argument("files", nargs="*", type=pathlib.Path, help="Lean files to verify.")
    parser.add_argument(
        "--theorem",
        action="append",
        dest="theorems",
        help="Explicit theorem name to check (repeatable; defaults to all non-private theorems).",
    )
    parser.add_argument(
        "--allow-broad-mathlib",
        action="store_true",
        help="Allow broad `import Mathlib` or `import FormalConjecturesUtil`.",
    )
    parser.add_argument(
        "--require-theorems",
        action="store_true",
        help="Reject files that declare no non-private theorems or lemmas.",
    )
    parser.add_argument(
        "--standalone",
        action="store_true",
        help="Invoke `lean` directly even inside a Lake project.",
    )
    parser.add_argument(
        "--compiled",
        action="store_true",
        help=(
            "Audit up-to-date Lake .olean artifacts and .trace logs across bounded batches, "
            "automatically falling back to source elaboration for stale, unbuilt, or standalone files."
        ),
    )
    parser.add_argument(
        "--require-compiled",
        action="store_true",
        help=(
            "Require Lake-managed files to verify in lake-compiled mode; fail fast instead of "
            "falling back to source elaboration. Implies --compiled; non-Lake files still verify "
            "in standalone mode."
        ),
    )
    parser.add_argument(
        "--compiled-batch-size",
        type=_positive_int,
        default=DEFAULT_COMPILED_BATCH_SIZE,
        help=(
            "Maximum number of Lake modules audited per compiled batch "
            f"(default: {DEFAULT_COMPILED_BATCH_SIZE})."
        ),
    )
    parser.add_argument(
        "--jobs",
        type=_positive_int,
        default=1,
        help="Maximum concurrent source-mode Lean verification workers (default: 1).",
    )
    parser.add_argument("--lean-bin", default=os.environ.get("LEAN_BIN", "lean"), help="Lean executable path.")
    parser.add_argument("--lake-bin", default=os.environ.get("LAKE_BIN", "lake"), help="Lake executable path.")
    parser.add_argument("--timeout", type=int, default=300, help="Per-file or batch timeout in seconds.")
    parser.add_argument("--json", action="store_true", help="Emit JSON results.")
    parser.add_argument(
        "--claim-audit-md",
        type=pathlib.Path,
        default=None,
        help="Write a 1-page kernel-expanded Markdown Claim Audit View to this path.",
    )
    parser.add_argument(
        "--claim-audit-json",
        type=pathlib.Path,
        default=None,
        help="Write merged structured claim audit JSON to this path.",
    )
    parser.add_argument(
        "--format-claim-audit",
        nargs="+",
        type=pathlib.Path,
        default=None,
        help="Offline mode: merge JSON verification fragments/directories and render the Claim Audit View.",
    )
    parser.add_argument(
        "--max-claim-audit-bytes",
        type=_positive_int,
        default=DEFAULT_CLAIM_AUDIT_MAX_BYTES,
        help=f"UTF-8 byte cap for rendered Claim Audit View Markdown (default: {DEFAULT_CLAIM_AUDIT_MAX_BYTES}).",
    )
    parser.add_argument(
        "--github-step-summary",
        action="store_true",
        help="Append rendered Claim Audit View Markdown to $GITHUB_STEP_SUMMARY when non-empty.",
    )
    parser.add_argument(
        "--github-output",
        type=pathlib.Path,
        default=None,
        help="Append `has_claim_audit=true|false` to this GitHub Actions output file.",
    )
    return parser


def _emit_claim_audit_outputs(
    audit_data: dict[str, object],
    *,
    md_out: pathlib.Path | None,
    json_out: pathlib.Path | None,
    max_bytes: int,
    github_step_summary: bool,
    github_output: pathlib.Path | None,
    print_stdout_if_no_files: bool = False,
) -> None:
    has_content = bool(audit_data.get("has_content", False))
    markdown = render_claim_audit_markdown(audit_data, max_bytes=max_bytes) if has_content else ""

    if md_out is not None and has_content:
        md_out.parent.mkdir(parents=True, exist_ok=True)
        md_out.write_text(markdown, encoding="utf-8")
    if json_out is not None and has_content:
        json_out.parent.mkdir(parents=True, exist_ok=True)
        json_out.write_text(json.dumps(audit_data, indent=2) + "\n", encoding="utf-8")
    if github_step_summary and has_content:
        summary_path = os.environ.get("GITHUB_STEP_SUMMARY")
        if summary_path:
            with open(summary_path, "a", encoding="utf-8") as fh:
                fh.write("\n" + markdown)
    if github_output is not None:
        github_output.parent.mkdir(parents=True, exist_ok=True)
        with github_output.open("a", encoding="utf-8") as fh:
            fh.write(f"has_claim_audit={'true' if has_content else 'false'}\n")
    if print_stdout_if_no_files and md_out is None and json_out is None:
        if has_content:
            print(markdown, end="")


def main(argv: list[str] | None = None) -> int:
    parser = _build_parser()
    args = parser.parse_args(argv)
    if args.format_claim_audit and args.files:
        parser.error("cannot combine positional Lean files with --format-claim-audit")
    if not args.format_claim_audit and not args.files:
        parser.error("the following arguments are required: files (or use --format-claim-audit)")
    if args.format_claim_audit:
        audit_data = merge_claim_audit_fragments(args.format_claim_audit, base_dir=pathlib.Path.cwd(),
                                                 expected_concepts=args.expected_concepts)
        _emit_claim_audit_outputs(
            audit_data,
            md_out=args.claim_audit_md,
            json_out=args.claim_audit_json,
            max_bytes=args.max_claim_audit_bytes,
            github_step_summary=args.github_step_summary,
            github_output=args.github_output,
            print_stdout_if_no_files=True,
        )
        return 0
    if args.require_compiled and args.standalone:
        parser.error("--require-compiled cannot be combined with --standalone")
    results = verify_files(
        args.files,
        theorems=args.theorems,
        allow_broad_mathlib=args.allow_broad_mathlib,
        allow_no_theorems=not args.require_theorems,
        standalone=args.standalone,
        compiled=args.compiled,
        require_compiled=args.require_compiled,
        compiled_batch_size=args.compiled_batch_size,
        jobs=args.jobs,
        lean_bin=args.lean_bin,
        lake_bin=args.lake_bin,
        timeout_seconds=args.timeout,
    )

    all_passed = all(r.passed for r in results)

    if args.json:
        payload = {
            "passed": all_passed,
            "results": [dataclasses.asdict(r) for r in results],
        }
        print(json.dumps(payload, indent=2))
    else:
        for r in results:
            status = "PASS" if r.passed else "FAIL"
            print(f"[{status}] {r.file} ({r.mode}, {r.wall_seconds:.2f}s)")
            printed_claims: set[str] = set()
            for name in r.theorems:
                if name in r.axioms:
                    ax_text = ", ".join(r.axioms[name]) if r.axioms[name] else "none"
                    print(f"  theorem {name}: axioms=[{ax_text}]")
                if name in r.types:
                    one_line = " ".join(r.types[name].split())
                    print(f"    type: {one_line}")
                if name in r.claim_bodies:
                    body_one_line = " ".join(r.claim_bodies[name].split())
                    print(f"    claim_body: {body_one_line}")
                    printed_claims.add(name)
            for claim_name, body in r.claim_bodies.items():
                if claim_name not in printed_claims:
                    body_one_line = " ".join(body.split())
                    print(f"  claim {claim_name} := {body_one_line}")
            if r.claim_definitions:
                print("  claim definitions (non-Core):")
                for defn in r.claim_definitions:
                    kind = str(defn.get("kind", "def"))
                    dname = str(defn.get("name", ""))
                    dmod = str(defn.get("module", ""))
                    dtype = " ".join(str(defn.get("type", "")).split())
                    if kind == "def":
                        dval = " ".join(str(defn.get("value", "")).split())
                        print(f"    [{dmod}] def {dname} : {dtype} := {dval}")
                    elif kind == "inductive":
                        print(f"    [{dmod}] inductive {dname} : {dtype}")
                        ctors = defn.get("ctors", [])
                        if isinstance(ctors, list):
                            for ctor in ctors:
                                if isinstance(ctor, dict):
                                    cname = str(ctor.get("name", ""))
                                    cty = " ".join(str(ctor.get("type", "")).split())
                                    print(f"      | {cname} : {cty}")
                    else:
                        print(f"    [{dmod}] {kind} {dname} : {dtype}")
            if r.external_claim_deps:
                print("  external claim dependencies (non-Core):")
                for mod_name, consts in r.external_claim_deps.items():
                    print(f"    {mod_name}: {', '.join(consts)}")
            for err in r.errors:
                print(f"  error: {err}")
            if not r.passed and r.stderr.strip():
                for line in r.stderr.strip().splitlines()[:10]:
                    print(f"  stderr: {line}")

    if any((args.claim_audit_md, args.claim_audit_json, args.github_step_summary, args.github_output)):
        audit_data = build_claim_audit_data(
            [dataclasses.asdict(r) for r in results],
            base_dir=pathlib.Path.cwd(),
        )
        _emit_claim_audit_outputs(
            audit_data,
            md_out=args.claim_audit_md,
            json_out=args.claim_audit_json,
            max_bytes=args.max_claim_audit_bytes,
            github_step_summary=args.github_step_summary,
            github_output=args.github_output,
        )

    return 0 if all_passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
