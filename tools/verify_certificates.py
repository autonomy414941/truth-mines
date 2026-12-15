#!/usr/bin/env python3
"""Validate and run declarative proof-certificate manifests under `certificates/`.

Every family directory `certificates/<family>/` must carry a `manifest.toml`
declaring its claims, pinned input SHA-256 digests, resource tier (`standard`
or `heavy`), optional deterministic build steps, and both positive and negative
(tampered/rejected-input) verification checks.

This tool uses only the Python standard library and fails closed on missing
manifests, unknown schema keys, missing positive/negative controls, SHA-256
mismatches, non-zero positive checks, zero-exit negative checks, and timeouts.

Usage, from the repository root:

    python3 -E -B tools/verify_certificates.py --all --tier standard
    python3 -E -B tools/verify_certificates.py --diff origin/main --tier standard --json
    python3 -E -B tools/verify_certificates.py certificates/krzyz-eighth-exact --tier all
"""

from __future__ import annotations

import argparse
from dataclasses import asdict, dataclass, field
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
import tempfile
import time
import tomllib
from typing import Any

SCHEMA_VERSION = 1
CERTIFICATES_ROOT = "certificates"
ALLOWED_TOP_LEVEL_FILES = frozenset({"README.md"})
VALID_TIERS = frozenset({"standard", "heavy"})
VALID_CHECK_KINDS = frozenset({"positive", "negative"})
MAX_STANDARD_TIMEOUT = 600
MAX_HEAVY_TIMEOUT = 86400

SLUG_RE = re.compile(r"^[a-z0-9][a-z0-9._-]*$")
SHA256_RE = re.compile(r"^[0-9a-f]{64}$")
ZENODO_DOI_RE = re.compile(r"^10\.5281/zenodo\.[1-9][0-9]*$")

TOP_LEVEL_KEYS = frozenset({"schema_version", "family", "description", "claims"})
CLAIM_KEYS = frozenset({"id", "summary", "tier", "lean_reduction", "inputs", "build", "checks"})
LOCAL_INPUT_KEYS = frozenset({"path", "sha256"})
ZENODO_INPUT_KEYS = frozenset({"zenodo_doi", "filename", "sha256"})
BUILD_STEP_KEYS = frozenset({"name", "argv", "timeout_seconds", "cwd"})
CHECK_KEYS = frozenset(
    {
        "name",
        "kind",
        "argv",
        "timeout_seconds",
        "expect_exit",
        "expect_stdout_contains",
        "expect_stderr_contains",
        "cwd",
    }
)


@dataclass(frozen=True)
class LocalInput:
    path: str
    sha256: str


@dataclass(frozen=True)
class ZenodoInput:
    zenodo_doi: str
    filename: str
    sha256: str


@dataclass(frozen=True)
class BuildStep:
    name: str
    argv: tuple[str, ...]
    timeout_seconds: int
    cwd: str | None = None


@dataclass(frozen=True)
class CheckSpec:
    name: str
    kind: str
    argv: tuple[str, ...]
    timeout_seconds: int
    expect_exit: int | None = None
    expect_stdout_contains: tuple[str, ...] = ()
    expect_stderr_contains: tuple[str, ...] = ()
    cwd: str | None = None


@dataclass(frozen=True)
class ClaimSpec:
    id: str
    summary: str
    tier: str
    lean_reduction: tuple[str, ...]
    local_inputs: tuple[LocalInput, ...]
    zenodo_inputs: tuple[ZenodoInput, ...]
    build: tuple[BuildStep, ...]
    checks: tuple[CheckSpec, ...]


@dataclass(frozen=True)
class FamilyManifest:
    family: str
    manifest_path: str
    description: str
    claims: tuple[ClaimSpec, ...]


@dataclass
class CheckResult:
    name: str
    kind: str
    passed: bool
    exit_code: int | None
    timed_out: bool
    wall_seconds: float
    error: str | None = None


@dataclass
class ClaimResult:
    family: str
    claim_id: str
    tier: str
    status: str  # "passed" | "failed" | "manifest_only" | "deferred_heavy"
    errors: list[str] = field(default_factory=list)
    build_results: list[CheckResult] = field(default_factory=list)
    check_results: list[CheckResult] = field(default_factory=list)


@dataclass
class AuditReport:
    passed: bool
    tier: str
    manifest_only: bool
    families: list[str] = field(default_factory=list)
    deleted_families: list[str] = field(default_factory=list)
    errors: list[str] = field(default_factory=list)
    claims: list[ClaimResult] = field(default_factory=list)
    deferred_heavy: list[str] = field(default_factory=list)


def _check_unknown_keys(table: dict[str, Any], allowed: frozenset[str], context: str, errors: list[str]) -> None:
    unknown = sorted(set(table) - allowed)
    if unknown:
        errors.append(f"{context}: unknown key(s): {', '.join(unknown)}")


def _require_nonempty_str(table: dict[str, Any], key: str, context: str, errors: list[str]) -> str | None:
    value = table.get(key)
    if not isinstance(value, str) or not value.strip():
        errors.append(f"{context}: `{key}` must be a non-empty string")
        return None
    return value.strip()


def _validate_rel_subpath(raw: str, context: str, errors: list[str]) -> PurePosixPath | None:
    if "\x00" in raw or "\\" in raw:
        errors.append(f"{context}: invalid path `{raw}`")
        return None
    path = PurePosixPath(raw)
    if path.is_absolute() or ".." in path.parts or str(path) in ("", "."):
        errors.append(f"{context}: path `{raw}` must stay within the family directory")
        return None
    return path


def _resolve_contained(base: Path, rel: PurePosixPath, context: str, errors: list[str]) -> Path | None:
    base_resolved = base.resolve()
    candidate = (base_resolved / Path(*rel.parts)).resolve()
    try:
        candidate.relative_to(base_resolved)
    except ValueError:
        errors.append(f"{context}: path `{rel.as_posix()}` escapes `{base_resolved}`")
        return None
    return candidate


def _sha256_file(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as fh:
        while chunk := fh.read(1 << 20):
            digest.update(chunk)
    return digest.hexdigest()


def _validate_argv(raw: Any, context: str, errors: list[str]) -> tuple[str, ...] | None:
    if not isinstance(raw, list) or not raw or not all(isinstance(item, str) and item for item in raw):
        errors.append(f"{context}: `argv` must be a non-empty list of non-empty strings")
        return None
    return tuple(raw)


def _validate_timeout(raw: Any, tier: str, context: str, errors: list[str]) -> int | None:
    if isinstance(raw, bool) or not isinstance(raw, int) or raw <= 0:
        errors.append(f"{context}: `timeout_seconds` must be a positive integer")
        return None
    cap = MAX_STANDARD_TIMEOUT if tier == "standard" else MAX_HEAVY_TIMEOUT
    if raw > cap:
        errors.append(f"{context}: `timeout_seconds` ({raw}) exceeds {tier} tier cap ({cap})")
        return None
    return raw


def _validate_str_list(raw: Any, key: str, context: str, errors: list[str]) -> tuple[str, ...]:
    if raw is None:
        return ()
    if not isinstance(raw, list) or not all(isinstance(item, str) and item for item in raw):
        errors.append(f"{context}: `{key}` must be a list of non-empty strings")
        return ()
    return tuple(raw)


def _validate_lean_reduction_ref(root: Path, ref: str, context: str, errors: list[str]) -> None:
    if ref.endswith(".lean"):
        rel = _validate_rel_subpath(ref, f"{context}.lean_reduction", errors)
        if rel is None:
            return
        resolved = _resolve_contained(root, rel, f"{context}.lean_reduction", errors)
        if resolved is not None and not resolved.is_file():
            errors.append(f"{context}: lean_reduction file not found: `{ref}`")
        return
    parts = ref.split(".")
    if len(parts) < 2 or parts[0] != "TruthMines" or any(not p or "/" in p or "\\" in p for p in parts):
        errors.append(
            f"{context}: lean_reduction `{ref}` must be a `TruthMines.*` module/declaration or repo-relative `.lean` path"
        )
        return
    # Accept either `TruthMines.Pkg.Mod` or `TruthMines.Pkg.Mod.declName` (module prefix must exist).
    for prefix_len in range(len(parts), 1, -1):
        candidate = root.joinpath(*parts[:prefix_len]).with_suffix(".lean")
        if candidate.is_file():
            return
    errors.append(f"{context}: lean_reduction `{ref}` does not match any tracked `TruthMines/**/*.lean` module")


def load_manifest(root: Path, family_dir: Path) -> tuple[FamilyManifest | None, list[str]]:
    """Parse and structurally validate `certificates/<family>/manifest.toml`."""
    errors: list[str] = []
    family = family_dir.name
    if not SLUG_RE.match(family):
        errors.append(f"{family_dir}: invalid family directory name `{family}`")
    manifest_file = family_dir / "manifest.toml"
    rel_manifest = manifest_file.relative_to(root).as_posix()
    if not manifest_file.is_file():
        errors.append(f"{rel_manifest}: missing required manifest.toml")
        return None, errors

    try:
        raw = tomllib.loads(manifest_file.read_text(encoding="utf-8"))
    except (OSError, tomllib.TOMLDecodeError) as exc:
        errors.append(f"{rel_manifest}: failed to parse TOML: {exc}")
        return None, errors

    _check_unknown_keys(raw, TOP_LEVEL_KEYS, rel_manifest, errors)
    version = raw.get("schema_version")
    if isinstance(version, bool) or version != SCHEMA_VERSION:
        errors.append(f"{rel_manifest}: `schema_version` must be {SCHEMA_VERSION}")
    declared_family = _require_nonempty_str(raw, "family", rel_manifest, errors)
    if declared_family is not None and declared_family != family:
        errors.append(f"{rel_manifest}: `family` (`{declared_family}`) must match directory name `{family}`")
    description = raw.get("description", "")
    if not isinstance(description, str):
        errors.append(f"{rel_manifest}: `description` must be a string")
        description = ""

    raw_claims = raw.get("claims")
    if not isinstance(raw_claims, list) or not raw_claims:
        errors.append(f"{rel_manifest}: `claims` must be a non-empty list")
        return None, errors

    claims: list[ClaimSpec] = []
    seen_claim_ids: set[str] = set()
    for idx, raw_claim in enumerate(raw_claims):
        ctx = f"{rel_manifest}:claims[{idx}]"
        if not isinstance(raw_claim, dict):
            errors.append(f"{ctx}: must be a table")
            continue
        _check_unknown_keys(raw_claim, CLAIM_KEYS, ctx, errors)
        claim_id = _require_nonempty_str(raw_claim, "id", ctx, errors)
        if claim_id is not None:
            if not SLUG_RE.match(claim_id):
                errors.append(f"{ctx}: invalid claim id `{claim_id}`")
            elif claim_id in seen_claim_ids:
                errors.append(f"{ctx}: duplicate claim id `{claim_id}`")
            seen_claim_ids.add(claim_id)
        summary = _require_nonempty_str(raw_claim, "summary", ctx, errors)
        tier = _require_nonempty_str(raw_claim, "tier", ctx, errors)
        if tier is not None and tier not in VALID_TIERS:
            errors.append(f"{ctx}: `tier` must be one of {sorted(VALID_TIERS)}")
            tier = None

        lean_reduction = _validate_str_list(raw_claim.get("lean_reduction"), "lean_reduction", ctx, errors)
        for ref in lean_reduction:
            _validate_lean_reduction_ref(root, ref, ctx, errors)

        local_inputs: list[LocalInput] = []
        zenodo_inputs: list[ZenodoInput] = []
        raw_inputs = raw_claim.get("inputs", [])
        if not isinstance(raw_inputs, list):
            errors.append(f"{ctx}: `inputs` must be a list of tables")
            raw_inputs = []
        for i_idx, raw_inp in enumerate(raw_inputs):
            ictx = f"{ctx}.inputs[{i_idx}]"
            if not isinstance(raw_inp, dict):
                errors.append(f"{ictx}: must be a table")
                continue
            keys = set(raw_inp)
            if "path" in keys and "zenodo_doi" in keys:
                errors.append(f"{ictx}: cannot mix local `path` and external `zenodo_doi`")
                continue
            if "zenodo_doi" in keys:
                _check_unknown_keys(raw_inp, ZENODO_INPUT_KEYS, ictx, errors)
                doi = _require_nonempty_str(raw_inp, "zenodo_doi", ictx, errors)
                filename = _require_nonempty_str(raw_inp, "filename", ictx, errors)
                sha256 = _require_nonempty_str(raw_inp, "sha256", ictx, errors)
                if doi is not None and not ZENODO_DOI_RE.match(doi):
                    errors.append(f"{ictx}: invalid Zenodo DOI `{doi}` (expected `10.5281/zenodo.<id>`)")
                if filename is not None:
                    _validate_rel_subpath(filename, ictx, errors)
                if sha256 is not None and not SHA256_RE.match(sha256):
                    errors.append(f"{ictx}: `sha256` must be 64 lowercase hex characters")
                if doi and filename and sha256:
                    zenodo_inputs.append(ZenodoInput(doi, filename, sha256))
            else:
                _check_unknown_keys(raw_inp, LOCAL_INPUT_KEYS, ictx, errors)
                rel_raw = _require_nonempty_str(raw_inp, "path", ictx, errors)
                sha256 = _require_nonempty_str(raw_inp, "sha256", ictx, errors)
                if rel_raw is not None:
                    rel_path = _validate_rel_subpath(rel_raw, ictx, errors)
                    if rel_path is not None:
                        _resolve_contained(family_dir, rel_path, ictx, errors)
                if sha256 is not None and not SHA256_RE.match(sha256):
                    errors.append(f"{ictx}: `sha256` must be 64 lowercase hex characters")
                if rel_raw and sha256:
                    local_inputs.append(LocalInput(rel_raw, sha256))

        build_steps: list[BuildStep] = []
        raw_build = raw_claim.get("build", [])
        if not isinstance(raw_build, list):
            errors.append(f"{ctx}: `build` must be a list of tables")
            raw_build = []
        seen_build_names: set[str] = set()
        for b_idx, raw_step in enumerate(raw_build):
            bctx = f"{ctx}.build[{b_idx}]"
            if not isinstance(raw_step, dict):
                errors.append(f"{bctx}: must be a table")
                continue
            _check_unknown_keys(raw_step, BUILD_STEP_KEYS, bctx, errors)
            bname = _require_nonempty_str(raw_step, "name", bctx, errors)
            if bname is not None:
                if not SLUG_RE.match(bname):
                    errors.append(f"{bctx}: invalid build step name `{bname}`")
                elif bname in seen_build_names:
                    errors.append(f"{bctx}: duplicate build step name `{bname}`")
                seen_build_names.add(bname)
            argv = _validate_argv(raw_step.get("argv"), bctx, errors)
            timeout = _validate_timeout(raw_step.get("timeout_seconds"), tier or "standard", bctx, errors)
            cwd = raw_step.get("cwd")
            if cwd is not None:
                if not isinstance(cwd, str) or not cwd.strip():
                    errors.append(f"{bctx}: `cwd` must be a non-empty relative path string")
                    cwd = None
                else:
                    rel_cwd = _validate_rel_subpath(cwd.strip(), bctx, errors)
                    if rel_cwd is not None:
                        _resolve_contained(family_dir, rel_cwd, bctx, errors)
                    cwd = cwd.strip()
            if bname and argv and timeout:
                build_steps.append(BuildStep(bname, argv, timeout, cwd))

        raw_checks = raw_claim.get("checks")
        if not isinstance(raw_checks, list) or not raw_checks:
            errors.append(f"{ctx}: `checks` must be a non-empty list")
            raw_checks = []
        checks: list[CheckSpec] = []
        seen_check_names: set[str] = set()
        has_positive = False
        has_negative = False
        for c_idx, raw_check in enumerate(raw_checks):
            cctx = f"{ctx}.checks[{c_idx}]"
            if not isinstance(raw_check, dict):
                errors.append(f"{cctx}: must be a table")
                continue
            _check_unknown_keys(raw_check, CHECK_KEYS, cctx, errors)
            cname = _require_nonempty_str(raw_check, "name", cctx, errors)
            if cname is not None:
                if not SLUG_RE.match(cname):
                    errors.append(f"{cctx}: invalid check name `{cname}`")
                elif cname in seen_check_names:
                    errors.append(f"{cctx}: duplicate check name `{cname}`")
                seen_check_names.add(cname)
            kind = _require_nonempty_str(raw_check, "kind", cctx, errors)
            if kind is not None and kind not in VALID_CHECK_KINDS:
                errors.append(f"{cctx}: `kind` must be one of {sorted(VALID_CHECK_KINDS)}")
                kind = None
            argv = _validate_argv(raw_check.get("argv"), cctx, errors)
            timeout = _validate_timeout(raw_check.get("timeout_seconds"), tier or "standard", cctx, errors)
            expect_exit = raw_check.get("expect_exit")
            if expect_exit is not None:
                if isinstance(expect_exit, bool) or not isinstance(expect_exit, int):
                    errors.append(f"{cctx}: `expect_exit` must be an integer")
                    expect_exit = None
                elif kind == "positive" and expect_exit != 0:
                    errors.append(f"{cctx}: positive check cannot expect non-zero exit ({expect_exit})")
                elif kind == "negative" and expect_exit == 0:
                    errors.append(f"{cctx}: negative check cannot expect exit code 0")
            stdout_sub = _validate_str_list(raw_check.get("expect_stdout_contains"), "expect_stdout_contains", cctx, errors)
            stderr_sub = _validate_str_list(raw_check.get("expect_stderr_contains"), "expect_stderr_contains", cctx, errors)
            cwd = raw_check.get("cwd")
            if cwd is not None:
                if not isinstance(cwd, str) or not cwd.strip():
                    errors.append(f"{cctx}: `cwd` must be a non-empty relative path string")
                    cwd = None
                else:
                    rel_cwd = _validate_rel_subpath(cwd.strip(), cctx, errors)
                    if rel_cwd is not None:
                        _resolve_contained(family_dir, rel_cwd, cctx, errors)
                    cwd = cwd.strip()
            if kind == "positive":
                has_positive = True
            elif kind == "negative":
                has_negative = True
            if cname and kind and argv and timeout:
                checks.append(
                    CheckSpec(
                        name=cname,
                        kind=kind,
                        argv=argv,
                        timeout_seconds=timeout,
                        expect_exit=expect_exit,
                        expect_stdout_contains=stdout_sub,
                        expect_stderr_contains=stderr_sub,
                        cwd=cwd,
                    )
                )

        if not has_positive:
            errors.append(f"{ctx}: claim must declare at least one `positive` check")
        if not has_negative:
            errors.append(f"{ctx}: claim must declare at least one `negative` (tampered/refuted-input) check")

        if claim_id and summary and tier and checks:
            claims.append(
                ClaimSpec(
                    id=claim_id,
                    summary=summary,
                    tier=tier,
                    lean_reduction=lean_reduction,
                    local_inputs=tuple(local_inputs),
                    zenodo_inputs=tuple(zenodo_inputs),
                    build=tuple(build_steps),
                    checks=tuple(checks),
                )
            )

    if errors:
        return None, errors
    return FamilyManifest(family=family, manifest_path=rel_manifest, description=description, claims=tuple(claims)), []


def verify_claim_inputs(family_dir: Path, claim: ClaimSpec) -> list[str]:
    """Verify SHA-256 digests of all declared in-repo inputs (and any present local Zenodo mirror)."""
    errors: list[str] = []
    for inp in claim.local_inputs:
        rel = PurePosixPath(inp.path)
        resolved = _resolve_contained(family_dir, rel, f"{claim.id}:{inp.path}", errors)
        if resolved is None:
            continue
        if not resolved.is_file():
            errors.append(f"missing declared input `{inp.path}`")
            continue
        actual = _sha256_file(resolved)
        if actual != inp.sha256:
            errors.append(f"SHA-256 mismatch for `{inp.path}`: expected {inp.sha256}, got {actual}")
    for zinp in claim.zenodo_inputs:
        rel = PurePosixPath(zinp.filename)
        resolved = _resolve_contained(family_dir, rel, f"{claim.id}:{zinp.filename}", errors)
        if resolved is not None and resolved.is_file():
            actual = _sha256_file(resolved)
            if actual != zinp.sha256:
                errors.append(
                    f"SHA-256 mismatch for local Zenodo artifact `{zinp.filename}` ({zinp.zenodo_doi}): "
                    f"expected {zinp.sha256}, got {actual}"
                )
    return errors


def _expand_argv(argv: tuple[str, ...], mapping: dict[str, str]) -> list[str]:
    expanded: list[str] = []
    for token in argv:
        value = token
        for placeholder, replacement in mapping.items():
            value = value.replace(placeholder, replacement)
        expanded.append(value)
    return expanded


def _run_subprocess(
    argv: list[str],
    *,
    cwd: Path,
    timeout: int,
    env: dict[str, str],
) -> tuple[int | None, bool, float, str, str, str | None]:
    started = time.monotonic()
    try:
        proc = subprocess.run(
            argv,
            cwd=cwd,
            env=env,
            stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            errors="replace",
            timeout=timeout,
            check=False,
        )
        return proc.returncode, False, time.monotonic() - started, proc.stdout, proc.stderr, None
    except subprocess.TimeoutExpired as exc:
        stdout = exc.stdout.decode("utf-8", errors="replace") if isinstance(exc.stdout, bytes) else (exc.stdout or "")
        stderr = exc.stderr.decode("utf-8", errors="replace") if isinstance(exc.stderr, bytes) else (exc.stderr or "")
        return None, True, time.monotonic() - started, stdout, stderr, f"timed out after {timeout}s"
    except OSError as exc:
        return None, False, time.monotonic() - started, "", "", f"failed to launch `{argv[0]}`: {exc}"


def run_claim(
    root: Path,
    family_dir: Path,
    claim: ClaimSpec,
    *,
    tier_filter: str,
    manifest_only: bool,
) -> ClaimResult:
    """Validate inputs and execute build + positive/negative checks for a single claim."""
    input_errors = verify_claim_inputs(family_dir, claim)
    if input_errors:
        return ClaimResult(
            family=family_dir.name,
            claim_id=claim.id,
            tier=claim.tier,
            status="failed",
            errors=input_errors,
        )

    if manifest_only:
        return ClaimResult(
            family=family_dir.name,
            claim_id=claim.id,
            tier=claim.tier,
            status="manifest_only",
        )

    if tier_filter != "all" and claim.tier != tier_filter:
        status = "deferred_heavy" if claim.tier == "heavy" else "manifest_only"
        return ClaimResult(
            family=family_dir.name,
            claim_id=claim.id,
            tier=claim.tier,
            status=status,
        )

    result = ClaimResult(family=family_dir.name, claim_id=claim.id, tier=claim.tier, status="passed")
    family_resolved = family_dir.resolve()
    root_resolved = root.resolve()

    with tempfile.TemporaryDirectory(prefix=f"tm-cert-{claim.id}-") as raw_tmp:
        tmp_root = Path(raw_tmp)
        build_dir = tmp_root / "build"
        scratch_dir = tmp_root / "tmp"
        build_dir.mkdir()
        scratch_dir.mkdir()
        mapping = {
            "{python}": sys.executable,
            "{build_dir}": str(build_dir),
            "{tmp_dir}": str(scratch_dir),
            "{family_dir}": str(family_resolved),
            "{repo_root}": str(root_resolved),
        }
        env = dict(os.environ)
        env.update(
            {
                "TRUTH_MINES_BUILD_DIR": str(build_dir),
                "TRUTH_MINES_TMP_DIR": str(scratch_dir),
                "TRUTH_MINES_FAMILY_DIR": str(family_resolved),
                "TRUTH_MINES_REPO_ROOT": str(root_resolved),
            }
        )

        for step in claim.build:
            step_cwd = family_resolved if step.cwd is None else (family_resolved / step.cwd).resolve()
            if not step_cwd.is_dir():
                err = f"build step `{step.name}` cwd does not exist: `{step.cwd}`"
                result.errors.append(err)
                result.build_results.append(CheckResult(step.name, "build", False, None, False, 0.0, err))
                result.status = "failed"
                return result
            argv = _expand_argv(step.argv, mapping)
            code, timed_out, wall, stdout, stderr, launch_err = _run_subprocess(
                argv, cwd=step_cwd, timeout=step.timeout_seconds, env=env
            )
            ok = launch_err is None and not timed_out and code == 0
            err = launch_err
            if not ok and err is None:
                snippet = (stderr or stdout).strip().splitlines()[-1:] or ["no output"]
                err = f"build step `{step.name}` exited with {code}: {snippet[0]}"
            result.build_results.append(CheckResult(step.name, "build", ok, code, timed_out, round(wall, 3), err))
            if not ok:
                result.errors.append(err or f"build step `{step.name}` failed")
                result.status = "failed"
                return result

        for check in claim.checks:
            check_cwd = family_resolved if check.cwd is None else (family_resolved / check.cwd).resolve()
            if not check_cwd.is_dir():
                err = f"check `{check.name}` cwd does not exist: `{check.cwd}`"
                result.errors.append(err)
                result.check_results.append(CheckResult(check.name, check.kind, False, None, False, 0.0, err))
                result.status = "failed"
                continue
            argv = _expand_argv(check.argv, mapping)
            code, timed_out, wall, stdout, stderr, launch_err = _run_subprocess(
                argv, cwd=check_cwd, timeout=check.timeout_seconds, env=env
            )
            err = launch_err
            if err is None:
                if check.kind == "positive":
                    if code != 0:
                        snippet = (stderr or stdout).strip().splitlines()[-1:] or ["no output"]
                        err = f"positive check `{check.name}` exited with {code}: {snippet[0]}"
                else:
                    if check.expect_exit is not None:
                        if code != check.expect_exit:
                            err = f"negative check `{check.name}` exited with {code}, expected {check.expect_exit}"
                    elif code == 0:
                        err = f"negative check `{check.name}` unexpectedly succeeded (exit 0)"
            if err is None:
                for sub in check.expect_stdout_contains:
                    if sub not in stdout:
                        err = f"check `{check.name}` stdout missing required substring {sub!r}"
                        break
            if err is None:
                for sub in check.expect_stderr_contains:
                    if sub not in stderr:
                        err = f"check `{check.name}` stderr missing required substring {sub!r}"
                        break

            ok = err is None
            result.check_results.append(CheckResult(check.name, check.kind, ok, code, timed_out, round(wall, 3), err))
            if not ok:
                result.errors.append(err)
                result.status = "failed"

    return result


def discover_all_families(root: Path) -> tuple[list[Path], list[str]]:
    """Return all family directories under `certificates/` plus structural layout errors."""
    certs_dir = root / CERTIFICATES_ROOT
    if not certs_dir.exists():
        return [], []
    if not certs_dir.is_dir():
        return [], [f"{CERTIFICATES_ROOT}: expected a directory"]
    families: list[Path] = []
    errors: list[str] = []
    for entry in sorted(certs_dir.iterdir()):
        if entry.name.startswith("."):
            continue
        if entry.is_dir():
            families.append(entry)
        elif entry.name not in ALLOWED_TOP_LEVEL_FILES:
            errors.append(
                f"{CERTIFICATES_ROOT}/{entry.name}: stray top-level file; place artifacts inside a family directory"
            )
    return families, errors


def discover_diff_families(root: Path, base_sha: str) -> tuple[list[Path], list[str], list[str]]:
    """Return touched existing families, deleted family names, and errors for `git diff base_sha`."""
    proc = subprocess.run(
        ["git", "diff", "--name-status", "-z", base_sha, "--", CERTIFICATES_ROOT],
        cwd=root,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        check=False,
    )
    if proc.returncode != 0:
        msg = proc.stderr.decode("utf-8", errors="replace").strip()
        return [], [], [f"git diff against `{base_sha}` failed: {msg}"]

    tokens = [tok.decode("utf-8", errors="surrogateescape") for tok in proc.stdout.split(b"\x00") if tok]
    touched_paths: list[str] = []
    idx = 0
    while idx < len(tokens):
        status = tokens[idx]
        idx += 1
        if status.startswith(("R", "C")):
            if idx + 1 < len(tokens):
                touched_paths.extend((tokens[idx], tokens[idx + 1]))
            idx += 2
        else:
            if idx < len(tokens):
                touched_paths.append(tokens[idx])
            idx += 1

    family_names: set[str] = set()
    errors: list[str] = []
    for rel_str in touched_paths:
        parts = PurePosixPath(rel_str).parts
        if len(parts) < 2 or parts[0] != CERTIFICATES_ROOT:
            continue
        if len(parts) == 2:
            if parts[1] not in ALLOWED_TOP_LEVEL_FILES and (root / CERTIFICATES_ROOT / parts[1]).exists():
                errors.append(
                    f"{rel_str}: stray top-level file; place artifacts inside a family directory"
                )
            continue
        family_names.add(parts[1])

    existing: list[Path] = []
    deleted: list[str] = []
    for name in sorted(family_names):
        family_dir = root / CERTIFICATES_ROOT / name
        if family_dir.is_dir():
            existing.append(family_dir)
        else:
            deleted.append(name)
    return existing, deleted, errors


def resolve_target_families(root: Path, targets: list[str]) -> tuple[list[Path], list[str]]:
    """Resolve user-supplied paths to `certificates/<family>` directories."""
    root_resolved = root.resolve()
    certs_resolved = (root_resolved / CERTIFICATES_ROOT).resolve()
    families: dict[str, Path] = {}
    errors: list[str] = []
    for raw in targets:
        candidate = (root_resolved / raw).resolve() if not Path(raw).is_absolute() else Path(raw).resolve()
        try:
            rel = candidate.relative_to(certs_resolved)
        except ValueError:
            errors.append(f"`{raw}` is not inside `{CERTIFICATES_ROOT}/`")
            continue
        if not rel.parts:
            all_fams, all_errs = discover_all_families(root)
            errors.extend(all_errs)
            for fam in all_fams:
                families[fam.name] = fam
            continue
        fam_dir = root / CERTIFICATES_ROOT / rel.parts[0]
        if not fam_dir.is_dir():
            errors.append(f"`{raw}` does not point to an existing certificate family directory")
            continue
        families[fam_dir.name] = fam_dir
    return [families[k] for k in sorted(families)], errors


def audit_certificates(
    root: Path,
    *,
    targets: list[str] | None = None,
    scan_all: bool = False,
    diff_base: str | None = None,
    tier: str = "standard",
    manifest_only: bool = False,
    require_all_tiers: bool = False,
) -> AuditReport:
    """Audit selected certificate families and return a structured report."""
    report = AuditReport(passed=True, tier=tier, manifest_only=manifest_only)
    family_map: dict[str, Path] = {}

    if scan_all:
        fams, errs = discover_all_families(root)
        report.errors.extend(errs)
        for fam in fams:
            family_map[fam.name] = fam
    if diff_base is not None:
        fams, deleted, errs = discover_diff_families(root, diff_base)
        report.errors.extend(errs)
        report.deleted_families.extend(deleted)
        for fam in fams:
            family_map[fam.name] = fam
    if targets:
        fams, errs = resolve_target_families(root, targets)
        report.errors.extend(errs)
        for fam in fams:
            family_map[fam.name] = fam

    families = [family_map[name] for name in sorted(family_map)]
    report.families = [fam.name for fam in families]

    for fam_dir in families:
        manifest, manifest_errors = load_manifest(root, fam_dir)
        if manifest_errors or manifest is None:
            report.errors.extend(manifest_errors)
            report.passed = False
            continue
        for claim in manifest.claims:
            cres = run_claim(root, fam_dir, claim, tier_filter=tier, manifest_only=manifest_only)
            report.claims.append(cres)
            if cres.status == "failed":
                report.passed = False
            elif cres.status == "deferred_heavy":
                report.deferred_heavy.append(f"{fam_dir.name}/{claim.id}")

    if report.errors:
        report.passed = False
    if require_all_tiers and report.deferred_heavy:
        report.errors.append(
            f"deferred heavy claim(s) not verified under `--require-all-tiers`: {', '.join(report.deferred_heavy)}"
        )
        report.passed = False
    return report


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("targets", nargs="*", help="Certificate family directories or files inside `certificates/`.")
    parser.add_argument("--root", default=".", help="Repository root (default: current directory).")
    parser.add_argument("--all", action="store_true", dest="scan_all", help="Audit every family under `certificates/`.")
    parser.add_argument("--diff", dest="diff_base", help="Audit every family under `certificates/` changed since BASE.")
    parser.add_argument(
        "--tier",
        choices=("standard", "heavy", "all"),
        default="standard",
        help="Resource tier to execute (default: standard).",
    )
    parser.add_argument(
        "--manifest-only",
        action="store_true",
        help="Validate manifest schemas and input SHA-256 digests without running commands.",
    )
    parser.add_argument(
        "--require-all-tiers",
        action="store_true",
        help="Fail if any `heavy` claim was deferred instead of executed.",
    )
    parser.add_argument("--json", action="store_true", dest="as_json", help="Emit structured JSON report.")
    args = parser.parse_args(argv)

    if not args.scan_all and args.diff_base is None and not args.targets:
        parser.error("specify at least one target path, `--all`, or `--diff BASE`")

    report = audit_certificates(
        Path(args.root),
        targets=args.targets,
        scan_all=args.scan_all,
        diff_base=args.diff_base,
        tier=args.tier,
        manifest_only=args.manifest_only,
        require_all_tiers=args.require_all_tiers,
    )

    if args.as_json:
        print(json.dumps(asdict(report), indent=2, sort_keys=True))
    else:
        status = "PASS" if report.passed else "FAIL"
        print(
            f"Certificate verification: {status} "
            f"(families={len(report.families)}, claims={len(report.claims)}, "
            f"deferred_heavy={len(report.deferred_heavy)}, errors={len(report.errors)})"
        )
        for err in report.errors:
            print(f"  ERROR: {err}")
        for claim in report.claims:
            print(f"  [{claim.status}] {claim.family}/{claim.claim_id} (tier={claim.tier})")
            for err in claim.errors:
                print(f"    ERROR: {err}")
    return 0 if report.passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
