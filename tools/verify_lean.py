#!/usr/bin/env python3
"""Verify Lean 4 proof files using Lean's kernel environment and axiom collector.

Runs `tools/audit_env.lean` inside Lean (`lean --run` or `lake env lean --run`)
so imports, local declarations (theorems, defs, instances, abbrevs, axioms,
private helpers, and macros), sorry warnings, kernel types, and axioms come
directly from Lean's elaborator rather than regex scraping or stdout parsing.
"""

from __future__ import annotations

import argparse
import dataclasses
import json
import os
import pathlib
import subprocess
import tempfile
import time
from typing import Iterable

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
BROAD_IMPORTS = frozenset({"Mathlib", "FormalConjecturesUtil"})
AUDIT_SCRIPT = pathlib.Path(__file__).resolve().with_name("audit_env.lean")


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


def find_lake_root(file_path: pathlib.Path) -> pathlib.Path | None:
    """Walk parent directories to find a Lake project root."""
    for parent in file_path.resolve().parents:
        if (parent / "lakefile.toml").is_file() or (parent / "lakefile.lean").is_file():
            return parent
    return None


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


def verify_file(
    file_path: pathlib.Path,
    *,
    theorems: Iterable[str] | None = None,
    allowed_axioms: frozenset[str] = ALLOWED_AXIOMS,
    allow_broad_mathlib: bool = False,
    allow_no_theorems: bool = False,
    standalone: bool = False,
    lean_bin: str = "lean",
    lake_bin: str = "lake",
    timeout_seconds: int = 300,
    audit_script: pathlib.Path = AUDIT_SCRIPT,
) -> VerificationResult:
    """Compile and audit a single Lean 4 file via Lean's kernel environment."""
    resolved = file_path.resolve()
    requested = tuple(theorems) if theorems else ()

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

    lean_version = _get_lean_version(cmd_prefix, cwd)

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
    )


def _build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Verify Lean 4 files for clean compilation, allowed axioms, and targeted imports."
    )
    parser.add_argument("files", nargs="+", type=pathlib.Path, help="Lean files to verify.")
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
        "--allow-no-theorems",
        action="store_true",
        help="Allow files that declare no non-private theorems or lemmas.",
    )
    parser.add_argument(
        "--standalone",
        action="store_true",
        help="Invoke `lean` directly even inside a Lake project.",
    )
    parser.add_argument("--lean-bin", default=os.environ.get("LEAN_BIN", "lean"), help="Lean executable path.")
    parser.add_argument("--lake-bin", default=os.environ.get("LAKE_BIN", "lake"), help="Lake executable path.")
    parser.add_argument("--timeout", type=int, default=300, help="Per-file timeout in seconds.")
    parser.add_argument("--json", action="store_true", help="Emit JSON results.")
    return parser


def main(argv: list[str] | None = None) -> int:
    args = _build_parser().parse_args(argv)
    results = [
        verify_file(
            path,
            theorems=args.theorems,
            allow_broad_mathlib=args.allow_broad_mathlib,
            allow_no_theorems=args.allow_no_theorems,
            standalone=args.standalone,
            lean_bin=args.lean_bin,
            lake_bin=args.lake_bin,
            timeout_seconds=args.timeout,
        )
        for path in args.files
    ]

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
            for name in r.theorems:
                if name in r.axioms:
                    ax_text = ", ".join(r.axioms[name]) if r.axioms[name] else "none"
                    print(f"  theorem {name}: axioms=[{ax_text}]")
                if name in r.types:
                    one_line = " ".join(r.types[name].split())
                    print(f"    type: {one_line}")
            for err in r.errors:
                print(f"  error: {err}")
            if not r.passed and r.stderr.strip():
                for line in r.stderr.strip().splitlines()[:10]:
                    print(f"  stderr: {line}")

    return 0 if all_passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
