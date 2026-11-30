#!/usr/bin/env python3
"""Verify Lean 4 proof files with kernel axiom and import checks.

This script checks that a Lean 4 file compiles cleanly, proves at least one
non-private theorem or lemma, depends only on standard Lean axioms, and avoids
broad Mathlib imports unless explicitly allowed.
"""

from __future__ import annotations

import argparse
import dataclasses
import json
import os
import pathlib
import re
import subprocess
import sys
import tempfile
import time
from typing import Iterable

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
BROAD_IMPORTS = frozenset({"Mathlib", "FormalConjecturesUtil"})

IDENT_HEAD = r"(?:«[^»]+»|(?:[^\W\d]|_)[\w']*)"
IDENT_SEG = r"(?:«[^»]+»|[\w']+)"
QUAL_NAME = rf"{IDENT_HEAD}(?:\.{IDENT_SEG})*"
ATTR_BLOCK = r"@\[[^\]]*\]"
DECL_PREFIX = rf"(?:{ATTR_BLOCK}\s+|(?:private|protected|public|noncomputable|unsafe|partial|meta)\s+)"

IMPORT_RE = re.compile(rf"^\s*(?:(?:public|private|meta)\s+)*import\s+({QUAL_NAME})")
NAMESPACE_RE = re.compile(rf"^\s*namespace\s+({QUAL_NAME})")
SECTION_RE = re.compile(rf"^\s*(?:{ATTR_BLOCK}\s*)*(?:public\s+)?section(?:\s+({QUAL_NAME}))?\b")
END_RE = re.compile(rf"^\s*end(?:\s+({QUAL_NAME}))?\s*$")
DECL_RE = re.compile(
    rf"^\s*(?P<mods>(?:{DECL_PREFIX})*)(?P<kind>theorem|lemma)\s+(?P<name>{QUAL_NAME})"
)
ATTR_STRIP_RE = re.compile(ATTR_BLOCK)


def _split_lean_name(name: str) -> list[str]:
    return re.findall(r"«[^»]+»|[^.]+", name)

AXIOM_LIST_RE = re.compile(r"^'([^']+)' depends on axioms: \[([^\]]*)\]\s*$")
AXIOM_NONE_RE = re.compile(r"^'([^']+)' does not depend on any axioms\s*$")
TYPE_START_PREFIX = "===TM_TYPE_START "
TYPE_END_PREFIX = "===TM_TYPE_END "
MARKER_SUFFIX = "==="


@dataclasses.dataclass(frozen=True)
class SourceInspection:
    imports: tuple[str, ...]
    broad_imports: tuple[str, ...]
    theorems: tuple[str, ...]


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


def strip_lean_comments_and_strings(source: str) -> str:
    """Replace Lean comments and string literals with spaces, preserving newlines."""
    out: list[str] = []
    i = 0
    n = len(source)
    block_depth = 0
    in_line_comment = False
    in_string = False

    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""

        if in_line_comment:
            if ch == "\n":
                in_line_comment = False
                out.append("\n")
            else:
                out.append(" ")
            i += 1
            continue

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue

        if in_string:
            if ch == "\\" and i + 1 < n:
                out.append(" " if nxt != "\n" else " \n")
                i += 2
            elif ch == '"':
                in_string = False
                out.append(" ")
                i += 1
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue

        if ch == "-" and nxt == "-":
            in_line_comment = True
            out.append("  ")
            i += 2
        elif ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
        elif ch == '"':
            in_string = True
            out.append(" ")
            i += 1
        else:
            out.append(ch)
            i += 1

    return "".join(out)


def _qualify_name(namespace_stack: list[tuple[str, list[str]]], raw_name: str) -> str:
    if raw_name.startswith("_root_."):
        return raw_name[len("_root_.") :]
    prefix: list[str] = []
    for kind, parts in namespace_stack:
        if kind == "namespace":
            prefix.extend(parts)
    if not prefix:
        return raw_name
    return ".".join(prefix) + "." + raw_name


def inspect_lean_source(source: str) -> SourceInspection:
    """Extract imports, broad Mathlib imports, and non-private theorem names."""
    cleaned = strip_lean_comments_and_strings(source)
    imports: list[str] = []
    broad_imports: list[str] = []
    theorems: list[str] = []
    scopes: list[tuple[str, list[str]]] = []

    for line in cleaned.splitlines():
        m_imp = IMPORT_RE.match(line)
        if m_imp:
            mod = m_imp.group(1)
            imports.append(mod)
            if mod in BROAD_IMPORTS:
                broad_imports.append(mod)
            continue

        m_ns = NAMESPACE_RE.match(line)
        if m_ns:
            scopes.append(("namespace", _split_lean_name(m_ns.group(1))))
            continue

        m_sec = SECTION_RE.match(line)
        if m_sec:
            sec_name = m_sec.group(1)
            scopes.append(("section", _split_lean_name(sec_name) if sec_name else []))
            continue

        m_end = END_RE.match(line)
        if m_end:
            end_name = m_end.group(1)
            if not scopes:
                continue
            if not end_name:
                scopes.pop()
            else:
                target_parts = _split_lean_name(end_name)
                for idx in range(len(scopes) - 1, -1, -1):
                    _, parts = scopes[idx]
                    if parts == target_parts:
                        del scopes[idx:]
                        break
            continue

        m_decl = DECL_RE.match(line)
        if m_decl:
            mods_without_attrs = ATTR_STRIP_RE.sub(" ", m_decl.group("mods"))
            if re.search(r"\bprivate\b", mods_without_attrs):
                continue
            full_name = _qualify_name(scopes, m_decl.group("name"))
            if full_name not in theorems:
                theorems.append(full_name)

    return SourceInspection(
        imports=tuple(imports),
        broad_imports=tuple(broad_imports),
        theorems=tuple(theorems),
    )


def find_lake_root(file_path: pathlib.Path) -> pathlib.Path | None:
    """Walk parent directories to find a Lake project root."""
    for parent in file_path.resolve().parents:
        if (parent / "lakefile.toml").is_file() or (parent / "lakefile.lean").is_file():
            return parent
    return None


def parse_axiom_output(output: str) -> dict[str, list[str]]:
    """Parse Lean `#print axioms` lines into a mapping of theorem name to axioms."""
    parsed: dict[str, list[str]] = {}
    for line in output.splitlines():
        m_list = AXIOM_LIST_RE.match(line.strip())
        if m_list:
            name = m_list.group(1)
            raw_axioms = [item.strip() for item in m_list.group(2).split(",") if item.strip()]
            parsed[name] = raw_axioms
            continue
        m_none = AXIOM_NONE_RE.match(line.strip())
        if m_none:
            parsed[m_none.group(1)] = []
    return parsed


def parse_type_output(output: str) -> dict[str, str]:
    """Parse marker-delimited Lean `#check` output into a mapping of theorem name to type."""
    parsed: dict[str, str] = {}
    current: str | None = None
    buf: list[str] = []
    for line in output.splitlines():
        stripped = line.strip()
        if stripped.startswith(TYPE_START_PREFIX) and stripped.endswith(MARKER_SUFFIX):
            current = stripped[len(TYPE_START_PREFIX) : -len(MARKER_SUFFIX)]
            buf = []
            continue
        if current is not None and stripped == f"{TYPE_END_PREFIX}{current}{MARKER_SUFFIX}":
            raw = "\n".join(buf).strip()
            if raw:
                parsed[current] = raw
            current = None
            buf = []
            continue
        if current is not None:
            buf.append(line)
    return parsed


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
    except OSError:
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
) -> VerificationResult:
    """Compile and audit a single Lean 4 file."""
    resolved = file_path.resolve()
    source = resolved.read_text(encoding="utf-8")
    inspection = inspect_lean_source(source)

    target_theorems = tuple(theorems) if theorems else inspection.theorems
    errors: list[str] = []

    if inspection.broad_imports and not allow_broad_mathlib:
        joined = ", ".join(inspection.broad_imports)
        errors.append(
            f"broad import not allowed ({joined}); use targeted Mathlib.* imports "
            "or pass --allow-broad-mathlib"
        )

    if not target_theorems and not allow_no_theorems:
        errors.append("no non-private theorem or lemma declarations found")

    lake_root = None if standalone else find_lake_root(resolved)
    if lake_root is not None:
        cmd_prefix = [lake_bin, "env", lean_bin]
        mode = "lake"
        cwd = lake_root
    else:
        cmd_prefix = [lean_bin]
        mode = "standalone"
        cwd = resolved.parent

    if errors:
        return VerificationResult(
            file=str(file_path),
            passed=False,
            mode=mode,
            lean_version=None,
            wall_seconds=0.0,
            exit_code=-1,
            theorems=target_theorems,
            types={},
            axioms={},
            disallowed_axioms={},
            missing_axiom_reports=target_theorems,
            broad_imports=inspection.broad_imports,
            errors=tuple(errors),
            stdout="",
            stderr="",
        )

    lean_version = _get_lean_version(cmd_prefix, cwd)

    probe_lines: list[str] = []
    for name in target_theorems:
        probe_lines.append(f'#eval IO.println "{TYPE_START_PREFIX}{name}{MARKER_SUFFIX}"')
        probe_lines.append(f"#check @_root_.{name}")
        probe_lines.append(f'#eval IO.println "{TYPE_END_PREFIX}{name}{MARKER_SUFFIX}"')
        probe_lines.append(f"#print axioms _root_.{name}")
    wrapped_source = source.rstrip() + "\n\n" + "\n".join(probe_lines) + "\n"

    start = time.monotonic()
    exit_code = -1
    stdout = ""
    stderr = ""

    with tempfile.NamedTemporaryFile(
        mode="w",
        encoding="utf-8",
        suffix=".lean",
        prefix="truth_mines_verify_",
        delete=False,
    ) as tmp:
        tmp.write(wrapped_source)
        tmp_path = pathlib.Path(tmp.name)

    try:
        proc = subprocess.run(
            [*cmd_prefix, str(tmp_path)],
            cwd=cwd,
            capture_output=True,
            text=True,
            timeout=timeout_seconds,
            check=False,
        )
        exit_code = proc.returncode
        stdout = proc.stdout
        stderr = proc.stderr
    except OSError as exc:
        errors.append(f"failed to run Lean verifier: {exc}")
    except subprocess.TimeoutExpired as exc:
        errors.append(f"Lean verification timed out after {timeout_seconds}s")
        stdout = exc.stdout.decode("utf-8", errors="replace") if isinstance(exc.stdout, bytes) else (exc.stdout or "")
        stderr = exc.stderr.decode("utf-8", errors="replace") if isinstance(exc.stderr, bytes) else (exc.stderr or "")
    finally:
        try:
            tmp_path.unlink()
        except OSError:
            pass

    wall_seconds = round(time.monotonic() - start, 3)

    if exit_code != 0 and not errors:
        errors.append(f"Lean exited with status {exit_code}")

    combined = stdout + "\n" + stderr
    all_axioms = parse_axiom_output(combined)
    parsed_types = parse_type_output(combined)
    checked_types: dict[str, str] = {name: parsed_types[name] for name in target_theorems if name in parsed_types}
    checked_axioms: dict[str, list[str]] = {}
    disallowed: dict[str, list[str]] = {}
    missing: list[str] = []

    for name in target_theorems:
        if name not in all_axioms:
            missing.append(name)
            continue
        used = all_axioms[name]
        checked_axioms[name] = used
        bad = [ax for ax in used if ax not in allowed_axioms]
        if bad:
            disallowed[name] = bad

    if missing:
        errors.append("missing axiom report for: " + ", ".join(missing))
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
        missing_axiom_reports=tuple(missing),
        broad_imports=inspection.broad_imports,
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
