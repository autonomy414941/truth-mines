#!/usr/bin/env python3
"""Unified pre-merge submission gate for Truth Mines.

Runs deterministic local checks over explicit targets or a git diff:
- Privacy and public-repository leak scan (generic rules plus optional operator deny rules)
- Certificate Python verifier AST check (blocks bare `assert` that `-O` would strip)
- Unsound LRAT checker scan (blocks `drat-trim` `lrat-check` / `c VERIFIED` in `certificates/` and `papers/` scripts)
- Lean static hygiene scan (missing local `TruthMines.*` imports, broad imports, suppression directives, `sorry`, `native_decide`, `axiom`, `#print axioms`, `Core/` layout/subject/namespace/isolation checks, and `Results/<Pkg>/` statement/solution layout and `module` ratchet checks)

Usage:
    python3 tools/check_submission.py certificates/krzyz-eighth-exact
    python3 tools/check_submission.py --diff main
"""
from __future__ import annotations

import argparse
import ast
import dataclasses
import io
import ipaddress
import json
import os
import re
import subprocess
import sys
import tokenize
from collections import deque
from collections.abc import Iterable, Iterator, Sequence
from pathlib import Path
from typing import Literal

if __package__:
    from . import verify_lean
else:
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    import verify_lean  # noqa: E402

Severity = Literal["error", "warning"]

PRIVACY_SCAN_SUFFIXES: frozenset[str] = frozenset(
    {
        ".py",
        ".lean",
        ".md",
        ".tex",
        ".json",
        ".jsonl",
        ".csv",
        ".yml",
        ".yaml",
        ".toml",
        ".txt",
        ".sh",
        ".bib",
    }
)
_PRIVACY_CHUNK_CHARS = 1024 * 1024
_PRIVACY_OVERLAP_CHARS = 16 * 1024
_PRIVACY_BOUNDARY_GUARD_CHARS = 256
_INLINE_CREDENTIAL_STEMS: tuple[str, ...] = ("key", "token", "secret", "passw")
DENY_PATTERNS_ENV = "CHECK_SUBMISSION_DENY_PATTERNS"
SKIPPED_DIR_NAMES: frozenset[str] = frozenset({".git", ".lake", ".venv", "__pycache__", "node_modules"})

_DOC_IPV4_NETWORKS: tuple[ipaddress.IPv4Network, ...] = (
    ipaddress.IPv4Network("127.0.0.0/8"),
    ipaddress.IPv4Network("0.0.0.0/32"),
    ipaddress.IPv4Network("192.0.2.0/24"),
    ipaddress.IPv4Network("198.51.100.0/24"),
    ipaddress.IPv4Network("203.0.113.0/24"),
)

_PRIVACY_RULES: tuple[tuple[str, re.Pattern[str], str], ...] = (
    (
        "unix_home_path",
        re.compile(r"(?<![A-Za-z0-9_])/(?:home|Users)/[A-Za-z0-9._-]+/"),
        "Personal home directory path found. Use a relative path or a generic placeholder.",
    ),
    (
        "windows_home_path",
        re.compile(r"(?<![A-Za-z0-9_])[A-Za-z]:[/\\]Users[/\\][A-Za-z0-9._-]+[/\\]"),
        "Windows user directory path found. Use a relative path or a generic placeholder.",
    ),
    (
        "private_key_header",
        re.compile(r"-{5}BEGIN (?:[A-Z0-9]+ )?PRIVATE KEY-{5}"),
        "Private key header found. Remove private keys before committing.",
    ),
    (
        "github_token",
        re.compile(r"\b(?:(?:ghp|gho|ghu|ghs|ghr)_[A-Za-z0-9]{20,}|github_pat_[A-Za-z0-9_]{20,})\b"),
        "GitHub token pattern found. Remove credentials before committing.",
    ),
    (
        "api_secret_sk",
        re.compile(r"\bsk-(?:proj-|ant-)?[A-Za-z0-9_-]{20,}\b"),
        "API secret key prefix found. Remove credentials before committing.",
    ),
    (
        "google_api_key",
        re.compile(r"\bAIza[0-9A-Za-z_-]{30,}\b"),
        "Google API key pattern found. Remove credentials before committing.",
    ),
    (
        "aws_access_key",
        re.compile(r"\bAKIA[0-9A-Z]{16}\b"),
        "AWS access key ID pattern found. Remove credentials before committing.",
    ),
    (
        "inline_credential",
        re.compile(
            r"""(?i)\b(?:api_key|apikey|access_token|auth_token|client_secret|private_key|secret_key|password|passwd)\s*[:=]\s*["']([A-Za-z0-9+/=._-]{12,})["']"""
        ),
        "Inline credential assignment found. Read secrets from environment variables instead.",
    ),
)

_URL_IPV4_RE = re.compile(
    r"(?:https?|ssh|sftp|ftp|git|rsync|scp|tcp|ws|wss)://(?:[^/\s@]+@)?(\d{1,3}(?:\.\d{1,3}){3})(?::\d+)?(?=[/\s:\"'`)\]]|$)"
)
_SSH_USER_IPV4_RE = re.compile(
    r"(?<![A-Za-z0-9._%+-])[A-Za-z0-9._-]+@(\d{1,3}(?:\.\d{1,3}){3})(?=[:/\s\"'`)\]]|$)"
)
_SSH_CMD_IPV4_RE = re.compile(
    r"\b(?:ssh|scp|sftp|rsync)\s+(?:-[A-Za-z0-9]+(?:\s+\S+)?\s+)*(\d{1,3}(?:\.\d{1,3}){3})(?=[:/\s\"'`)\]]|$)"
)

_BROAD_IMPORT_RE = re.compile(
    rf"^\s*(?:(?:public|private|meta)\s+)*import\s+({'|'.join(re.escape(name) for name in sorted(verify_lean.BROAD_IMPORTS))})(?:\s|$)"
)
_UNSOUND_LRAT_CHECK_RE = re.compile(r"(?:\blrat[-_]check\b|\bLRAT_CHECK\b|\bc VERIFIED\b)")
_SORRY_RE = re.compile(r"(?<![A-Za-z0-9_'])sorry(?![A-Za-z0-9_'])")
_NATIVE_DECIDE_RE = re.compile(r"(?<![A-Za-z0-9_'])native_decide(?![A-Za-z0-9_'])")
_AXIOM_DECL_RE = re.compile(r"^\s*(?:(?:private|protected|noncomputable|unsafe)\s+)*axiom\b")
_OPAQUE_DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:public|private|protected|noncomputable|unsafe|partial|meta|nonrec)\s+)*opaque\b"
)
_PRINT_AXIOMS_RE = re.compile(r"^\s*#print\s+axioms\b")
_LEAN_MODULE_LINE_RE = re.compile(r"^\s*module(?:\s|$)")
_LEAN_PRELUDE_LINE_RE = re.compile(r"^\s*prelude(?:\s|$)")
_LEAN_NAMESPACE_LINE_RE = re.compile(r"^\s*namespace\s+([A-Za-z0-9_.']+)")
_LEAN_NS_STACK_ALLOW_RE = re.compile(
    r"^\s*(?:(?:(?:public|private|noncomputable)\s+)*section(?:\s|$)|(?:open|set_option|variable|universe|suppress_compilation)\b)"
)

# Mathematical top-level directories of Mathlib v4.35.0
# (excluding meta/tooling/container dirs: Basic, Control, Data, Deprecated,
# Lean, Tactic, Testing, Util).
MATHLIB_CORE_SUBJECT_DIRS: frozenset[str] = frozenset(
    {
        "Algebra",
        "AlgebraicGeometry",
        "AlgebraicTopology",
        "Analysis",
        "CategoryTheory",
        "Combinatorics",
        "Computability",
        "Condensed",
        "Dynamics",
        "FieldTheory",
        "Geometry",
        "GroupTheory",
        "InformationTheory",
        "LinearAlgebra",
        "Logic",
        "MeasureTheory",
        "ModelTheory",
        "NumberTheory",
        "Order",
        "Probability",
        "RepresentationTheory",
        "RingTheory",
        "SetTheory",
        "Topology",
    }
)

# Existing Truth Mines domain directories outside Mathlib's top-level layout.
EXTRA_CORE_SUBJECT_DIRS: frozenset[str] = frozenset(
    {
        "Automata",
        "Complexity",
        "Distributed",
        "GameTheory",
        "OperatorTheory",
        "Verification",
    }
)

CORE_SUBJECT_DIRS: frozenset[str] = MATHLIB_CORE_SUBJECT_DIRS | EXTRA_CORE_SUBJECT_DIRS

_NON_NEWLINE_RE = re.compile(r"[^\n]")
_LEAN_CODE_TOKEN_RE = re.compile(r'--|/-|r#*"|"|\'')
_LEAN_BLOCK_TOKEN_RE = re.compile(r"/-|-/")
_LEAN_STR_TOKEN_RE = re.compile(r'\\.|"', re.DOTALL)
_LEAN_HEADER_TOP_TOK_RE = re.compile(r"/-|--")
_LEAN_HEADER_BLK_TOK_RE = re.compile(r"/-|-/")
_LEAN_HEADER_KEYWORD_RE = re.compile(r"^(?:module|prelude)(?=\s|$)")
_LEAN_HEADER_IMPORT_RE = re.compile(
    r"^(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?(\S+)"
)


@dataclasses.dataclass(frozen=True)
class Finding:
    check: str
    severity: Severity
    path: str
    message: str
    line: int | None = None


@dataclasses.dataclass(frozen=True)
class ResolvedTargets:
    files: tuple[Path, ...]
    lean_files: tuple[Path, ...]
    target_labels: tuple[str, ...]
    added_lean_files: frozenset[Path] = frozenset()
    diff_base: str | None = None
    deleted_paths: frozenset[str] = frozenset()
    deleted_lean_paths: frozenset[str] = frozenset()


@dataclasses.dataclass(frozen=True)
class SubmissionReport:
    root: str
    targets: tuple[str, ...]
    checks_run: tuple[str, ...]
    findings: tuple[Finding, ...]

    @property
    def passed(self) -> bool:
        return all(finding.severity != "error" for finding in self.findings)

    @property
    def errors(self) -> tuple[Finding, ...]:
        return tuple(finding for finding in self.findings if finding.severity == "error")

    @property
    def warnings(self) -> tuple[Finding, ...]:
        return tuple(finding for finding in self.findings if finding.severity == "warning")


def _rel_path(root: Path, path: Path) -> Path | None:
    try:
        return path.resolve().relative_to(root.resolve())
    except ValueError:
        return None


def _rel_posix(root: Path, path: Path) -> str:
    rel = _rel_path(root, path)
    return rel.as_posix() if rel is not None else path.as_posix()


def _is_under_dir(root: Path, path: Path, top_dir: str) -> bool:
    rel = _rel_path(root, path)
    return bool(rel is not None and rel.parts and rel.parts[0] == top_dir)


def is_python_test_file(path: Path) -> bool:
    """Return True for pytest/unittest test files and conftest modules."""
    name = path.name
    return path.suffix == ".py" and (
        name.startswith("test_") or name.endswith("_test.py") or name == "conftest.py"
    )


def find_verifier_asserts(path: Path) -> list[int]:
    """Return sorted 1-based line numbers of all `ast.Assert` statements in a Python file."""
    source = path.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(path))
    return sorted({node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert)})


def _is_lean_id_char(ch: str) -> bool:
    return ch.isalnum() or ch in {"_", "'"}


def _blank_preserving_newlines(chunk: str) -> str:
    if "\n" not in chunk:
        return " " * len(chunk)
    return _NON_NEWLINE_RE.sub(" ", chunk)


def _lean_char_literal_length(text: str, start: int) -> int:
    if start > 0 and _is_lean_id_char(text[start - 1]):
        return 0
    n = len(text)
    if start + 3 < n and text[start + 1] == "\\" and text[start + 3] == "'":
        return 4
    if start + 2 < n and text[start + 1] not in {"\\", "\n", "'"} and text[start + 2] == "'":
        return 3
    return 0


def strip_lean_comments_and_strings(text: str) -> str:
    """Strip Lean comments and string literals while preserving line numbers."""
    out: list[str] = []
    n = len(text)
    i = 0

    while i < n:
        match = _LEAN_CODE_TOKEN_RE.search(text, i)
        if match is None:
            out.append(text[i:])
            break

        start, end = match.span()
        tok = match.group(0)
        if start > i:
            out.append(text[i:start])

        if tok == "--":
            nl = text.find("\n", end)
            if nl == -1:
                out.append(" " * (n - start))
                break
            out.append(" " * (nl - start))
            out.append("\n")
            i = nl + 1
            continue

        if tok == "/-":
            depth = 1
            pos = end
            while depth > 0:
                bmatch = _LEAN_BLOCK_TOKEN_RE.search(text, pos)
                if bmatch is None:
                    pos = n
                    break
                depth += 1 if bmatch.group(0) == "/-" else -1
                pos = bmatch.end()
            out.append(_blank_preserving_newlines(text[start:pos]))
            i = pos
            continue

        if tok.startswith("r"):
            if start > 0 and _is_lean_id_char(text[start - 1]):
                out.append(text[start : end - 1])
                i = end - 1
                continue
            hashes = len(tok) - 2
            closer = '"' + ("#" * hashes)
            close_idx = text.find(closer, end)
            pos = n if close_idx == -1 else close_idx + len(closer)
            out.append(_blank_preserving_newlines(text[start:pos]))
            i = pos
            continue

        if tok == '"':
            pos = end
            while pos < n:
                smatch = _LEAN_STR_TOKEN_RE.search(text, pos)
                if smatch is None:
                    pos = n
                    break
                pos = smatch.end()
                if smatch.group(0) == '"':
                    break
            out.append(_blank_preserving_newlines(text[start:pos]))
            i = pos
            continue

        if tok == "'":
            char_len = _lean_char_literal_length(text, start)
            if char_len:
                out.append(" " * char_len)
                i = start + char_len
                continue

        out.append(tok)
        i = end

    return "".join(out)


def _scan_raw_lean_directives(text: str, rel_path: str) -> list[Finding]:
    if "guard_msgs" not in text and "skipKernelTC" not in text and "sorry" not in text:
        return []

    tokens: list[tuple[str, int]] = []
    line = 1
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        if ch == "\n":
            line += 1
            i += 1
        elif ch.isspace() or ch in {"«", "»"}:
            i += 1
        elif ch == ".":
            tokens.append((".", line))
            i += 1
        elif ch.isalnum() or ch == "_":
            start = i
            start_line = line
            i += 1
            while i < n and (text[i].isalnum() or text[i] == "_"):
                i += 1
            tokens.append((text[start:i], start_line))
        else:
            tokens.append((ch, line))
            i += 1

    findings: list[Finding] = []
    total = len(tokens)
    for idx, (tok, lineno) in enumerate(tokens):
        if tok == "guard_msgs":
            findings.append(
                Finding(
                    check="lean_static",
                    severity="error",
                    path=rel_path,
                    line=lineno,
                    message="Disallowed Lean suppression directive `guard_msgs`.",
                )
            )
        elif tok == "skipKernelTC":
            findings.append(
                Finding(
                    check="lean_static",
                    severity="error",
                    path=rel_path,
                    line=lineno,
                    message="Disallowed Lean kernel-bypass directive `skipKernelTC`.",
                )
            )
        elif (
            tok == "warn"
            and idx + 2 < total
            and tokens[idx + 1][0] == "."
            and tokens[idx + 2][0] == "sorry"
        ):
            findings.append(
                Finding(
                    check="lean_static",
                    severity="error",
                    path=rel_path,
                    line=lineno,
                    message="Disallowed Lean suppression directive `warn.sorry`.",
                )
            )
    return findings


def _extract_lean_header_imports_from_lines(lines: Iterable[str]) -> list[tuple[int, str]]:
    """Return `(1-based line, module)` pairs from a Lean file's import header."""
    imports: list[tuple[int, str]] = []
    depth = 0
    for lineno, raw in enumerate(lines, start=1):
        out: list[str] = []
        pos = 0
        while True:
            tok_re = _LEAN_HEADER_TOP_TOK_RE if depth == 0 else _LEAN_HEADER_BLK_TOK_RE
            match = tok_re.search(raw, pos)
            if match is None:
                break
            if depth == 0:
                out.append(raw[pos : match.start()])
                if match.group(0) == "--":
                    pos = len(raw)
                    break
                depth = 1
            else:
                depth += 1 if match.group(0) == "/-" else -1
                if depth == 0:
                    out.append(" ")
            pos = match.end()
        if depth == 0:
            out.append(raw[pos:])
        rest = "".join(out).strip()
        while rest:
            kw_match = _LEAN_HEADER_KEYWORD_RE.match(rest)
            if kw_match is not None:
                rest = rest[kw_match.end() :].lstrip()
                continue
            imp_match = _LEAN_HEADER_IMPORT_RE.match(rest)
            if imp_match is not None:
                imports.append((lineno, imp_match.group(1)))
                rest = rest[imp_match.end() :].lstrip()
                continue
            return imports
    return imports


def extract_lean_header_imports(text: str) -> list[tuple[int, str]]:
    """Return `(1-based line, module)` pairs from a Lean source string's import header."""
    return _extract_lean_header_imports_from_lines(text.splitlines())


def _extract_lean_header_imports_file(path: Path) -> list[tuple[int, str]]:
    with path.open("r", encoding="utf-8") as fh:
        return _extract_lean_header_imports_from_lines(fh)


def _resolve_local_truthmines_import(root: Path, mod: str) -> Path | None:
    """Return expected `.lean` file path for a local `TruthMines` module, or None if malformed."""
    parts = mod.split(".")
    if not parts or parts[0] != "TruthMines":
        return None
    if any(not part or part in {".", ".."} or "/" in part or "\\" in part for part in parts):
        return None
    return root.joinpath(*parts).with_suffix(".lean")


def _check_local_truthmines_imports_in_header(
    root: Path,
    rel_path: str,
    header_imports: Sequence[tuple[int, str]],
) -> tuple[list[Finding], list[Path]]:
    """Validate local `TruthMines.*` imports in one file header; return `(findings, existing_deps)`."""
    findings: list[Finding] = []
    existing_deps: list[Path] = []
    for lineno, mod in header_imports:
        if mod != "TruthMines" and not mod.startswith("TruthMines."):
            continue
        dep = _resolve_local_truthmines_import(root, mod)
        if dep is None:
            findings.append(
                Finding(
                    check="lean_static",
                    severity="error",
                    path=rel_path,
                    line=lineno,
                    message=(
                        f"Malformed local import `{mod}`: expected a valid `TruthMines.*` module path."
                    ),
                )
            )
            continue
        if not dep.is_file():
            expected_rel = _rel_posix(root, dep)
            findings.append(
                Finding(
                    check="lean_static",
                    severity="error",
                    path=rel_path,
                    line=lineno,
                    message=(
                        f"Missing local import `{mod}`: expected `{expected_rel}` does not exist."
                    ),
                )
            )
            continue
        existing_deps.append(dep)
    return findings, existing_deps


def _is_core_lean_path(rel_path: str) -> bool:
    return rel_path.startswith("TruthMines/Core/") and rel_path.endswith(".lean")


def _is_results_lean_path(rel_path: str) -> bool:
    return rel_path.startswith("TruthMines/Results/") and rel_path.endswith(".lean")


def _parse_results_lean_path(rel_path: str) -> tuple[str, tuple[str, ...]] | None:
    """Return `(pkg, subparts)` for `TruthMines/Results/<Pkg>/.../*.lean`, else `None`."""
    if not _is_results_lean_path(rel_path):
        return None
    parts = rel_path.split("/")
    if len(parts) < 4:
        return None
    return parts[2], tuple(parts[3:])


def _is_allowed_statement_local_import(pkg: str, subparts: tuple[str, ...], mod: str) -> bool:
    """Return True if local `TruthMines.*` import `mod` is allowed in a `Results/<Pkg>/Statement*` file."""
    if mod.startswith("TruthMines.Core."):
        return True
    if not mod.startswith("TruthMines.Results."):
        return False
    m_parts = mod.split(".")
    if len(m_parts) < 4:
        return False
    target_pkg = m_parts[2]
    rest = m_parts[3:]
    if target_pkg == pkg:
        # Own Statement.lean and Statement/<Name>.lean may only import 1-level own Statement.<Sub>.
        return len(rest) == 2 and rest[0] == "Statement"
    # Cross-package imports may target another result package's Statement or 1-level Statement.<Sub>.
    return rest == ["Statement"] or (len(rest) == 2 and rest[0] == "Statement")


def _is_allowed_transitive_statement_import(pkg: str, is_stmt_sub: bool, mod: str) -> bool:
    """Return True if a transitively reached local `TruthMines.*` import is allowed in a statement closure."""
    if mod.startswith("TruthMines.Core."):
        return True
    if not mod.startswith("TruthMines.Results."):
        return False
    m_parts = mod.split(".")
    if len(m_parts) < 4:
        return False
    target_pkg = m_parts[2]
    rest = m_parts[3:]
    if target_pkg == pkg and is_stmt_sub:
        return len(rest) == 2 and rest[0] == "Statement"
    return rest == ["Statement"] or (len(rest) == 2 and rest[0] == "Statement")


def _has_lean_module_header(stripped: str) -> bool:
    for line in stripped.splitlines():
        if not line.strip():
            continue
        if _LEAN_PRELUDE_LINE_RE.match(line):
            continue
        return _LEAN_MODULE_LINE_RE.match(line) is not None
    return False


def _first_lean_namespace_prefix(stripped: str) -> tuple[int, str] | None:
    """Return `(lineno, namespace_prefix)` for the first top-level `namespace` chain, or `None`."""
    first_line: int | None = None
    parts: list[str] = []
    for lineno, line in enumerate(stripped.splitlines(), start=1):
        if not line.strip():
            continue
        match = _LEAN_NAMESPACE_LINE_RE.match(line)
        if match is not None:
            if first_line is None:
                first_line = lineno
            parts.append(match.group(1))
            continue
        if parts:
            if _LEAN_NS_STACK_ALLOW_RE.match(line):
                continue
            break
    if first_line is None:
        return None
    return first_line, ".".join(parts)


def check_lean_static_text(
    text: str,
    rel_path: str,
    *,
    stripped_text: str | None = None,
    root: Path | None = None,
    require_subject_namespace: bool = False,
) -> list[Finding]:
    """Run static Lean hygiene checks on a single file's text."""
    findings = _scan_raw_lean_directives(text, rel_path)
    is_core = _is_core_lean_path(rel_path)
    is_results = _is_results_lean_path(rel_path)
    header_imports = extract_lean_header_imports(text) if (root is not None or is_core or is_results) else []
    if root is not None:
        local_findings, _ = _check_local_truthmines_imports_in_header(root, rel_path, header_imports)
        findings.extend(local_findings)
    stripped = strip_lean_comments_and_strings(text) if stripped_text is None else stripped_text

    if is_results:
        parts = rel_path.split("/")
        if len(parts) == 3:
            findings.append(
                Finding(
                    check="lean_static",
                    severity="error",
                    path=rel_path,
                    line=1,
                    message=(
                        "Root-level Lean module under `TruthMines/Results/` is disallowed. "
                        "Place result packages in `TruthMines/Results/<Pkg>/` with `Statement.lean` and `Solution.lean`."
                    ),
                )
            )
        else:
            parsed = _parse_results_lean_path(rel_path)
            if parsed is not None:
                pkg, subparts = parsed
                is_stmt_root = subparts == ("Statement.lean",)
                is_stmt_dir = len(subparts) >= 2 and subparts[0] == "Statement"
                if is_stmt_dir and len(subparts) > 2:
                    findings.append(
                        Finding(
                            check="lean_static",
                            severity="error",
                            path=rel_path,
                            line=1,
                            message=(
                                f"Statement submodules under `TruthMines/Results/{pkg}/Statement/` must be at most "
                                "one level deep (`Statement/<Name>.lean`)."
                            ),
                        )
                    )
                if is_stmt_root or is_stmt_dir:
                    if not _has_lean_module_header(stripped):
                        findings.append(
                            Finding(
                                check="lean_static",
                                severity="error",
                                path=rel_path,
                                line=1,
                                message=(
                                    f"Statement file `{rel_path}` under `TruthMines/Results/` "
                                    "must start with a `module` header."
                                ),
                            )
                        )
                    for lineno, mod in header_imports:
                        if (mod == "TruthMines" or mod.startswith("TruthMines.")) and not _is_allowed_statement_local_import(
                            pkg, subparts, mod
                        ):
                            findings.append(
                                Finding(
                                    check="lean_static",
                                    severity="error",
                                    path=rel_path,
                                    line=lineno,
                                    message=(
                                        f"Disallowed local import `{mod}` in statement file `{rel_path}`. "
                                        f"Statement files may only import `Mathlib.*`, `TruthMines.Core.*`, "
                                        f"own `TruthMines.Results.{pkg}.Statement.*`, or other "
                                        "`TruthMines.Results.<OtherPkg>.Statement*` modules."
                                    ),
                                )
                            )
                    for lineno, line in enumerate(stripped.splitlines(), start=1):
                        if _OPAQUE_DECL_RE.match(line):
                            findings.append(
                                Finding(
                                    check="lean_static",
                                    severity="error",
                                    path=rel_path,
                                    line=lineno,
                                    message=f"Disallowed `opaque` declaration in statement file `{rel_path}`.",
                                )
                            )

    if is_core:
        parts = rel_path.split("/")
        if len(parts) == 3:
            findings.append(
                Finding(
                    check="lean_static",
                    severity="error",
                    path=rel_path,
                    line=1,
                    message=(
                        "Root-level Lean module under `TruthMines/Core/` is disallowed. "
                        "Place shared modules in a subject subdirectory (e.g., `TruthMines/Core/<Subject>/...`)."
                    ),
                )
            )
        elif len(parts) >= 4:
            subject = parts[2]
            if subject not in CORE_SUBJECT_DIRS:
                allowed_list = ", ".join(sorted(CORE_SUBJECT_DIRS))
                findings.append(
                    Finding(
                        check="lean_static",
                        severity="error",
                        path=rel_path,
                        line=1,
                        message=(
                            f"Unapproved `TruthMines/Core/` subject directory `{subject}`. "
                            f"Allowed subject directories: {allowed_list}."
                        ),
                    )
                )
            elif require_subject_namespace:
                ns_info = _first_lean_namespace_prefix(stripped)
                expected_prefix = f"TruthMines.Core.{subject}"
                if ns_info is not None:
                    ns_line, ns_prefix = ns_info
                    if ns_prefix != expected_prefix and not ns_prefix.startswith(f"{expected_prefix}."):
                        findings.append(
                            Finding(
                                check="lean_static",
                                severity="error",
                                path=rel_path,
                                line=ns_line,
                                message=(
                                    f"New `TruthMines/Core/{subject}/` module declares namespace `{ns_prefix}`, "
                                    f"expected `{expected_prefix}` or `{expected_prefix}.*`."
                                ),
                            )
                        )
        if not _has_lean_module_header(stripped):
            findings.append(
                Finding(
                    check="lean_static",
                    severity="error",
                    path=rel_path,
                    line=1,
                    message="Modules under `TruthMines/Core/` must start with a `module` header.",
                )
            )
        for lineno, mod in header_imports:
            if (mod == "TruthMines" or mod.startswith("TruthMines.")) and not mod.startswith("TruthMines.Core."):
                findings.append(
                    Finding(
                        check="lean_static",
                        severity="error",
                        path=rel_path,
                        line=lineno,
                        message=(
                            f"Upward import `{mod}` from `TruthMines/Core/` is disallowed. "
                            "Core modules may only import `TruthMines.Core.*` locally."
                        ),
                    )
                )

    for lineno, line in enumerate(stripped.splitlines(), start=1):
        broad = _BROAD_IMPORT_RE.match(line)
        if broad:
            findings.append(
                Finding(
                    check="lean_static",
                    severity="error",
                    path=rel_path,
                    line=lineno,
                    message=(
                        f"Broad import `{broad.group(1)}` is disallowed. "
                        "Import only the specific submodules needed."
                    ),
                )
            )
        if _SORRY_RE.search(line):
            findings.append(
                Finding(
                    check="lean_static",
                    severity="error",
                    path=rel_path,
                    line=lineno,
                    message="Bare `sorry` found in Lean source.",
                )
            )
        if _NATIVE_DECIDE_RE.search(line):
            findings.append(
                Finding(
                    check="lean_static",
                    severity="error",
                    path=rel_path,
                    line=lineno,
                    message="Disallowed `native_decide` tactic found in Lean source.",
                )
            )
        if _AXIOM_DECL_RE.match(line):
            findings.append(
                Finding(
                    check="lean_static",
                    severity="error",
                    path=rel_path,
                    line=lineno,
                    message="Local `axiom` declaration found in Lean source.",
                )
            )
        if _PRINT_AXIOMS_RE.match(line):
            findings.append(
                Finding(
                    check="lean_static",
                    severity="error",
                    path=rel_path,
                    line=lineno,
                    message=(
                        "Diagnostic `#print axioms` command found in Lean source. "
                        "Remove `#print axioms` before committing."
                    ),
                )
            )
    return findings


def _is_non_doc_ipv4(ip_text: str) -> bool:
    try:
        addr = ipaddress.IPv4Address(ip_text)
    except ValueError:
        return False
    return not any(addr in network for network in _DOC_IPV4_NETWORKS)


def compile_deny_lines(lines: Sequence[str], *, source_label: str) -> tuple[re.Pattern[str], ...]:
    """Compile non-empty, non-comment regex lines into patterns."""
    compiled: list[re.Pattern[str]] = []
    for lineno, raw in enumerate(lines, start=1):
        stripped = raw.strip()
        if not stripped or stripped.startswith("#"):
            continue
        try:
            compiled.append(re.compile(stripped))
        except re.error as exc:
            raise ValueError(f"Invalid deny regex in {source_label} line {lineno}: {exc}") from exc
    return tuple(compiled)


def load_extra_deny_patterns(
    deny_files: Sequence[Path] = (),
    *,
    env_value: str | None = None,
) -> tuple[re.Pattern[str], ...]:
    """Load operator-local regex deny rules from files and environment."""
    patterns: list[re.Pattern[str]] = []
    for deny_file in deny_files:
        if not deny_file.is_file():
            raise ValueError(f"Extra deny file does not exist: {deny_file}")
        lines = deny_file.read_text(encoding="utf-8").splitlines()
        patterns.extend(compile_deny_lines(lines, source_label=str(deny_file)))

    raw_env = os.environ.get(DENY_PATTERNS_ENV) if env_value is None else env_value
    if raw_env:
        patterns.extend(compile_deny_lines(raw_env.splitlines(), source_label=DENY_PATTERNS_ENV))
    return tuple(patterns)


def _should_scan_privacy_rule(
    rule_name: str,
    window: str,
    *,
    has_slash: bool,
    has_users: bool,
    has_underscore: bool,
    folded_cache: list[str | None],
) -> bool:
    """Sound literal prefilter for built-in privacy rules to skip impossible regex scans."""
    if rule_name == "unix_home_path":
        return has_slash and ("/home/" in window or (has_users and "/Users/" in window))
    if rule_name == "windows_home_path":
        return has_users and ":" in window
    if rule_name == "private_key_header":
        return "PRIVATE KEY-----" in window
    if rule_name == "github_token":
        return has_underscore and ("gh" in window or "github_pat_" in window)
    if rule_name == "api_secret_sk":
        return "sk-" in window
    if rule_name == "google_api_key":
        return "AIza" in window
    if rule_name == "aws_access_key":
        return "AKIA" in window
    if rule_name == "inline_credential":
        if not ((":" in window or "=" in window) and ('"' in window or "'" in window)):
            return False
        folded = folded_cache[0]
        if folded is None:
            # Every inline_credential keyword contains one of these 'i'-free stems,
            # avoiding Unicode casefold mismatches on dotless/dotted 'i' in re.IGNORECASE.
            folded = window.lower() if window.isascii() else window.casefold()
            folded_cache[0] = folded
        return any(stem in folded for stem in _INLINE_CREDENTIAL_STEMS)
    return True


def _iter_window_matches(
    pattern: re.Pattern[str],
    window: str,
    *,
    base_line: int,
    has_prefix: bool,
    is_eof: bool,
    guard: int = _PRIVACY_BOUNDARY_GUARD_CHARS,
) -> Iterator[tuple[re.Match[str], int]]:
    min_start = guard if has_prefix else 0
    max_end = len(window) if is_eof else len(window) - guard
    lineno = base_line
    last_pos = 0
    for match in pattern.finditer(window):
        start, end = match.span()
        if start < min_start or end > max_end:
            continue
        lineno += window.count("\n", last_pos, start)
        last_pos = start
        yield match, lineno


def _scan_privacy_window(
    window: str,
    *,
    rel_posix: str,
    base_line: int,
    has_prefix: bool,
    is_eof: bool,
    extra_patterns: Sequence[re.Pattern[str]],
    seen_rules: dict[str, set[int]],
    ipv4_lines: set[tuple[int, str]],
    seen_extra: dict[int, set[int]],
    file_findings: list[Finding],
) -> None:
    has_slash = "/" in window
    has_users = "Users" in window
    has_underscore = "_" in window
    folded_cache: list[str | None] = [None]

    for rule_name, pattern, message in _PRIVACY_RULES:
        if not _should_scan_privacy_rule(
            rule_name,
            window,
            has_slash=has_slash,
            has_users=has_users,
            has_underscore=has_underscore,
            folded_cache=folded_cache,
        ):
            continue
        seen_lines = seen_rules[rule_name]
        for _, lineno in _iter_window_matches(
            pattern, window, base_line=base_line, has_prefix=has_prefix, is_eof=is_eof
        ):
            if lineno in seen_lines:
                continue
            seen_lines.add(lineno)
            file_findings.append(
                Finding(
                    check="privacy",
                    severity="error",
                    path=rel_posix,
                    line=lineno,
                    message=f"[{rule_name}] {message}",
                )
            )

    ipv4_patterns: list[re.Pattern[str]] = []
    if has_slash and "://" in window:
        ipv4_patterns.append(_URL_IPV4_RE)
    if "@" in window:
        ipv4_patterns.append(_SSH_USER_IPV4_RE)
    if "ssh" in window or "scp" in window or "sftp" in window or "rsync" in window:
        ipv4_patterns.append(_SSH_CMD_IPV4_RE)

    for ip_pattern in ipv4_patterns:
        for match, lineno in _iter_window_matches(
            ip_pattern, window, base_line=base_line, has_prefix=has_prefix, is_eof=is_eof
        ):
            ip_text = match.group(1)
            if not _is_non_doc_ipv4(ip_text):
                continue
            key = (lineno, ip_text)
            if key in ipv4_lines:
                continue
            ipv4_lines.add(key)
            file_findings.append(
                Finding(
                    check="privacy",
                    severity="error",
                    path=rel_posix,
                    line=lineno,
                    message=(
                        "[raw_ipv4] Non-documentation IPv4 address in SSH or URL context. "
                        "Use a hostname or RFC 5737 documentation address."
                    ),
                )
            )

    for idx, extra_pattern in enumerate(extra_patterns, start=1):
        seen_idx = seen_extra[idx]
        for _, lineno in _iter_window_matches(
            extra_pattern, window, base_line=base_line, has_prefix=has_prefix, is_eof=is_eof
        ):
            if lineno in seen_idx:
                continue
            seen_idx.add(lineno)
            file_findings.append(
                Finding(
                    check="privacy",
                    severity="error",
                    path=rel_posix,
                    line=lineno,
                    message=(
                        f"[extra_deny_{idx}] Matched operator deny pattern. "
                        "Remove private or environment-specific text."
                    ),
                )
            )


def check_privacy(
    root: Path,
    files: Sequence[Path],
    *,
    extra_patterns: Sequence[re.Pattern[str]] = (),
) -> list[Finding]:
    """Scan UTF-8 text files of any size for personal paths, credentials, raw non-doc IPs, and extra deny rules."""
    findings: list[Finding] = []
    for path in files:
        if path.suffix.lower() not in PRIVACY_SCAN_SUFFIXES or not path.is_file():
            continue

        rel_posix = _rel_posix(root, path)
        file_findings: list[Finding] = []
        seen_rules: dict[str, set[int]] = {rule_name: set() for rule_name, _, _ in _PRIVACY_RULES}
        ipv4_lines: set[tuple[int, str]] = set()
        seen_extra: dict[int, set[int]] = {idx: set() for idx in range(1, len(extra_patterns) + 1)}

        try:
            with path.open("r", encoding="utf-8") as fh:
                chunk = fh.read(_PRIVACY_CHUNK_CHARS)
                prev_tail = ""
                base_line = 1
                has_prefix = False
                while chunk:
                    next_chunk = fh.read(_PRIVACY_CHUNK_CHARS)
                    is_eof = not next_chunk
                    window = prev_tail + chunk if prev_tail else chunk
                    _scan_privacy_window(
                        window,
                        rel_posix=rel_posix,
                        base_line=base_line,
                        has_prefix=has_prefix,
                        is_eof=is_eof,
                        extra_patterns=extra_patterns,
                        seen_rules=seen_rules,
                        ipv4_lines=ipv4_lines,
                        seen_extra=seen_extra,
                        file_findings=file_findings,
                    )
                    if is_eof:
                        break
                    keep = min(len(window), _PRIVACY_OVERLAP_CHARS)
                    drop = len(window) - keep
                    if drop > 0:
                        base_line += window.count("\n", 0, drop)
                        has_prefix = True
                    prev_tail = window[drop:]
                    chunk = next_chunk
        except (OSError, UnicodeDecodeError):
            continue

        file_findings.sort(key=lambda f: (f.line or 0, f.message))
        findings.extend(file_findings)
    return findings


def check_verifier_asserts(root: Path, files: Sequence[Path]) -> list[Finding]:
    """Reject bare `assert` statements in non-test Python scripts under `certificates/`."""
    findings: list[Finding] = []
    for path in files:
        if path.suffix != ".py" or is_python_test_file(path):
            continue
        if not _is_under_dir(root, path, "certificates"):
            continue
        rel_posix = _rel_posix(root, path)
        try:
            assert_lines = find_verifier_asserts(path)
        except SyntaxError as exc:
            findings.append(
                Finding(
                    check="verifier_asserts",
                    severity="error",
                    path=rel_posix,
                    line=exc.lineno,
                    message=f"Could not parse Python file: {exc.msg}",
                )
            )
            continue
        except (OSError, UnicodeDecodeError) as exc:
            findings.append(
                Finding(
                    check="verifier_asserts",
                    severity="error",
                    path=rel_posix,
                    message=f"Could not read Python file: {exc}",
                )
            )
            continue

        for lineno in assert_lines:
            findings.append(
                Finding(
                    check="verifier_asserts",
                    severity="error",
                    path=rel_posix,
                    line=lineno,
                    message=(
                        "Bare `assert` in certificate verifier. Replace bare `assert` with an "
                        "explicit check raising `RuntimeError` so `python3 -E -B -O` cannot skip verification."
                    ),
                )
            )
    return findings


def _strip_shell_comment(line: str) -> str:
    """Return shell code portion before an unquoted `#` comment."""
    in_single = False
    in_double = False
    escaped = False
    for idx, ch in enumerate(line):
        if escaped:
            escaped = False
            continue
        if ch == "\\" and not in_single:
            escaped = True
            continue
        if ch == "'" and not in_double:
            in_single = not in_single
            continue
        if ch == '"' and not in_single:
            in_double = not in_double
            continue
        if ch == "#" and not in_single and not in_double:
            if idx == 0 or line[idx - 1].isspace() or line[idx - 1] in ";|&(":
                return line[:idx]
    return line


def _python_docstring_positions(source: str, path: Path) -> set[tuple[int, int]]:
    """Return `(lineno, col_offset)` starts of module/class/function docstrings."""
    try:
        tree = ast.parse(source, filename=str(path))
    except SyntaxError:
        return set()
    positions: set[tuple[int, int]] = set()
    for node in ast.walk(tree):
        if isinstance(node, (ast.Module, ast.ClassDef, ast.FunctionDef, ast.AsyncFunctionDef)):
            if not node.body:
                continue
            first = node.body[0]
            if (
                isinstance(first, ast.Expr)
                and isinstance(first.value, ast.Constant)
                and isinstance(first.value.value, str)
            ):
                positions.add((first.value.lineno, first.value.col_offset))
    return positions


def _find_unsound_lrat_lines(path: Path) -> list[int]:
    """Return sorted 1-based line numbers referencing unsound `drat-trim` `lrat-check` in code."""
    text = path.read_text(encoding="utf-8")
    hit_lines: set[int] = set()
    if path.suffix == ".sh":
        for lineno, raw_line in enumerate(text.splitlines(), start=1):
            code = _strip_shell_comment(raw_line)
            if _UNSOUND_LRAT_CHECK_RE.search(code):
                hit_lines.add(lineno)
        return sorted(hit_lines)

    if path.suffix == ".py":
        doc_positions = _python_docstring_positions(text, path)
        try:
            tokens = list(tokenize.generate_tokens(io.StringIO(text).readline))
        except tokenize.TokenError:
            return []
        for tok in tokens:
            if tok.type not in (tokenize.NAME, tokenize.STRING):
                continue
            if tok.type == tokenize.STRING and tok.start in doc_positions:
                continue
            if _UNSOUND_LRAT_CHECK_RE.search(tok.string):
                hit_lines.add(tok.start[0])
        return sorted(hit_lines)

    return []


def check_lrat_checker(root: Path, files: Sequence[Path]) -> list[Finding]:
    """Reject unsound `drat-trim` `lrat-check` usage in certificate or paper scripts."""
    findings: list[Finding] = []
    for path in files:
        if path.suffix not in {".py", ".sh"} or is_python_test_file(path) or not path.is_file():
            continue
        if not (_is_under_dir(root, path, "certificates") or _is_under_dir(root, path, "papers")):
            continue
        rel_posix = _rel_posix(root, path)
        try:
            hit_lines = _find_unsound_lrat_lines(path)
        except (OSError, UnicodeDecodeError):
            continue
        for lineno in hit_lines:
            findings.append(
                Finding(
                    check="lrat_checker",
                    severity="error",
                    path=rel_posix,
                    line=lineno,
                    message=(
                        "Unsound `drat-trim` `lrat-check` or `c VERIFIED` usage detected "
                        "(marijnheule/drat-trim#42: `lrat-check` can accept an unverified empty clause). "
                        "Use formally verified `cake_lpr` (or an independent sound LRAT checker) and "
                        "verify the exact `s VERIFIED UNSAT` stdout line rather than exit status alone."
                    ),
                )
            )
    return findings


def check_lean_static(
    root: Path,
    lean_files: Sequence[Path],
    *,
    added_lean_files: frozenset[Path] = frozenset(),
    diff_base: str | None = None,
    deleted_lean_paths: frozenset[str] = frozenset(),
) -> list[Finding]:
    """Run static Lean hygiene checks, transitive local import validation, and Results/ layout checks outside `tools/`."""
    findings: list[Finding] = []
    resolved_added = {p.resolve() for p in added_lean_files}
    import_queue: deque[tuple[Path, str | None]] = deque()
    file_text_cache: dict[Path, str] = {}
    file_stripped_cache: dict[Path, str] = {}
    file_imports_cache: dict[Path, list[tuple[int, str]]] = {}
    file_has_module_cache: dict[Path, bool] = {}

    def _get_file_text(path: Path) -> str | None:
        rp = path.resolve()
        if rp not in file_text_cache:
            try:
                file_text_cache[rp] = path.read_text(encoding="utf-8")
            except (OSError, UnicodeDecodeError):
                return None
        return file_text_cache[rp]

    def _get_file_stripped(path: Path) -> str | None:
        rp = path.resolve()
        if rp not in file_stripped_cache:
            txt = _get_file_text(path)
            if txt is None:
                return None
            file_stripped_cache[rp] = strip_lean_comments_and_strings(txt)
        return file_stripped_cache[rp]

    def _get_file_imports(path: Path) -> list[tuple[int, str]] | None:
        rp = path.resolve()
        if rp not in file_imports_cache:
            if rp in file_text_cache:
                file_imports_cache[rp] = extract_lean_header_imports(file_text_cache[rp])
            else:
                try:
                    file_imports_cache[rp] = _extract_lean_header_imports_file(path)
                except (OSError, UnicodeDecodeError):
                    return None
        return file_imports_cache[rp]

    def _get_file_has_module(path: Path) -> bool | None:
        rp = path.resolve()
        if rp not in file_has_module_cache:
            stripped = _get_file_stripped(path)
            if stripped is None:
                return None
            file_has_module_cache[rp] = _has_lean_module_header(stripped)
        return file_has_module_cache[rp]

    top_pkg_existed_cache: dict[str, bool] = {}
    touched_result_pkgs: set[str] = set()
    removed_module_files: set[Path] = set()
    checked_in_loop: set[Path] = set()

    for del_rel in sorted(deleted_lean_paths):
        parsed_del = _parse_results_lean_path(del_rel)
        if parsed_del is not None:
            touched_result_pkgs.add(parsed_del[0])

    for lean_file in lean_files:
        if _is_under_dir(root, lean_file, "tools") or not lean_file.is_file():
            continue
        rel_posix = _rel_posix(root, lean_file)
        resolved_file = lean_file.resolve()
        try:
            text = lean_file.read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError) as exc:
            findings.append(
                Finding(
                    check="lean_static",
                    severity="error",
                    path=rel_posix,
                    message=f"Could not read Lean file: {exc}",
                )
            )
            continue
        file_text_cache[resolved_file] = text
        stripped = strip_lean_comments_and_strings(text)
        file_stripped_cache[resolved_file] = stripped
        has_module = _has_lean_module_header(stripped)
        file_has_module_cache[resolved_file] = has_module
        checked_in_loop.add(resolved_file)

        findings.extend(
            check_lean_static_text(
                text,
                rel_posix,
                stripped_text=stripped,
                require_subject_namespace=resolved_file in resolved_added,
            )
        )
        import_queue.append((lean_file, text))

        parsed_res = _parse_results_lean_path(rel_posix)
        if parsed_res is not None:
            touched_result_pkgs.add(parsed_res[0])

        # Block brand-new top-level packages outside `TruthMines/Core/` and `TruthMines/Results/`.
        if diff_base is not None and rel_posix.startswith("TruthMines/") and rel_posix.endswith(".lean"):
            parts = rel_posix.split("/")
            top_pkg: str | None = None
            if len(parts) == 2:
                top_pkg = parts[1][: -len(".lean")]
            elif len(parts) >= 3 and parts[1] not in {"Core", "Results"}:
                top_pkg = parts[1]
            if top_pkg is not None:
                if top_pkg not in top_pkg_existed_cache:
                    top_pkg_existed_cache[top_pkg] = _git_base_has_lean_files(
                        root,
                        diff_base,
                        f"TruthMines/{top_pkg}",
                        f"TruthMines/{top_pkg}.lean",
                    )
                if not top_pkg_existed_cache[top_pkg]:
                    findings.append(
                        Finding(
                            check="lean_static",
                            severity="error",
                            path=rel_posix,
                            line=1,
                            message=(
                                f"New top-level package `TruthMines/{top_pkg}` is disallowed. "
                                "Place new result packages under `TruthMines/Results/<Pkg>/` "
                                "(with `Statement.lean` and `Solution.lean`) or shared foundations under "
                                "`TruthMines/Core/<Subject>/`."
                            ),
                        )
                    )

        # Global anti-regression: never allow removing `module` from an existing file once adopted.
        if (
            diff_base is not None
            and not _is_core_lean_path(rel_posix)
            and resolved_file not in resolved_added
            and not has_module
        ):
            base_text = _git_base_file_text(root, diff_base, rel_posix)
            if base_text is not None and _has_lean_module_header(strip_lean_comments_and_strings(base_text)):
                removed_module_files.add(resolved_file)
                findings.append(
                    Finding(
                        check="lean_static",
                        severity="error",
                        path=rel_posix,
                        line=1,
                        message=f"Cannot remove `module` header from `{rel_posix}` once adopted.",
                    )
                )

    visited: set[Path] = set()
    seen_missing: set[tuple[str, int | None, str]] = set()
    while import_queue:
        cur, preloaded_text = import_queue.popleft()
        resolved = cur.resolve()
        if resolved in visited:
            continue
        visited.add(resolved)
        cur_rel = _rel_posix(root, cur)
        if preloaded_text is not None:
            header_imports = extract_lean_header_imports(preloaded_text)
            file_imports_cache[resolved] = header_imports
        else:
            header_imports = _get_file_imports(cur)
            if header_imports is None:
                findings.append(
                    Finding(
                        check="lean_static",
                        severity="error",
                        path=cur_rel,
                        message="Could not read transitive Lean import file.",
                    )
                )
                continue

        local_findings, existing_deps = _check_local_truthmines_imports_in_header(
            root, cur_rel, header_imports
        )
        for finding in local_findings:
            key = (finding.path, finding.line, finding.message)
            if key not in seen_missing:
                seen_missing.add(key)
                findings.append(finding)
        for dep in existing_deps:
            if dep.resolve() not in visited:
                import_queue.append((dep, None))

    # Package-level checks for every touched `TruthMines/Results/<Pkg>/`.
    for pkg in sorted(touched_result_pkgs):
        pkg_dir = root / "TruthMines" / "Results" / pkg
        pkg_lean_files = sorted(pkg_dir.rglob("*.lean")) if pkg_dir.is_dir() else []
        if not pkg_lean_files:
            continue

        stmt_path = pkg_dir / "Statement.lean"
        sol_path = pkg_dir / "Solution.lean"
        stmt_rel = f"TruthMines/Results/{pkg}/Statement.lean"
        sol_rel = f"TruthMines/Results/{pkg}/Solution.lean"

        if not stmt_path.is_file():
            findings.append(
                Finding(
                    check="lean_static",
                    severity="error",
                    path=stmt_rel,
                    line=1,
                    message=f"Result package `TruthMines/Results/{pkg}/` must define `Statement.lean`.",
                )
            )
        if not sol_path.is_file():
            findings.append(
                Finding(
                    check="lean_static",
                    severity="error",
                    path=sol_rel,
                    line=1,
                    message=f"Result package `TruthMines/Results/{pkg}/` must define `Solution.lean`.",
                )
            )

        stmt_files_to_audit: list[Path] = []
        stmt_sub_files: list[Path] = []
        if stmt_path.is_file():
            stmt_files_to_audit.append(stmt_path)
        for p in pkg_lean_files:
            rel_parts = p.relative_to(pkg_dir).parts
            if len(rel_parts) >= 2 and rel_parts[0] == "Statement":
                if len(rel_parts) == 2:
                    stmt_sub_files.append(p)
                    stmt_files_to_audit.append(p)
                elif p.resolve() not in checked_in_loop:
                    findings.append(
                        Finding(
                            check="lean_static",
                            severity="error",
                            path=_rel_posix(root, p),
                            line=1,
                            message=(
                                f"Statement submodules under `TruthMines/Results/{pkg}/Statement/` must be at most "
                                "one level deep (`Statement/<Name>.lean`)."
                            ),
                        )
                    )

        # Ensure Statement/<Name>.lean submodules are transitively imported by Statement.lean.
        if stmt_path.is_file() and stmt_sub_files:
            reachable: set[Path] = set()
            rqueue: deque[Path] = deque([stmt_path])
            while rqueue:
                cur_p = rqueue.popleft()
                rp = cur_p.resolve()
                if rp in reachable:
                    continue
                reachable.add(rp)
                cur_imps = _get_file_imports(cur_p) or []
                for _, mod in cur_imps:
                    if mod == "TruthMines" or mod.startswith("TruthMines."):
                        dep = _resolve_local_truthmines_import(root, mod)
                        if dep is not None and dep.is_file() and dep.resolve() not in reachable:
                            rqueue.append(dep)
            for sub in stmt_sub_files:
                if sub.resolve() not in reachable:
                    sub_rel = _rel_posix(root, sub)
                    findings.append(
                        Finding(
                            check="lean_static",
                            severity="error",
                            path=sub_rel,
                            line=1,
                            message=(
                                f"Orphan statement submodule `{sub_rel}` is not transitively imported by `{stmt_rel}`."
                            ),
                        )
                    )

        # Ensure Statement.lean and Statement/<Name>.lean pass static checks and transitive import allowlist.
        for sfile in stmt_files_to_audit:
            sfile_resolved = sfile.resolve()
            srel = _rel_posix(root, sfile)
            parsed_s = _parse_results_lean_path(srel)
            if parsed_s is None:
                continue
            _, s_subparts = parsed_s
            is_stmt_sub = s_subparts != ("Statement.lean",)
            if sfile_resolved not in checked_in_loop:
                stxt = _get_file_text(sfile)
                if stxt is not None:
                    findings.extend(
                        check_lean_static_text(
                            stxt,
                            srel,
                            stripped_text=_get_file_stripped(sfile),
                        )
                    )
            direct_imps = _get_file_imports(sfile) or []
            tqueue: deque[Path] = deque()
            tvisited: set[Path] = {sfile_resolved}
            for _, mod in direct_imps:
                if (mod == "TruthMines" or mod.startswith("TruthMines.")) and _is_allowed_statement_local_import(
                    pkg, s_subparts, mod
                ):
                    dep = _resolve_local_truthmines_import(root, mod)
                    if dep is not None and dep.is_file() and dep.resolve() not in tvisited:
                        tvisited.add(dep.resolve())
                        tqueue.append(dep)
            seen_trans_bad: set[tuple[str, str]] = set()
            while tqueue:
                dep = tqueue.popleft()
                dep_rel = _rel_posix(root, dep)
                dep_imps = _get_file_imports(dep) or []
                for _, dmod in dep_imps:
                    if not (dmod == "TruthMines" or dmod.startswith("TruthMines.")):
                        continue
                    if not _is_allowed_transitive_statement_import(pkg, is_stmt_sub, dmod):
                        bkey = (dep_rel, dmod)
                        if bkey not in seen_trans_bad:
                            seen_trans_bad.add(bkey)
                            findings.append(
                                Finding(
                                    check="lean_static",
                                    severity="error",
                                    path=srel,
                                    line=1,
                                    message=(
                                        f"Disallowed transitive local import `{dmod}` (via `{dep_rel}`) "
                                        f"reachable from statement file `{srel}`."
                                    ),
                                )
                            )
                        continue
                    nxt = _resolve_local_truthmines_import(root, dmod)
                    if nxt is not None and nxt.is_file() and nxt.resolve() not in tvisited:
                        tvisited.add(nxt.resolve())
                        tqueue.append(nxt)

        # Require Solution.lean to directly import TruthMines.Results.<Pkg>.Statement.
        if sol_path.is_file():
            sol_imps = _get_file_imports(sol_path) or []
            expected_stmt_mod = f"TruthMines.Results.{pkg}.Statement"
            if expected_stmt_mod not in {mod for _, mod in sol_imps}:
                findings.append(
                    Finding(
                        check="lean_static",
                        severity="error",
                        path=sol_rel,
                        line=1,
                        message=f"`{sol_rel}` must directly import `{expected_stmt_mod}`.",
                    )
                )

    # Proof-side `module` compatibility ratchet for touched files under `TruthMines/Results/<Pkg>/`.
    for lean_file in lean_files:
        if _is_under_dir(root, lean_file, "tools") or not lean_file.is_file():
            continue
        rel_posix = _rel_posix(root, lean_file)
        parsed = _parse_results_lean_path(rel_posix)
        if parsed is None:
            continue
        _, subparts = parsed
        if subparts == ("Statement.lean",) or (len(subparts) >= 2 and subparts[0] == "Statement"):
            continue
        resolved_file = lean_file.resolve()
        if resolved_file in removed_module_files:
            continue
        if _get_file_has_module(lean_file):
            continue

        # Walk transitive local imports looking for pre-existing legacy non-module blockers outside Core/ and Results/.
        blocking_legacy: set[str] = set()
        mqueue: deque[Path] = deque([lean_file])
        mvisited: set[Path] = {resolved_file}
        while mqueue:
            cur_p = mqueue.popleft()
            cur_imps = _get_file_imports(cur_p) or []
            for _, mod in cur_imps:
                if not (mod == "TruthMines" or mod.startswith("TruthMines.")):
                    continue
                dep = _resolve_local_truthmines_import(root, mod)
                if dep is None or not dep.is_file():
                    continue
                dep_res = dep.resolve()
                if dep_res in mvisited:
                    continue
                mvisited.add(dep_res)
                dep_rel = _rel_posix(root, dep)
                if (
                    dep_rel.startswith("TruthMines/")
                    and not dep_rel.startswith("TruthMines/Core/")
                    and not dep_rel.startswith("TruthMines/Results/")
                    and _get_file_has_module(dep) is False
                ):
                    blocking_legacy.add(dep_rel)
                mqueue.append(dep)

        if blocking_legacy:
            blockers = ", ".join(f"`{p}`" for p in sorted(blocking_legacy))
            findings.append(
                Finding(
                    check="lean_static",
                    severity="warning",
                    path=rel_posix,
                    line=1,
                    message=(
                        f"`{rel_posix}` omits a `module` header; temporarily permitted because its "
                        f"transitive local imports include legacy non-`module` file(s): {blockers}."
                    ),
                )
            )
        else:
            findings.append(
                Finding(
                    check="lean_static",
                    severity="error",
                    path=rel_posix,
                    line=1,
                    message=(
                        f"`{rel_posix}` under `TruthMines/Results/` must start with a `module` header "
                        "(no legacy non-`module` `TruthMines.*` dependency blocks it)."
                    ),
                )
            )

    return findings


def _summarize_output(stdout: str, stderr: str, *, max_chars: int = 400) -> str:
    combined = "\n".join(part.strip() for part in (stderr, stdout) if part.strip()).strip()
    if not combined:
        return "no output"
    lines = combined.splitlines()
    tail = " | ".join(lines[-4:])
    if len(tail) > max_chars:
        return tail[-max_chars:]
    return tail


def _walk_directory_files(directory: Path) -> list[Path]:
    collected: list[Path] = []
    for dirpath, dirnames, filenames in os.walk(directory):
        dirnames[:] = sorted(
            d for d in dirnames if not d.startswith(".") and d not in SKIPPED_DIR_NAMES
        )
        base = Path(dirpath)
        for filename in sorted(filenames):
            if filename.startswith("."):
                continue
            path = base / filename
            if path.is_file():
                collected.append(path.resolve())
    return collected


def _git_changed_files(root: Path, diff_base: str) -> list[Path]:
    diff_proc = subprocess.run(
        ["git", "-C", str(root), "diff", "--name-only", "--diff-filter=ACMR", diff_base],
        capture_output=True,
        text=True,
        check=False,
    )
    if diff_proc.returncode != 0:
        detail = _summarize_output(diff_proc.stdout, diff_proc.stderr)
        raise ValueError(f"git diff against `{diff_base}` failed: {detail}")

    untracked_proc = subprocess.run(
        ["git", "-C", str(root), "ls-files", "--others", "--exclude-standard"],
        capture_output=True,
        text=True,
        check=False,
    )
    if untracked_proc.returncode != 0:
        detail = _summarize_output(untracked_proc.stdout, untracked_proc.stderr)
        raise ValueError(f"git ls-files failed: {detail}")

    paths: list[Path] = []
    seen: set[Path] = set()
    for line in (*diff_proc.stdout.splitlines(), *untracked_proc.stdout.splitlines()):
        rel = line.strip()
        if not rel:
            continue
        candidate = (root / rel).resolve()
        if candidate.is_file() and candidate not in seen:
            seen.add(candidate)
            paths.append(candidate)
    return paths


def _git_added_files(root: Path, diff_base: str) -> set[Path]:
    diff_proc = subprocess.run(
        ["git", "-C", str(root), "diff", "--name-only", "--diff-filter=A", diff_base],
        capture_output=True,
        text=True,
        check=False,
    )
    if diff_proc.returncode != 0:
        detail = _summarize_output(diff_proc.stdout, diff_proc.stderr)
        raise ValueError(f"git diff against `{diff_base}` failed: {detail}")

    untracked_proc = subprocess.run(
        ["git", "-C", str(root), "ls-files", "--others", "--exclude-standard"],
        capture_output=True,
        text=True,
        check=False,
    )
    if untracked_proc.returncode != 0:
        detail = _summarize_output(untracked_proc.stdout, untracked_proc.stderr)
        raise ValueError(f"git ls-files failed: {detail}")

    paths: set[Path] = set()
    for line in (*diff_proc.stdout.splitlines(), *untracked_proc.stdout.splitlines()):
        rel = line.strip()
        if not rel:
            continue
        candidate = (root / rel).resolve()
        if candidate.is_file():
            paths.add(candidate)
    return paths


def _git_deleted_paths(root: Path, diff_base: str) -> frozenset[str]:
    diff_proc = subprocess.run(
        ["git", "-C", str(root), "diff", "--no-renames", "--name-only", "--diff-filter=D", diff_base],
        capture_output=True,
        text=True,
        check=False,
    )
    if diff_proc.returncode != 0:
        detail = _summarize_output(diff_proc.stdout, diff_proc.stderr)
        raise ValueError(f"git diff against `{diff_base}` failed: {detail}")
    return frozenset(
        line.strip()
        for line in diff_proc.stdout.splitlines()
        if line.strip()
    )


def _git_base_has_lean_files(root: Path, diff_base: str, *rel_paths: str) -> bool:
    if not rel_paths:
        return False
    proc = subprocess.run(
        ["git", "-C", str(root), "ls-tree", "-r", "--name-only", diff_base, "--", *rel_paths],
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        return False
    return any(line.strip().endswith(".lean") for line in proc.stdout.splitlines())


def _git_base_file_text(root: Path, diff_base: str, rel_posix: str) -> str | None:
    proc = subprocess.run(
        ["git", "-C", str(root), "show", f"{diff_base}:{rel_posix}"],
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        return None
    return proc.stdout


def resolve_targets(
    root: Path,
    targets: Sequence[str],
    *,
    diff_base: str | None = None,
) -> ResolvedTargets:
    """Resolve explicit paths and/or a git diff into concrete files and scopes."""
    resolved_root = root.resolve()
    files: set[Path] = set()
    added_files: set[Path] = set()
    deleted_paths: frozenset[str] = frozenset()
    deleted_lean_paths: frozenset[str] = frozenset()
    labels: list[str] = []

    if diff_base is not None:
        labels.append(f"diff:{diff_base}")
        for changed in _git_changed_files(resolved_root, diff_base):
            files.add(changed)
        added_files.update(_git_added_files(resolved_root, diff_base))
        deleted_paths = _git_deleted_paths(resolved_root, diff_base)
        deleted_lean_paths = frozenset(p for p in deleted_paths if p.endswith(".lean"))

    for raw_target in targets:
        raw_path = Path(raw_target)
        candidate = raw_path.resolve() if raw_path.is_absolute() else (resolved_root / raw_path).resolve()
        if not candidate.exists():
            raise FileNotFoundError(f"Target does not exist: {raw_target}")
        labels.append(_rel_posix(resolved_root, candidate))
        if candidate.is_file():
            files.add(candidate)
        elif candidate.is_dir():
            for child_file in _walk_directory_files(candidate):
                files.add(child_file)

    sorted_files = tuple(sorted(files))
    lean_files = tuple(p for p in sorted_files if p.suffix == ".lean")
    added_lean_files = frozenset(p for p in added_files if p.suffix == ".lean")
    return ResolvedTargets(
        files=sorted_files,
        lean_files=lean_files,
        target_labels=tuple(dict.fromkeys(labels)),
        added_lean_files=added_lean_files,
        diff_base=diff_base,
        deleted_paths=deleted_paths,
        deleted_lean_paths=deleted_lean_paths,
    )


def run_submission_checks(
    root: Path,
    resolved: ResolvedTargets,
    *,
    extra_deny_patterns: Sequence[re.Pattern[str]] = (),
) -> SubmissionReport:
    """Run all applicable submission gate checks and return a structured report."""
    resolved_root = root.resolve()

    checks_run: list[str] = []
    findings: list[Finding] = []

    check_plan = [
        (
            "privacy",
            lambda: check_privacy(resolved_root, resolved.files, extra_patterns=extra_deny_patterns),
        ),
        (
            "verifier_asserts",
            lambda: check_verifier_asserts(resolved_root, resolved.files),
        ),
        (
            "lrat_checker",
            lambda: check_lrat_checker(resolved_root, resolved.files),
        ),
        (
            "lean_static",
            lambda: check_lean_static(
                resolved_root,
                resolved.lean_files,
                added_lean_files=resolved.added_lean_files,
                diff_base=resolved.diff_base,
                deleted_lean_paths=resolved.deleted_lean_paths,
            ),
        ),
    ]

    for check_name, runner in check_plan:
        checks_run.append(check_name)
        findings.extend(runner())

    return SubmissionReport(
        root=str(resolved_root),
        targets=resolved.target_labels,
        checks_run=tuple(checks_run),
        findings=tuple(findings),
    )


def report_to_dict(report: SubmissionReport) -> dict[str, object]:
    return {
        "root": report.root,
        "targets": list(report.targets),
        "checks_run": list(report.checks_run),
        "passed": report.passed,
        "error_count": len(report.errors),
        "warning_count": len(report.warnings),
        "findings": [dataclasses.asdict(f) for f in report.findings],
    }


def format_report_text(report: SubmissionReport) -> str:
    lines = [
        f"Submission gate: {'PASS' if report.passed else 'FAIL'}",
        f"Targets: {', '.join(report.targets) if report.targets else '(none)'}",
        f"Checks: {', '.join(report.checks_run)}",
        f"Summary: {len(report.errors)} error(s), {len(report.warnings)} warning(s)",
    ]
    for finding in report.findings:
        loc = f"{finding.path}:{finding.line}" if finding.line is not None else finding.path
        lines.append(f"[{finding.severity.upper()}] ({finding.check}) {loc}: {finding.message}")
    return "\n".join(lines)


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Run pre-merge submission gate checks on Truth Mines targets or git diffs."
    )
    parser.add_argument(
        "targets",
        nargs="*",
        help="Files or directories to check (relative to --root unless absolute).",
    )
    parser.add_argument(
        "--diff",
        dest="diff_base",
        metavar="BASE",
        help="Include files added, copied, modified, or renamed against BASE plus untracked files.",
    )
    parser.add_argument(
        "--root",
        type=Path,
        default=Path("."),
        help="Repository root directory (default: current working directory).",
    )
    parser.add_argument(
        "--extra-deny-file",
        dest="extra_deny_files",
        action="append",
        type=Path,
        default=[],
        metavar="PATH",
        help="File with operator-local deny regexes (one per non-empty, non-# line).",
    )
    parser.add_argument(
        "--json",
        dest="as_json",
        action="store_true",
        help="Emit the report as JSON.",
    )
    return parser


def main(argv: Sequence[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)

    if not args.targets and args.diff_base is None:
        print(
            "Error: specify at least one target path or --diff BASE.",
            file=sys.stderr,
        )
        return 2

    root = args.root.resolve()
    if not root.is_dir():
        print(f"Error: repository root does not exist: {root}", file=sys.stderr)
        return 2

    try:
        extra_deny = load_extra_deny_patterns(args.extra_deny_files)
        resolved = resolve_targets(root, args.targets, diff_base=args.diff_base)
    except (FileNotFoundError, ValueError) as exc:
        print(f"Error: {exc}", file=sys.stderr)
        return 2

    if (
        not resolved.files
        and not resolved.lean_files
        and not resolved.deleted_paths
        and not resolved.deleted_lean_paths
    ):
        print("Error: no targets resolved to check.", file=sys.stderr)
        return 2

    report = run_submission_checks(
        root,
        resolved,
        extra_deny_patterns=extra_deny,
    )

    if args.as_json:
        print(json.dumps(report_to_dict(report), indent=2))
    else:
        print(format_report_text(report))

    return 0 if report.passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
