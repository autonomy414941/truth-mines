#!/usr/bin/env python3
"""Unified pre-merge submission gate for Truth Mines.

Runs deterministic local checks over explicit targets or a git diff:
- Privacy and public-repository leak scan (generic rules plus optional operator deny rules)
- Experiment Python verifier AST check (blocks bare `assert` that `-O` would strip)
- Unsound LRAT checker scan (blocks `drat-trim` `lrat-check` / `c VERIFIED` in experiment scripts)
- Prior-work record completeness and Lean `@[open_question]` search-key checks
- Lean static hygiene scan (broad imports, suppression directives, `sorry`, `native_decide`, `axiom`)
- Optional execution of experiment verifiers under `python3 -E -B -O`
- Optional or automatic `frontier/` audit when `frontier/` is touched

Usage:
    python3 tools/check_submission.py experiments/robbins-rank-stopping
    python3 tools/check_submission.py --diff main --run-verifiers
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
from collections.abc import Collection, Sequence
from pathlib import Path
from typing import Literal

if __package__:
    from . import check_prior_art, check_records, verify_lean
else:
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    import check_prior_art  # noqa: E402
    import check_records  # noqa: E402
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
MAX_PRIVACY_SCAN_BYTES = 2 * 1024 * 1024
DENY_PATTERNS_ENV = "CHECK_SUBMISSION_DENY_PATTERNS"
SKIPPED_DIR_NAMES: frozenset[str] = frozenset({".git", ".lake", ".venv", "__pycache__", "node_modules"})
VERIFIER_PREFIXES: tuple[str, ...] = ("verify", "independent", "check")
OPTIONAL_EXTERNAL_VERIFIER_MODULES: frozenset[str] = frozenset(
    {"cvxpy", "flint", "gmpy2", "mpmath", "numpy", "ortools", "scipy", "sympy", "z3"}
)
_MISSING_MODULE_RE = re.compile(r"ModuleNotFoundError:\s+No module named ['\"]([^'\"]+)['\"]")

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

_NON_NEWLINE_RE = re.compile(r"[^\n]")
_LEAN_CODE_TOKEN_RE = re.compile(r'--|/-|r#*"|"|\'')
_LEAN_BLOCK_TOKEN_RE = re.compile(r"/-|-/")
_LEAN_STR_TOKEN_RE = re.compile(r'\\.|"', re.DOTALL)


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
    experiment_dirs: tuple[Path, ...]
    lean_files: tuple[Path, ...]
    touches_frontier_map: bool
    target_labels: tuple[str, ...]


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


def discover_python_verifiers(exp_dir: Path) -> tuple[Path, ...]:
    """Return non-test verifier scripts under an experiment directory."""
    if not exp_dir.is_dir():
        return ()
    found: list[Path] = []
    for path in sorted(exp_dir.rglob("*.py")):
        rel_parts = path.relative_to(exp_dir).parts
        if any(part.startswith(".") or part in SKIPPED_DIR_NAMES for part in rel_parts[:-1]):
            continue
        if is_python_test_file(path):
            continue
        if path.name.startswith(VERIFIER_PREFIXES):
            found.append(path)
    return tuple(found)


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


def check_lean_static_text(
    text: str,
    rel_path: str,
    *,
    stripped_text: str | None = None,
) -> list[Finding]:
    """Run static Lean hygiene checks on a single file's text."""
    findings = _scan_raw_lean_directives(text, rel_path)
    stripped = strip_lean_comments_and_strings(text) if stripped_text is None else stripped_text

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


def _line_number_at(text: str, offset: int) -> int:
    return text.count("\n", 0, offset) + 1


def check_privacy(
    root: Path,
    files: Sequence[Path],
    *,
    extra_patterns: Sequence[re.Pattern[str]] = (),
) -> list[Finding]:
    """Scan text files for personal paths, credentials, raw non-doc IPs, and extra deny rules."""
    findings: list[Finding] = []
    for path in files:
        if path.suffix.lower() not in PRIVACY_SCAN_SUFFIXES or not path.is_file():
            continue
        try:
            if path.stat().st_size > MAX_PRIVACY_SCAN_BYTES:
                continue
            text = path.read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError):
            continue

        rel_posix = _rel_posix(root, path)
        file_findings: list[Finding] = []

        for rule_name, pattern, message in _PRIVACY_RULES:
            seen_lines: set[int] = set()
            for match in pattern.finditer(text):
                lineno = _line_number_at(text, match.start())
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

        ipv4_lines: set[tuple[int, str]] = set()
        for ip_pattern in (_URL_IPV4_RE, _SSH_USER_IPV4_RE, _SSH_CMD_IPV4_RE):
            for match in ip_pattern.finditer(text):
                ip_text = match.group(1)
                if not _is_non_doc_ipv4(ip_text):
                    continue
                lineno = _line_number_at(text, match.start())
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
            seen_extra: set[int] = set()
            for match in extra_pattern.finditer(text):
                lineno = _line_number_at(text, match.start())
                if lineno in seen_extra:
                    continue
                seen_extra.add(lineno)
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

        file_findings.sort(key=lambda f: (f.line or 0, f.message))
        findings.extend(file_findings)
    return findings


def check_verifier_asserts(root: Path, files: Sequence[Path]) -> list[Finding]:
    """Reject bare `assert` statements in non-test Python scripts under `experiments/`."""
    findings: list[Finding] = []
    for path in files:
        if path.suffix != ".py" or is_python_test_file(path):
            continue
        if not _is_under_dir(root, path, "experiments"):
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
                        "Bare `assert` in experiment verifier. Replace bare `assert` with an "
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
    """Reject unsound `drat-trim` `lrat-check` usage in experiment or paper scripts."""
    findings: list[Finding] = []
    for path in files:
        if path.suffix not in {".py", ".sh"} or is_python_test_file(path) or not path.is_file():
            continue
        if not (_is_under_dir(root, path, "experiments") or _is_under_dir(root, path, "papers")):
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


def _sanitize_root_prefix(root: Path, message: str) -> str:
    prefix = root.resolve().as_posix().rstrip("/") + "/"
    return message.replace(prefix, "")


def check_prior_work(
    root: Path,
    experiment_dirs: Sequence[Path],
    lean_files: Sequence[Path],
    *,
    required_venues: Collection[str],
) -> list[Finding]:
    """Verify prior-work records for experiment directories and `@[open_question]` search keys."""
    findings: list[Finding] = []
    for exp_dir in experiment_dirs:
        rel_record = _rel_posix(root, exp_dir / check_records.RECORD)
        for problem in check_records.record_problems(exp_dir, required_venues=required_venues):
            findings.append(
                Finding(
                    check="prior_work",
                    severity="error",
                    path=rel_record,
                    message=_sanitize_root_prefix(root, problem),
                )
            )
    for lean_file in lean_files:
        if not lean_file.is_file():
            continue
        rel_posix = _rel_posix(root, lean_file)
        try:
            problems = check_records.question_problems(lean_file)
        except (OSError, UnicodeDecodeError) as exc:
            findings.append(
                Finding(
                    check="prior_work",
                    severity="error",
                    path=rel_posix,
                    message=f"Could not read Lean file for open-question check: {exc}",
                )
            )
            continue
        for problem in problems:
            findings.append(
                Finding(
                    check="prior_work",
                    severity="error",
                    path=rel_posix,
                    message=_sanitize_root_prefix(root, problem),
                )
            )
    return findings


def check_lean_static(root: Path, lean_files: Sequence[Path]) -> list[Finding]:
    """Run static Lean hygiene checks on all in-scope `.lean` files outside `tools/`."""
    findings: list[Finding] = []
    for lean_file in lean_files:
        if _is_under_dir(root, lean_file, "tools") or not lean_file.is_file():
            continue
        rel_posix = _rel_posix(root, lean_file)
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
        findings.extend(check_lean_static_text(text, rel_posix))
    return findings


_TRUTHMINES_IMPORT_RE = re.compile(r"^\s*import\s+TruthMines\.([A-Za-z0-9_]+)\b", re.MULTILINE)
_TRUTHMINES_CORE_IMPORT_RE = re.compile(
    r"^\s*(?:(?:public|private|meta)\s+)*import(?:\s+all)?\s+(TruthMines\.Core\.[A-Za-z0-9_.]+)\b",
    re.MULTILINE,
)
_TRUTHMINES_README_ROW_RE = re.compile(r"^\|\s*\[([A-Za-z0-9_]+)\]\(", re.MULTILINE)
_TRUTHMINES_README_COUNT_RE = re.compile(r"^##\s+All packages\s*\((\d+)\)\s*$", re.MULTILINE)
_ROOT_README_COUNT_RE = re.compile(
    r"Browse all (\d+) Lean 4 packages in \[TruthMines/README\.md\]\(TruthMines/README\.md\)"
)


def _touches_truthmines_catalog(root: Path, files: Sequence[Path]) -> bool:
    for path in files:
        rel = _rel_path(root, path)
        if rel is None or not rel.parts:
            continue
        rel_posix = rel.as_posix()
        if rel_posix in {"TruthMines.lean", "TruthMines/README.md", "README.md"}:
            return True
        if rel.parts[0] == "TruthMines" and len(rel.parts) >= 2 and rel.parts[1] != "Core":
            return True
    return False


def check_truthmines_catalog(root: Path, files: Sequence[Path]) -> list[Finding]:
    """Verify TruthMines/<Pkg> directories match TruthMines.lean imports and README catalogs."""
    if not _touches_truthmines_catalog(root, files):
        return []
    tm_dir = root / "TruthMines"
    tm_lean = root / "TruthMines.lean"
    tm_readme = tm_dir / "README.md"
    if not (tm_dir.is_dir() and tm_lean.is_file() and tm_readme.is_file()):
        return []

    pkg_dirs = {
        child.name
        for child in tm_dir.iterdir()
        if child.is_dir()
        and not child.name.startswith(".")
        and child.name != "Core"
        and any(child.rglob("*.lean"))
    }
    findings: list[Finding] = []

    lean_text = tm_lean.read_text(encoding="utf-8")
    imported_pkgs = set(_TRUTHMINES_IMPORT_RE.findall(lean_text))
    for pkg in sorted(pkg_dirs - imported_pkgs):
        findings.append(
            Finding(
                check="truthmines_catalog",
                severity="error",
                path="TruthMines.lean",
                message=(
                    f"Package directory `TruthMines/{pkg}/` is not imported by `TruthMines.lean`. "
                    f"Add an `import TruthMines.{pkg}...` entry to `TruthMines.lean`."
                ),
            )
        )

    readme_text = tm_readme.read_text(encoding="utf-8")
    if "## All packages" not in readme_text:
        findings.append(
            Finding(
                check="truthmines_catalog",
                severity="error",
                path="TruthMines/README.md",
                message="Missing `## All packages` section in `TruthMines/README.md`.",
            )
        )
    else:
        all_pkg_section = readme_text.split("## All packages", 1)[1]
        listed_pkgs = set(_TRUTHMINES_README_ROW_RE.findall(all_pkg_section))
        for pkg in sorted(pkg_dirs - listed_pkgs):
            findings.append(
                Finding(
                    check="truthmines_catalog",
                    severity="error",
                    path="TruthMines/README.md",
                    message=(
                        f"Package `TruthMines/{pkg}/` is missing from `TruthMines/README.md`. "
                        f"Add a table row for `[{pkg}]` under `## All packages`."
                    ),
                )
            )
        for pkg in sorted(listed_pkgs - pkg_dirs):
            findings.append(
                Finding(
                    check="truthmines_catalog",
                    severity="error",
                    path="TruthMines/README.md",
                    message=(
                        f"Catalog entry `[{pkg}]` in `TruthMines/README.md` has no matching "
                        f"`TruthMines/{pkg}/` Lean package directory. Remove or rename the row."
                    ),
                )
            )
        count_match = _TRUTHMINES_README_COUNT_RE.search(readme_text)
        if count_match and int(count_match.group(1)) != len(pkg_dirs):
            findings.append(
                Finding(
                    check="truthmines_catalog",
                    severity="error",
                    path="TruthMines/README.md",
                    message=(
                        f"`TruthMines/README.md` declares {count_match.group(1)} packages, "
                        f"but `TruthMines/` contains {len(pkg_dirs)} Lean package directories. "
                        f"Update the heading to `## All packages ({len(pkg_dirs)})`."
                    ),
                )
            )

    root_readme = root / "README.md"
    if root_readme.is_file():
        root_text = root_readme.read_text(encoding="utf-8")
        root_match = _ROOT_README_COUNT_RE.search(root_text)
        if root_match and int(root_match.group(1)) != len(pkg_dirs):
            findings.append(
                Finding(
                    check="truthmines_catalog",
                    severity="error",
                    path="README.md",
                    message=(
                        f"`README.md` declares {root_match.group(1)} Lean 4 packages, "
                        f"but `TruthMines/` contains {len(pkg_dirs)}. "
                        f"Update `README.md` to say `{len(pkg_dirs)} Lean 4 packages`."
                    ),
                )
            )

    return findings


def check_truthmines_core_reuse(root: Path, files: Sequence[Path]) -> list[Finding]:
    """Check that touched `TruthMines/Core/` modules are actually reused across packages."""
    touched_core: list[tuple[str, str]] = []
    for path in files:
        if path.suffix != ".lean" or not path.is_file():
            continue
        rel = _rel_path(root, path)
        if rel is None or len(rel.parts) < 3:
            continue
        if rel.parts[0] == "TruthMines" and rel.parts[1] == "Core":
            mod_name = ".".join(rel.with_suffix("").parts)
            touched_core.append((mod_name, rel.as_posix()))

    if not touched_core:
        return []

    tm_dir = root / "TruthMines"
    if not tm_dir.is_dir():
        return []

    core_importers: dict[str, set[str]] = {}
    direct_pkg_consumers: dict[str, set[str]] = {}
    for lean_file in _walk_directory_files(tm_dir):
        if lean_file.suffix != ".lean":
            continue
        rel = _rel_path(root, lean_file)
        if rel is None or len(rel.parts) < 3 or rel.parts[0] != "TruthMines":
            continue
        try:
            text = lean_file.read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError):
            continue
        stripped = strip_lean_comments_and_strings(text)
        imported_core = set(_TRUTHMINES_CORE_IMPORT_RE.findall(stripped))
        if not imported_core:
            continue
        if rel.parts[1] == "Core":
            this_mod = ".".join(rel.with_suffix("").parts)
            for dep in imported_core:
                core_importers.setdefault(dep, set()).add(this_mod)
        else:
            pkg = rel.parts[1]
            for dep in imported_core:
                direct_pkg_consumers.setdefault(dep, set()).add(pkg)

    findings: list[Finding] = []
    for mod_name, rel_posix in sorted(dict.fromkeys(touched_core)):
        visited = {mod_name}
        stack = [mod_name]
        consumers: set[str] = set()
        while stack:
            current = stack.pop()
            consumers.update(direct_pkg_consumers.get(current, ()))
            for parent in core_importers.get(current, ()):
                if parent not in visited:
                    visited.add(parent)
                    stack.append(parent)

        if not consumers:
            findings.append(
                Finding(
                    check="truthmines_core_reuse",
                    severity="error",
                    path=rel_posix,
                    message=(
                        f"Core module `{mod_name}` is not imported by any `TruthMines/<Pkg>/` package. "
                        "Remove unused `TruthMines/Core/` modules or import them from at least two packages."
                    ),
                )
            )
        elif len(consumers) == 1:
            sole_pkg = next(iter(consumers))
            findings.append(
                Finding(
                    check="truthmines_core_reuse",
                    severity="warning",
                    path=rel_posix,
                    message=(
                        f"Core module `{mod_name}` is only used by one package (`TruthMines/{sole_pkg}/`). "
                        f"Keep single-package helpers inside `TruthMines/{sole_pkg}/` and move them to "
                        "`TruthMines/Core/` only when reused by at least two packages."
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


def run_python_verifiers(
    root: Path,
    experiment_dirs: Sequence[Path],
    *,
    timeout: int = 120,
) -> list[Finding]:
    """Execute discovered Python verifiers under `python3 -E -B -O`."""
    findings: list[Finding] = []
    for exp_dir in experiment_dirs:
        for script in discover_python_verifiers(exp_dir):
            rel_posix = _rel_posix(root, script)
            script_arg = script.relative_to(exp_dir).as_posix()
            cmd = [sys.executable, "-E", "-B", "-O", script_arg]
            try:
                proc = subprocess.run(
                    cmd,
                    cwd=exp_dir,
                    capture_output=True,
                    text=True,
                    timeout=timeout,
                    check=False,
                )
            except subprocess.TimeoutExpired:
                findings.append(
                    Finding(
                        check="python_verifiers",
                        severity="error",
                        path=rel_posix,
                        message=f"Verifier timed out after {timeout}s under `python3 -E -B -O`.",
                    )
                )
                continue
            except OSError as exc:
                findings.append(
                    Finding(
                        check="python_verifiers",
                        severity="error",
                        path=rel_posix,
                        message=f"Failed to launch verifier: {exc}",
                    )
                )
                continue
            if proc.returncode != 0:
                missing_match = _MISSING_MODULE_RE.search(proc.stderr or "")
                missing_root = missing_match.group(1).split(".", 1)[0] if missing_match else ""
                if missing_root in OPTIONAL_EXTERNAL_VERIFIER_MODULES:
                    findings.append(
                        Finding(
                            check="python_verifiers",
                            severity="warning",
                            path=rel_posix,
                            message=(
                                f"Skipped verifier because optional external package `{missing_root}` "
                                "is not installed in this environment."
                            ),
                        )
                    )
                    continue
                detail = _sanitize_root_prefix(root, _summarize_output(proc.stdout, proc.stderr))
                findings.append(
                    Finding(
                        check="python_verifiers",
                        severity="error",
                        path=rel_posix,
                        message=(
                            f"Verifier exited with status {proc.returncode} under "
                            f"`python3 -E -B -O`: {detail}"
                        ),
                    )
                )
    return findings


def check_frontier(root: Path, *, timeout: int = 60) -> list[Finding]:
    """Run strict curated audit and evidence tests when `frontier/` exists."""
    fm_dir = root / "frontier"
    if not fm_dir.is_dir():
        return []

    findings: list[Finding] = []
    audit_script = fm_dir / "audit_curated.py"
    if not audit_script.is_file():
        findings.append(
            Finding(
                check="frontier",
                severity="error",
                path="frontier/audit_curated.py",
                message="Missing `frontier/audit_curated.py`.",
            )
        )
    else:
        try:
            proc = subprocess.run(
                [sys.executable, "-E", "-B", "frontier/audit_curated.py", "--strict"],
                cwd=root,
                capture_output=True,
                text=True,
                timeout=timeout,
                check=False,
            )
        except subprocess.TimeoutExpired:
            findings.append(
                Finding(
                    check="frontier",
                    severity="error",
                    path="frontier/audit_curated.py",
                    message=f"`audit_curated.py --strict` timed out after {timeout}s.",
                )
            )
        except OSError as exc:
            findings.append(
                Finding(
                    check="frontier",
                    severity="error",
                    path="frontier/audit_curated.py",
                    message=f"Failed to launch `audit_curated.py --strict`: {exc}",
                )
            )
        else:
            if proc.returncode != 0:
                detail = _sanitize_root_prefix(root, _summarize_output(proc.stdout, proc.stderr))
                findings.append(
                    Finding(
                        check="frontier",
                        severity="error",
                        path="frontier/audit_curated.py",
                        message=f"`audit_curated.py --strict` failed (exit {proc.returncode}): {detail}",
                    )
                )

    test_evidence = fm_dir / "test_evidence.py"
    if test_evidence.is_file():
        try:
            proc = subprocess.run(
                [
                    sys.executable,
                    "-E",
                    "-B",
                    "-m",
                    "unittest",
                    "discover",
                    "-s",
                    "frontier",
                    "-p",
                    "test_evidence.py",
                ],
                cwd=root,
                capture_output=True,
                text=True,
                timeout=timeout,
                check=False,
            )
        except subprocess.TimeoutExpired:
            findings.append(
                Finding(
                    check="frontier",
                    severity="error",
                    path="frontier/test_evidence.py",
                    message=f"`test_evidence.py` timed out after {timeout}s.",
                )
            )
        except OSError as exc:
            findings.append(
                Finding(
                    check="frontier",
                    severity="error",
                    path="frontier/test_evidence.py",
                    message=f"Failed to launch `test_evidence.py`: {exc}",
                )
            )
        else:
            if proc.returncode != 0:
                detail = _sanitize_root_prefix(root, _summarize_output(proc.stdout, proc.stderr))
                findings.append(
                    Finding(
                        check="frontier",
                        severity="error",
                        path="frontier/test_evidence.py",
                        message=f"`test_evidence.py` failed (exit {proc.returncode}): {detail}",
                    )
                )
    return findings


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


def resolve_targets(
    root: Path,
    targets: Sequence[str],
    *,
    diff_base: str | None = None,
) -> ResolvedTargets:
    """Resolve explicit paths and/or a git diff into concrete files and scopes."""
    resolved_root = root.resolve()
    files: set[Path] = set()
    experiment_dirs: set[Path] = set()
    labels: list[str] = []
    touches_frontier_map = False

    def register_path(path: Path) -> None:
        nonlocal touches_frontier_map
        rel = _rel_path(resolved_root, path)
        if rel is None or not rel.parts:
            return
        if rel.parts[0] == "frontier":
            touches_frontier_map = True
        if rel.parts[0] == "experiments":
            if len(rel.parts) >= 2:
                exp_dir = (resolved_root / "experiments" / rel.parts[1]).resolve()
                if exp_dir.is_dir():
                    experiment_dirs.add(exp_dir)
            elif path.is_dir():
                for child in sorted(path.iterdir()):
                    if child.is_dir() and not child.name.startswith("."):
                        experiment_dirs.add(child.resolve())

    if diff_base is not None:
        labels.append(f"diff:{diff_base}")
        for changed in _git_changed_files(resolved_root, diff_base):
            files.add(changed)
            register_path(changed)

    for raw_target in targets:
        raw_path = Path(raw_target)
        candidate = raw_path.resolve() if raw_path.is_absolute() else (resolved_root / raw_path).resolve()
        if not candidate.exists():
            raise FileNotFoundError(f"Target does not exist: {raw_target}")
        labels.append(_rel_posix(resolved_root, candidate))
        register_path(candidate)
        if candidate.is_file():
            files.add(candidate)
        elif candidate.is_dir():
            for child_file in _walk_directory_files(candidate):
                files.add(child_file)
                register_path(child_file)

    sorted_files = tuple(sorted(files))
    lean_files = tuple(p for p in sorted_files if p.suffix == ".lean")
    return ResolvedTargets(
        files=sorted_files,
        experiment_dirs=tuple(sorted(experiment_dirs)),
        lean_files=lean_files,
        touches_frontier_map=touches_frontier_map,
        target_labels=tuple(dict.fromkeys(labels)),
    )


def run_submission_checks(
    root: Path,
    resolved: ResolvedTargets,
    *,
    allow_legacy_venues: bool = False,
    run_verifiers: bool = False,
    verifier_timeout: int = 120,
    check_frontier_map_flag: bool = False,
    skip_frontier_map: bool = False,
    frontier_map_timeout: int = 60,
    extra_deny_patterns: Sequence[re.Pattern[str]] = (),
) -> SubmissionReport:
    """Run all applicable submission gate checks and return a structured report."""
    resolved_root = root.resolve()
    required_venues: Collection[str] = () if allow_legacy_venues else check_prior_art.ALL_VENUES
    should_check_frontier_map = (
        (check_frontier_map_flag or resolved.touches_frontier_map) and not skip_frontier_map
    )

    checks_run: list[str] = []
    findings: list[Finding] = []

    check_plan = [
        (
            "privacy",
            True,
            lambda: check_privacy(resolved_root, resolved.files, extra_patterns=extra_deny_patterns),
        ),
        (
            "verifier_asserts",
            True,
            lambda: check_verifier_asserts(resolved_root, resolved.files),
        ),
        (
            "lrat_checker",
            True,
            lambda: check_lrat_checker(resolved_root, resolved.files),
        ),
        (
            "prior_work",
            True,
            lambda: check_prior_work(
                resolved_root,
                resolved.experiment_dirs,
                resolved.lean_files,
                required_venues=required_venues,
            ),
        ),
        (
            "lean_static",
            True,
            lambda: check_lean_static(resolved_root, resolved.lean_files),
        ),
        (
            "truthmines_catalog",
            True,
            lambda: check_truthmines_catalog(resolved_root, resolved.files),
        ),
        (
            "truthmines_core_reuse",
            True,
            lambda: check_truthmines_core_reuse(resolved_root, resolved.files),
        ),
        (
            "python_verifiers",
            run_verifiers,
            lambda: run_python_verifiers(
                resolved_root, resolved.experiment_dirs, timeout=verifier_timeout
            ),
        ),
        (
            "frontier",
            should_check_frontier_map,
            lambda: check_frontier(resolved_root, timeout=frontier_map_timeout),
        ),
    ]

    for check_name, enabled, runner in check_plan:
        if not enabled:
            continue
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
        "--allow-legacy-venues",
        action="store_true",
        help="Do not require newly added prior-art venues such as hexagon and zenodo.",
    )
    parser.add_argument(
        "--run-verifiers",
        action="store_true",
        help="Execute discovered experiment Python verifiers under `python3 -E -B -O`.",
    )
    parser.add_argument(
        "--verifier-timeout",
        type=int,
        default=120,
        metavar="SEC",
        help="Per-verifier timeout in seconds when --run-verifiers is set (default: 120).",
    )
    parser.add_argument(
        "--check-frontier",
        dest="check_frontier",
        action="store_true",
        help="Run frontier strict audit and evidence tests even if frontier/ was not targeted.",
    )
    parser.add_argument(
        "--skip-frontier",
        dest="skip_frontier",
        action="store_true",
        help="Skip automatic frontier checks even when frontier/ files are in scope.",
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

    if args.verifier_timeout <= 0:
        print("Error: --verifier-timeout must be a positive integer.", file=sys.stderr)
        return 2

    if not args.targets and args.diff_base is None and not args.check_frontier:
        print(
            "Error: specify at least one target path, --diff BASE, or --check-frontier.",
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

    will_run_frontier_map = (
        (args.check_frontier or resolved.touches_frontier_map) and not args.skip_frontier
    )
    if (
        not resolved.files
        and not resolved.experiment_dirs
        and not resolved.lean_files
        and not will_run_frontier_map
    ):
        print("Error: no targets resolved to check.", file=sys.stderr)
        return 2

    report = run_submission_checks(
        root,
        resolved,
        allow_legacy_venues=args.allow_legacy_venues,
        run_verifiers=args.run_verifiers,
        verifier_timeout=args.verifier_timeout,
        check_frontier_map_flag=args.check_frontier,
        skip_frontier_map=args.skip_frontier,
        extra_deny_patterns=extra_deny,
    )

    if args.as_json:
        print(json.dumps(report_to_dict(report), indent=2))
    else:
        print(format_report_text(report))

    return 0 if report.passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
