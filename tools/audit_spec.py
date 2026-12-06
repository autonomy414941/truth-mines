#!/usr/bin/env python3
"""Standalone cross-vendor blind Lean 4 specification auditor.

Audits whether a Lean 4 formalization faithfully matches an intended mathematical
statement via a two-pass blind protocol:

1. Pass 1 (Blind Back-Translation): strips Lean comments/docstrings by default
   and asks a translator model, running inside a fresh empty directory with zero
   access to repository files or the source statement, to translate the Lean 4
   specification literally into plain mathematics.
2. Pass 2 (Independent Referee Alignment): gives a referee model (a different
   vendor by default), also running inside a fresh empty directory, the Lean 4
   specification, Pass 1 back-translation, and verbatim source statement, and
   requires a structured JSON verdict validated against six mandatory checklist
   dimensions and structural consistency rules.

Subcommands:
- `packet`: build a deterministic blind audit packet for a Lean 4 file.
- `verify`: validate a saved verdict JSON against the current Lean file SHA-256
  and structural consistency rules.
- `run`: execute Pass 1 and Pass 2 in isolated empty directories and emit the
  validated verdict.
"""
from __future__ import annotations

import argparse
import dataclasses
import hashlib
import json
import re
import subprocess
import sys
import tempfile
from collections.abc import Callable, Sequence
from pathlib import Path
from typing import Literal

VendorName = Literal["claude", "codex", "gemini"]
VerdictStatus = Literal["PASS", "FAIL", "NEEDS_REVIEW"]
IssueSeverity = Literal["blocker", "major", "minor"]
ChecklistStatus = Literal["pass", "fail", "unclear"]

VALID_VENDORS: tuple[VendorName, ...] = ("claude", "codex", "gemini")
VALID_VERDICT_STATUSES: frozenset[str] = frozenset({"PASS", "FAIL", "NEEDS_REVIEW"})
VALID_ISSUE_SEVERITIES: frozenset[str] = frozenset({"blocker", "major", "minor"})
VALID_CHECKLIST_STATUSES: frozenset[str] = frozenset({"pass", "fail", "unclear"})

CHECKLIST_DIMENSIONS: tuple[str, ...] = (
    "quantifiers",
    "domains",
    "boundary_cases",
    "inequality_direction",
    "non_vacuity",
    "faithfulness",
)
_CHECKLIST_DIMENSION_SET: frozenset[str] = frozenset(CHECKLIST_DIMENSIONS)

DEFAULT_TRANSLATOR: VendorName = "claude"
DEFAULT_REFEREE: VendorName = "codex"
DEFAULT_TIMEOUT_SECONDS = 300


@dataclasses.dataclass(frozen=True)
class BlindSpec:
    path: str
    raw_sha256: str
    blind_sha256: str
    stripped_comments: bool
    lean_code: str
    declarations: tuple[str, ...]


@dataclasses.dataclass(frozen=True)
class SpecIssue:
    category: str
    severity: IssueSeverity
    message: str


@dataclasses.dataclass(frozen=True)
class ChecklistItem:
    name: str
    status: ChecklistStatus
    note: str


@dataclasses.dataclass(frozen=True)
class AuditVerdict:
    status: VerdictStatus
    translator: str
    referee: str
    raw_sha256: str
    blind_sha256: str
    back_translation: str
    checklist: tuple[ChecklistItem, ...]
    issues: tuple[SpecIssue, ...]
    summary: str


@dataclasses.dataclass(frozen=True)
class VendorAdapter:
    name: VendorName
    argv_template: tuple[str, ...]
    prompt_via_stdin: bool

    def __post_init__(self) -> None:
        for token in self.argv_template:
            if token in ("--model", "-m") or token.startswith("--model="):
                raise ValueError(
                    f"VendorAdapter {self.name!r} must leave the model flag unset (found {token!r})."
                )

    def build_command(self, *, cwd: Path, prompt: str) -> tuple[list[str], str | None]:
        """Render the argv list and optional stdin payload without recursive interpolation."""
        replacements = {"cwd": str(cwd), "prompt": prompt}
        cmd = [
            _TEMPLATE_PLACEHOLDER_RE.sub(lambda m: replacements[m.group(1)], token)
            for token in self.argv_template
        ]
        stdin_text = prompt if self.prompt_via_stdin else None
        return cmd, stdin_text


@dataclasses.dataclass(frozen=True)
class CommandOutput:
    returncode: int
    stdout: str
    stderr: str


CommandRunner = Callable[[Sequence[str], Path, str | None, int], CommandOutput]


class VendorRunError(RuntimeError):
    """Raised when a vendor CLI invocation fails, times out, or returns empty output."""


VENDOR_ADAPTERS: dict[VendorName, VendorAdapter] = {
    "claude": VendorAdapter(
        name="claude",
        argv_template=("claude", "-p", "--permission-mode", "dontAsk", "--allowedTools", ""),
        prompt_via_stdin=True,
    ),
    "codex": VendorAdapter(
        name="codex",
        argv_template=(
            "codex",
            "exec",
            "-s",
            "read-only",
            "--skip-git-repo-check",
            "--ephemeral",
            "-C",
            "{cwd}",
            "-",
        ),
        prompt_via_stdin=True,
    ),
    "gemini": VendorAdapter(
        name="gemini",
        argv_template=("agy", "--mode", "plan", "-p", "{prompt}"),
        prompt_via_stdin=False,
    ),
}

_TEMPLATE_PLACEHOLDER_RE = re.compile(r"\{(cwd|prompt)\}")
_LEAN_CODE_TOKEN_RE = re.compile(r'--|/-|«|r#*"|"|\'')
_LEAN_BLOCK_TOKEN_RE = re.compile(r"/-|-/")
_LEAN_STR_TOKEN_RE = re.compile(r'\\.|"', re.DOTALL)
_HEX_DIGITS = frozenset("0123456789abcdefABCDEF")

_IDENT_HEAD = r"(?:«[^»]+»|(?:[^\W\d]|_)[\w'?!]*)"
_IDENT_SEG = r"(?:«[^»]+»|[\w'?!]+)"
_QUAL_NAME = rf"{_IDENT_HEAD}(?:\.{_IDENT_SEG})*"
_ATTR_BLOCK = r"@\[[^\]]*\]"
_DECL_PREFIX = (
    rf"(?:{_ATTR_BLOCK}\s*|"
    r"(?:private|protected|public|noncomputable|nonrec|unsafe|partial|meta|local|scoped)\s+)"
)
_DECL_RE = re.compile(
    rf"^\s*(?:{_DECL_PREFIX})*"
    rf"(?:theorem|lemma|def|abbrev|structure|inductive|class(?:\s+inductive)?)\s+"
    rf"(?P<name>{_QUAL_NAME})"
)
_FENCED_JSON_RE = re.compile(r"```(?:json)?\s*(.*?)```", re.DOTALL | re.IGNORECASE)
_BACKTICK_RUN_RE = re.compile(r"`+")


def _sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def _is_lean_id_char(ch: str) -> bool:
    return ch.isalnum() or ch in {"_", "'"}


_VERDICT_STATUS_MAP: dict[str, VerdictStatus] = {
    "PASS": "PASS",
    "FAIL": "FAIL",
    "NEEDS_REVIEW": "NEEDS_REVIEW",
}
_CHECKLIST_STATUS_MAP: dict[str, ChecklistStatus] = {
    "pass": "pass",
    "fail": "fail",
    "unclear": "unclear",
}
_ISSUE_SEVERITY_MAP: dict[str, IssueSeverity] = {
    "blocker": "blocker",
    "major": "major",
    "minor": "minor",
}


def _lean_char_literal_length(text: str, start: int) -> int:
    if start > 0 and _is_lean_id_char(text[start - 1]):
        return 0
    n = len(text)
    if start + 1 >= n:
        return 0
    nxt = text[start + 1]
    if nxt == "\\":
        if (
            start + 5 < n
            and text[start + 2] == "x"
            and all(c in _HEX_DIGITS for c in text[start + 3 : start + 5])
            and text[start + 5] == "'"
        ):
            return 6
        if (
            start + 7 < n
            and text[start + 2] == "u"
            and all(c in _HEX_DIGITS for c in text[start + 3 : start + 7])
            and text[start + 7] == "'"
        ):
            return 8
        if start + 3 < n and text[start + 2] != "\n" and text[start + 3] == "'":
            return 4
        return 0
    if start + 2 < n and nxt not in {"\n", "'"} and text[start + 2] == "'":
        return 3
    return 0


def _tokenize_lean(source: str) -> list[tuple[str, str]]:
    tokens: list[tuple[str, str]] = []
    n = len(source)
    i = 0

    while i < n:
        match = _LEAN_CODE_TOKEN_RE.search(source, i)
        if match is None:
            tokens.append(("code", source[i:]))
            break

        start, end = match.span()
        tok = match.group(0)
        if start > i:
            tokens.append(("code", source[i:start]))

        if tok == "--":
            nl = source.find("\n", end)
            if nl == -1:
                tokens.append(("line_comment", source[start:]))
                break
            tokens.append(("line_comment", source[start:nl]))
            tokens.append(("code", "\n"))
            i = nl + 1
            continue

        if tok == "/-":
            depth = 1
            pos = end
            while depth > 0:
                bmatch = _LEAN_BLOCK_TOKEN_RE.search(source, pos)
                if bmatch is None:
                    pos = n
                    break
                depth += 1 if bmatch.group(0) == "/-" else -1
                pos = bmatch.end()
            tokens.append(("block_comment", source[start:pos]))
            i = pos
            continue

        if tok == "«":
            close_idx = source.find("»", end)
            pos = n if close_idx == -1 else close_idx + 1
            tokens.append(("guillemet", source[start:pos]))
            i = pos
            continue

        if tok.startswith("r"):
            if start > 0 and _is_lean_id_char(source[start - 1]):
                tokens.append(("code", source[start : end - 1]))
                i = end - 1
                continue
            hashes = len(tok) - 2
            closer = '"' + ("#" * hashes)
            close_idx = source.find(closer, end)
            pos = n if close_idx == -1 else close_idx + len(closer)
            tokens.append(("literal", source[start:pos]))
            i = pos
            continue

        if tok == '"':
            pos = end
            while pos < n:
                smatch = _LEAN_STR_TOKEN_RE.search(source, pos)
                if smatch is None:
                    pos = n
                    break
                pos = smatch.end()
                if smatch.group(0) == '"':
                    break
            tokens.append(("literal", source[start:pos]))
            i = pos
            continue

        if tok == "'":
            char_len = _lean_char_literal_length(source, start)
            if char_len:
                tokens.append(("literal", source[start : start + char_len]))
                i = start + char_len
                continue

        tokens.append(("code", tok))
        i = end

    return tokens


def strip_lean_comments(source: str) -> str:
    """Strip Lean 4 line comments and nested block comments while preserving literals.

    Removes `-- ...` line comments and nested `/- ... -/` block comments (including
    `/-- ... -/` docstrings and `/-! ... -/` module docs), while preserving string
    literals (`"..."`), raw string literals (`r#"..."#`), character literals (`'a'`),
    and guillemet identifiers (`«...»`).
    """
    normalized = source.replace("\r\n", "\n")
    had_trailing_newline = normalized.endswith("\n")
    tokens = _tokenize_lean(normalized)

    physical_lines: list[list[tuple[str, str]]] = [[]]
    for kind, chunk in tokens:
        parts = chunk.split("\n")
        for idx, part in enumerate(parts):
            if idx > 0:
                physical_lines.append([])
            if part or kind in {"literal", "block_comment"}:
                physical_lines[-1].append((kind, part))

    kept_lines: list[str] = []
    for line_tokens in physical_lines:
        has_literal = any(kind == "literal" for kind, _ in line_tokens)
        has_comment = any(kind in {"line_comment", "block_comment"} for kind, _ in line_tokens)
        has_real_code = any(
            kind == "guillemet" or (kind == "code" and text.strip())
            for kind, text in line_tokens
        )

        if not has_literal and not has_real_code:
            if has_comment:
                continue
            kept_lines.append("")
            continue

        last_non_comment_idx = -1
        for idx, (kind, text) in enumerate(line_tokens):
            if kind in {"literal", "guillemet"} or (kind == "code" and text.strip()):
                last_non_comment_idx = idx

        pieces: list[str] = []
        seen_non_space = False
        for idx, (kind, text) in enumerate(line_tokens):
            if kind == "line_comment":
                continue
            if kind == "block_comment":
                if idx > last_non_comment_idx:
                    continue
                if not seen_non_space:
                    pieces.append(" " * len(text))
                else:
                    prev_text = "".join(pieces)
                    next_text = "".join(
                        t for k, t in line_tokens[idx + 1 :] if k not in {"line_comment", "block_comment"}
                    )
                    needs_space = bool(
                        prev_text
                        and not prev_text[-1].isspace()
                        and next_text
                        and not next_text[0].isspace()
                    )
                    if needs_space:
                        pieces.append(" ")
                continue
            if idx > last_non_comment_idx and kind == "code":
                continue
            pieces.append(text)
            if kind in {"literal", "guillemet"} or text.strip():
                seen_non_space = True

        rendered = "".join(pieces)
        if not has_literal:
            rendered = rendered.rstrip(" \t")
        kept_lines.append(rendered)

    compacted: list[str] = []
    for line in kept_lines:
        if line == "":
            if compacted and compacted[-1] != "":
                compacted.append("")
        else:
            compacted.append(line)
    while compacted and compacted[-1] == "":
        compacted.pop()

    if not compacted:
        return ""
    result = "\n".join(compacted)
    return result + "\n" if had_trailing_newline else result


def _blank_comments_and_strings(source: str) -> str:
    out: list[str] = []
    for kind, text in _tokenize_lean(source.replace("\r\n", "\n")):
        if kind in {"line_comment", "block_comment", "literal"}:
            out.append("\n".join(" " * len(part) for part in text.split("\n")))
        else:
            out.append(text)
    return "".join(out)


def _extract_declarations(source: str) -> tuple[str, ...]:
    blanked = _blank_comments_and_strings(source)
    found: list[str] = []
    for line in blanked.splitlines():
        match = _DECL_RE.match(line)
        if match:
            found.append(match.group("name"))
    return tuple(dict.fromkeys(found))


def extract_blind_spec(
    source: str,
    *,
    path_label: str,
    strip_comments: bool = True,
) -> BlindSpec:
    """Build a deterministic `BlindSpec` with raw/blind hashes and declaration names."""
    lean_code = strip_lean_comments(source) if strip_comments else source
    return BlindSpec(
        path=path_label,
        raw_sha256=_sha256_text(source),
        blind_sha256=_sha256_text(lean_code),
        stripped_comments=strip_comments,
        lean_code=lean_code,
        declarations=_extract_declarations(source),
    )


def _markdown_fence(text: str) -> str:
    longest = max((len(m.group(0)) for m in _BACKTICK_RUN_RE.finditer(text)), default=0)
    return "`" * max(3, longest + 1)


def build_backtranslation_prompt(spec: BlindSpec) -> str:
    """Build the strictly blind Pass 1 back-translation prompt from `spec.lean_code` alone."""
    fence = _markdown_fence(spec.lean_code)
    return (
        "You are performing a strictly blind mathematical back-translation of a Lean 4 specification.\n"
        "Treat the Lean 4 code below as the sole source of truth. Do not guess an external theorem\n"
        "name, do not infer unstated author intent, and do not consult any external files.\n"
        "Do not invoke any tools, run shell commands, or access the filesystem; everything required\n"
        "is included in this prompt. Respond directly in English plain text.\n\n"
        "Instructions:\n"
        "1. Translate every definition, structure, inductive type, class, binder, quantifier,\n"
        "   type/domain constraint, hypothesis, and theorem/lemma conclusion literally into exact\n"
        "   plain mathematics.\n"
        "2. Preserve exact quantifier order, implicit arguments, typeclass assumptions, strict vs.\n"
        "   non-strict inequalities, and Lean-specific semantics (such as natural-number truncated\n"
        "   subtraction, integer/natural division, division by zero, or empty-domain edge cases).\n"
        "3. Explicitly flag any vacuous hypotheses, contradicting assumptions, trivializing\n"
        "   definitions, unused parameters, or suspicious simplifications.\n"
        "4. Organize your response declaration by declaration in clear plain mathematics.\n\n"
        "Lean 4 specification:\n"
        f"{fence}lean\n"
        f"{spec.lean_code.rstrip()}\n"
        f"{fence}\n"
    )


def build_referee_prompt(
    spec: BlindSpec,
    back_translation: str,
    source_statement: str,
) -> str:
    lean_fence = _markdown_fence(spec.lean_code)
    bt_fence = _markdown_fence(back_translation)
    src_fence = _markdown_fence(source_statement)

    schema_example = json.dumps(
        {
            "status": "PASS | FAIL | NEEDS_REVIEW",
            "summary": "Concise 1-3 sentence assessment of alignment between Lean spec and source.",
            "checklist": [
                {"name": dim, "status": "pass | fail | unclear", "note": "Specific evidence."}
                for dim in CHECKLIST_DIMENSIONS
            ],
            "issues": [
                {
                    "category": "quantifiers | domains | boundary_cases | inequality_direction | non_vacuity | faithfulness | other",
                    "severity": "blocker | major | minor",
                    "message": "Concrete description of the defect.",
                }
            ],
        },
        indent=2,
    )

    return (
        "You are an independent mathematical specification referee auditing whether a Lean 4\n"
        "formalization faithfully represents a verbatim source mathematical statement.\n"
        "Do not assume the formalization is correct. Be adversarial and literal.\n"
        "Do not invoke any tools, run shell commands, or access the filesystem; everything required\n"
        "is included in this prompt. Respond directly in English with the JSON object.\n\n"
        "Check every detail across all six required dimensions:\n"
        "- quantifiers: exact quantifier types, order, scope, and implicit binders.\n"
        "- domains: exact underlying sets/types (e.g. Nat vs Int vs Real, Fin n, positivity).\n"
        "- boundary_cases: edge cases (0, 1, empty sets, degenerate inputs, Lean Nat/div semantics).\n"
        "- inequality_direction: strict vs. non-strict, direction (`<`, `<=`, `>`, `>=`), signs.\n"
        "- non_vacuity: hypotheses are consistent, definitions are non-trivial, conclusion is not vacuous.\n"
        "- faithfulness: overall mathematical equivalence to the source statement without hidden\n"
        "  extra restrictions, weakened conclusions, or altered definitions.\n\n"
        "Consistency rules (enforced automatically):\n"
        "- Include ALL six checklist dimensions with exact names.\n"
        "- Use status \"pass\" (noting N/A when a dimension does not apply), \"fail\" when a defect\n"
        "  exists, or \"unclear\" when faithfulness cannot be determined.\n"
        "- If ANY checklist item is \"fail\" or ANY issue has severity \"blocker\", status MUST be\n"
        "  \"FAIL\" (never \"PASS\").\n"
        "- If ANY checklist item is \"unclear\" (and none failed / no blocker), status MUST be\n"
        "  \"NEEDS_REVIEW\" (never \"PASS\").\n"
        "- Return ONLY a single valid JSON object matching the schema below, with no extra prose.\n\n"
        "Required JSON schema:\n"
        f"```json\n{schema_example}\n```\n\n"
        "Verbatim source mathematical statement:\n"
        f"{src_fence}text\n"
        f"{source_statement.strip()}\n"
        f"{src_fence}\n\n"
        "Independent Pass 1 blind back-translation (produced without seeing the source statement):\n"
        f"{bt_fence}text\n"
        f"{back_translation.strip()}\n"
        f"{bt_fence}\n\n"
        "Lean 4 specification under audit:\n"
        f"{lean_fence}lean\n"
        f"{spec.lean_code.rstrip()}\n"
        f"{lean_fence}\n"
    )


def _extract_json_object(raw_text: str) -> dict[str, object]:
    text = raw_text.strip()
    if not text:
        raise ValueError("Empty referee response; expected a JSON object.")

    try:
        direct = json.loads(text)
    except json.JSONDecodeError:
        direct = None
    if isinstance(direct, dict):
        return direct

    candidates: list[dict[str, object]] = []
    for match in _FENCED_JSON_RE.finditer(text):
        block = match.group(1).strip()
        if not block:
            continue
        try:
            parsed = json.loads(block)
        except json.JSONDecodeError:
            continue
        if isinstance(parsed, dict):
            candidates.append(parsed)

    if candidates:
        for obj in candidates:
            if "status" in obj or "checklist" in obj:
                return obj
        return candidates[0]

    decoder = json.JSONDecoder()
    pos = 0
    while True:
        brace = text.find("{", pos)
        if brace == -1:
            break
        try:
            parsed, end = decoder.raw_decode(text, brace)
        except json.JSONDecodeError:
            pos = brace + 1
            continue
        if isinstance(parsed, dict):
            candidates.append(parsed)
        pos = max(end, brace + 1)

    if candidates:
        for obj in candidates:
            if "status" in obj or "checklist" in obj:
                return obj
        return candidates[0]

    raise ValueError("Could not extract a valid JSON object from referee output.")


def _validate_verdict_dict(
    data: dict[str, object],
    *,
    translator: str,
    referee: str,
    spec: BlindSpec,
    back_translation: str | None = None,
) -> AuditVerdict:
    if not isinstance(translator, str) or not translator.strip():
        raise ValueError("translator must be a non-empty string.")
    if not isinstance(referee, str) or not referee.strip():
        raise ValueError("referee must be a non-empty string.")

    status_raw = data.get("status")
    status = _VERDICT_STATUS_MAP.get(status_raw) if isinstance(status_raw, str) else None
    if status is None:
        raise ValueError(
            f"Invalid verdict status {status_raw!r}; expected one of {sorted(VALID_VERDICT_STATUSES)}."
        )

    summary_raw = data.get("summary")
    if not isinstance(summary_raw, str) or not summary_raw.strip():
        raise ValueError("Verdict 'summary' must be a non-empty string.")
    summary = summary_raw.strip()

    if back_translation is not None:
        resolved_bt = back_translation
    else:
        bt_raw = data.get("back_translation", "")
        if not isinstance(bt_raw, str):
            raise ValueError("Verdict 'back_translation' must be a string.")
        resolved_bt = bt_raw

    checklist_raw = data.get("checklist")
    if not isinstance(checklist_raw, list):
        raise ValueError("Verdict 'checklist' must be a JSON array.")

    by_name: dict[str, ChecklistItem] = {}
    for idx, entry in enumerate(checklist_raw):
        if not isinstance(entry, dict):
            raise ValueError(f"Checklist entry #{idx} must be a JSON object.")
        name = entry.get("name")
        item_status = entry.get("status")
        note = entry.get("note")
        if not isinstance(name, str) or name not in _CHECKLIST_DIMENSION_SET:
            raise ValueError(
                f"Checklist entry #{idx} has invalid name {name!r}; "
                f"expected one of {list(CHECKLIST_DIMENSIONS)}."
            )
        if name in by_name:
            raise ValueError(f"Duplicate checklist dimension: {name!r}.")
        parsed_item_status = (
            _CHECKLIST_STATUS_MAP.get(item_status) if isinstance(item_status, str) else None
        )
        if parsed_item_status is None:
            raise ValueError(
                f"Checklist dimension {name!r} has invalid status {item_status!r}; "
                f"expected one of {sorted(VALID_CHECKLIST_STATUSES)}."
            )
        if not isinstance(note, str):
            raise ValueError(f"Checklist dimension {name!r} must have a string 'note'.")
        by_name[name] = ChecklistItem(
            name=name,
            status=parsed_item_status,
            note=note.strip(),
        )

    missing_dims = [dim for dim in CHECKLIST_DIMENSIONS if dim not in by_name]
    if missing_dims:
        raise ValueError(
            "Checklist is missing required dimension(s): " + ", ".join(missing_dims)
        )
    checklist = tuple(by_name[dim] for dim in CHECKLIST_DIMENSIONS)

    issues_raw = data.get("issues")
    if not isinstance(issues_raw, list):
        raise ValueError("Verdict 'issues' must be a JSON array.")

    issues: list[SpecIssue] = []
    for idx, entry in enumerate(issues_raw):
        if not isinstance(entry, dict):
            raise ValueError(f"Issue entry #{idx} must be a JSON object.")
        category = entry.get("category")
        severity = entry.get("severity")
        message = entry.get("message")
        if not isinstance(category, str) or not category.strip():
            raise ValueError(f"Issue entry #{idx} must have a non-empty string 'category'.")
        parsed_severity = (
            _ISSUE_SEVERITY_MAP.get(severity) if isinstance(severity, str) else None
        )
        if parsed_severity is None:
            raise ValueError(
                f"Issue entry #{idx} has invalid severity {severity!r}; "
                f"expected one of {sorted(VALID_ISSUE_SEVERITIES)}."
            )
        if not isinstance(message, str) or not message.strip():
            raise ValueError(f"Issue entry #{idx} must have a non-empty string 'message'.")
        issues.append(
            SpecIssue(
                category=category.strip(),
                severity=parsed_severity,
                message=message.strip(),
            )
        )
    issues_tuple = tuple(issues)

    failed_dims = [item.name for item in checklist if item.status == "fail"]
    unclear_dims = [item.name for item in checklist if item.status == "unclear"]
    blockers = [issue for issue in issues_tuple if issue.severity == "blocker"]

    if status == "PASS":
        if failed_dims:
            raise ValueError(
                "Inconsistent PASS verdict: failed checklist dimension(s): "
                + ", ".join(failed_dims)
            )
        if blockers:
            raise ValueError(
                f"Inconsistent PASS verdict: {len(blockers)} blocker issue(s) present."
            )
        if unclear_dims:
            raise ValueError(
                "Inconsistent PASS verdict: unclear checklist dimension(s): "
                + ", ".join(unclear_dims)
            )

    return AuditVerdict(
        status=status,
        translator=translator.strip(),
        referee=referee.strip(),
        raw_sha256=spec.raw_sha256,
        blind_sha256=spec.blind_sha256,
        back_translation=resolved_bt,
        checklist=checklist,
        issues=issues_tuple,
        summary=summary,
    )


def parse_and_validate_verdict(
    raw_text: str,
    *,
    translator: str,
    referee: str,
    spec: BlindSpec,
    back_translation: str | None = None,
) -> AuditVerdict:
    """Parse referee JSON output and validate schema and structural consistency."""
    data = _extract_json_object(raw_text)
    return _validate_verdict_dict(
        data,
        translator=translator,
        referee=referee,
        spec=spec,
        back_translation=back_translation,
    )


def verdict_to_dict(verdict: AuditVerdict) -> dict[str, object]:
    """Serialize an `AuditVerdict` to a deterministic JSON-compatible dictionary."""
    return {
        "status": verdict.status,
        "translator": verdict.translator,
        "referee": verdict.referee,
        "cross_vendor": verdict.translator != verdict.referee,
        "raw_sha256": verdict.raw_sha256,
        "blind_sha256": verdict.blind_sha256,
        "back_translation": verdict.back_translation,
        "checklist": [dataclasses.asdict(item) for item in verdict.checklist],
        "issues": [dataclasses.asdict(issue) for issue in verdict.issues],
        "summary": verdict.summary,
    }


def _md_cell(text: str) -> str:
    return " ".join(text.replace("|", "\\|").splitlines()).strip() or "-"


def format_verdict_markdown(verdict: AuditVerdict, *, source_statement: str) -> str:
    """Render an `AuditVerdict` as a readable GitHub-Flavored Markdown report."""
    lines: list[str] = [
        "# Blind Specification Audit Verdict",
        "",
        f"- Status: `{verdict.status}`",
        f"- Translator: `{verdict.translator}`",
        f"- Referee: `{verdict.referee}`",
        f"- Cross-vendor: `{str(verdict.translator != verdict.referee).lower()}`",
        f"- Raw SHA-256: `{verdict.raw_sha256}`",
        f"- Blind SHA-256: `{verdict.blind_sha256}`",
        "",
        "## Summary",
        "",
        verdict.summary,
        "",
        "## Source Statement",
        "",
        source_statement.strip() if source_statement.strip() else "(not provided)",
        "",
        "## Blind Back-Translation",
        "",
        verdict.back_translation.strip() if verdict.back_translation.strip() else "(empty)",
        "",
        "## Alignment Checklist",
        "",
        "| Dimension | Status | Note |",
        "| :--- | :--- | :--- |",
    ]
    for item in verdict.checklist:
        lines.append(f"| `{item.name}` | `{item.status}` | {_md_cell(item.note)} |")

    lines.extend(["", "## Issues", ""])
    if not verdict.issues:
        lines.append("None.")
    else:
        lines.extend(
            [
                "| Severity | Category | Message |",
                "| :--- | :--- | :--- |",
            ]
        )
        for issue in verdict.issues:
            lines.append(
                f"| `{issue.severity}` | `{_md_cell(issue.category)}` | {_md_cell(issue.message)} |"
            )

    return "\n".join(lines)


def build_packet_dict(
    spec: BlindSpec,
    *,
    source_statement: str | None = None,
) -> dict[str, object]:
    """Build a deterministic JSON-serializable blind audit packet."""
    return {
        "path": spec.path,
        "raw_sha256": spec.raw_sha256,
        "blind_sha256": spec.blind_sha256,
        "stripped_comments": spec.stripped_comments,
        "declarations": list(spec.declarations),
        "lean_code": spec.lean_code,
        "pass1_prompt": build_backtranslation_prompt(spec),
        "source_statement": source_statement,
        "checklist_dimensions": list(CHECKLIST_DIMENSIONS),
    }


def format_packet_markdown(
    spec: BlindSpec,
    *,
    source_statement: str | None = None,
) -> str:
    """Format a deterministic blind audit packet as Markdown."""
    prompt = build_backtranslation_prompt(spec)
    prompt_fence = _markdown_fence(prompt)
    decls = ", ".join(f"`{name}`" for name in spec.declarations) if spec.declarations else "(none)"
    lines = [
        "# Blind Specification Audit Packet",
        "",
        f"- Path: `{spec.path}`",
        f"- Raw SHA-256: `{spec.raw_sha256}`",
        f"- Blind SHA-256: `{spec.blind_sha256}`",
        f"- Stripped comments: `{str(spec.stripped_comments).lower()}`",
        f"- Declarations: {decls}",
        "",
        "## Pass 1 Blind Prompt",
        "",
        f"{prompt_fence}text",
        prompt.rstrip(),
        f"{prompt_fence}",
    ]
    if source_statement is not None:
        src_fence = _markdown_fence(source_statement)
        lines.extend(
            [
                "",
                "## Pass 2 Source Statement (withhold from Pass 1)",
                "",
                f"{src_fence}text",
                source_statement.strip(),
                f"{src_fence}",
            ]
        )
    return "\n".join(lines)


def _summarize_cli_error(stdout: str, stderr: str, *, max_chars: int = 400) -> str:
    combined = "\n".join(part.strip() for part in (stderr, stdout) if part.strip()).strip()
    if not combined:
        return "no output"
    tail = " | ".join(combined.splitlines()[-4:])
    return tail[-max_chars:] if len(tail) > max_chars else tail


def _default_command_runner(
    cmd: Sequence[str],
    cwd: Path,
    stdin_text: str | None,
    timeout: int,
) -> CommandOutput:
    run_kwargs: dict[str, object] = {
        "cwd": cwd,
        "capture_output": True,
        "text": True,
        "timeout": timeout,
        "check": False,
    }
    if stdin_text is None:
        run_kwargs["stdin"] = subprocess.DEVNULL
    else:
        run_kwargs["input"] = stdin_text
    try:
        proc = subprocess.run(list(cmd), **run_kwargs)
    except subprocess.TimeoutExpired as exc:
        raise VendorRunError(f"Vendor CLI {cmd[0]!r} timed out after {timeout}s.") from exc
    except OSError as exc:
        raise VendorRunError(f"Failed to launch vendor CLI {cmd[0]!r}: {exc}") from exc
    return CommandOutput(returncode=proc.returncode, stdout=proc.stdout, stderr=proc.stderr)


def invoke_vendor(
    vendor: VendorName,
    prompt: str,
    *,
    timeout: int = DEFAULT_TIMEOUT_SECONDS,
    runner: CommandRunner | None = None,
) -> str:
    """Invoke a vendor CLI in a fresh empty temporary directory and return its stdout."""
    if vendor not in VENDOR_ADAPTERS:
        raise ValueError(f"Unknown vendor {vendor!r}; expected one of {list(VALID_VENDORS)}.")
    if timeout < 1:
        raise ValueError("timeout must be >= 1.")

    adapter = VENDOR_ADAPTERS[vendor]
    exec_runner = _default_command_runner if runner is None else runner

    with tempfile.TemporaryDirectory(prefix=f"audit_spec_{vendor}_") as tmp_dir:
        empty_cwd = Path(tmp_dir)
        cmd, stdin_text = adapter.build_command(cwd=empty_cwd, prompt=prompt)
        output = exec_runner(cmd, empty_cwd, stdin_text, timeout)

    if output.returncode != 0:
        detail = _summarize_cli_error(output.stdout, output.stderr)
        raise VendorRunError(
            f"Vendor {vendor!r} exited with status {output.returncode}: {detail}"
        )

    text = output.stdout.strip()
    if not text:
        detail = _summarize_cli_error(output.stdout, output.stderr)
        if detail == "no output":
            raise VendorRunError(f"Vendor {vendor!r} produced empty output.")
        raise VendorRunError(f"Vendor {vendor!r} produced empty output: {detail}")
    return text


def run_audit(
    spec: BlindSpec,
    source_statement: str,
    *,
    translator: VendorName = DEFAULT_TRANSLATOR,
    referee: VendorName = DEFAULT_REFEREE,
    timeout: int = DEFAULT_TIMEOUT_SECONDS,
    runner: CommandRunner | None = None,
) -> AuditVerdict:
    """Execute the two-pass blind audit using isolated empty working directories."""
    if not source_statement.strip():
        raise ValueError("Source statement must not be empty.")

    pass1_prompt = build_backtranslation_prompt(spec)
    back_translation = invoke_vendor(
        translator,
        pass1_prompt,
        timeout=timeout,
        runner=runner,
    )

    pass2_prompt = build_referee_prompt(spec, back_translation, source_statement)
    referee_output = invoke_vendor(
        referee,
        pass2_prompt,
        timeout=timeout,
        runner=runner,
    )

    return parse_and_validate_verdict(
        referee_output,
        translator=translator,
        referee=referee,
        spec=spec,
        back_translation=back_translation,
    )


def verify_verdict_payload(
    payload: dict[str, object],
    *,
    lean_source: str,
    path_label: str,
    keep_comments: bool = False,
) -> AuditVerdict:
    """Validate a saved verdict JSON dict against the current Lean file's SHA-256 and rules."""
    if not isinstance(payload, dict):
        raise ValueError("Saved verdict must be a JSON object.")

    saved_stripped = payload.get("stripped_comments")
    if saved_stripped is not None and not isinstance(saved_stripped, bool):
        raise ValueError("Saved verdict 'stripped_comments' must be a boolean.")

    if keep_comments:
        if saved_stripped is True:
            raise ValueError(
                "Comment-stripping mismatch: --keep-comments was passed, "
                "but saved verdict has stripped_comments=true."
            )
        strip_comments = False
    elif isinstance(saved_stripped, bool):
        strip_comments = saved_stripped
    else:
        strip_comments = True

    spec = extract_blind_spec(
        lean_source,
        path_label=path_label,
        strip_comments=strip_comments,
    )

    saved_raw_sha = payload.get("raw_sha256")
    if not isinstance(saved_raw_sha, str) or not saved_raw_sha.strip():
        raise ValueError("Saved verdict is missing required string field 'raw_sha256'.")
    if saved_raw_sha != spec.raw_sha256:
        raise ValueError(
            "Lean file SHA-256 drift detected (raw_sha256 mismatch): "
            f"verdict={saved_raw_sha}, current={spec.raw_sha256}."
        )

    saved_blind_sha = payload.get("blind_sha256")
    if not isinstance(saved_blind_sha, str) or not saved_blind_sha.strip():
        raise ValueError("Saved verdict is missing required string field 'blind_sha256'.")
    if saved_blind_sha != spec.blind_sha256:
        raise ValueError(
            "Lean file SHA-256 drift detected (blind_sha256 mismatch): "
            f"verdict={saved_blind_sha}, current={spec.blind_sha256}."
        )

    translator = payload.get("translator")
    referee = payload.get("referee")
    if not isinstance(translator, str) or not translator.strip():
        raise ValueError("Saved verdict is missing required non-empty string 'translator'.")
    if not isinstance(referee, str) or not referee.strip():
        raise ValueError("Saved verdict is missing required non-empty string 'referee'.")

    return _validate_verdict_dict(
        payload,
        translator=translator,
        referee=referee,
        spec=spec,
    )


def _positive_int(value: str) -> int:
    try:
        parsed = int(value)
    except ValueError as exc:
        raise argparse.ArgumentTypeError(f"invalid integer value: {value!r}") from exc
    if parsed < 1:
        raise argparse.ArgumentTypeError("value must be >= 1")
    return parsed


def _load_text_file(path: Path, *, label: str) -> str:
    if not path.is_file():
        raise ValueError(f"{label} does not exist or is not a file: {path}")
    try:
        return path.read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError) as exc:
        raise ValueError(f"Could not read {label} {path}: {exc}") from exc


def _resolve_source_statement(
    source_text: str | None,
    source_file: Path | None,
    *,
    required: bool,
) -> str | None:
    if source_text is not None:
        if not source_text.strip():
            raise ValueError("--source must not be empty.")
        return source_text
    if source_file is not None:
        loaded = _load_text_file(source_file, label="source statement file")
        if not loaded.strip():
            raise ValueError(f"Source statement file is empty: {source_file}")
        return loaded
    if required:
        raise ValueError("One of --source or --source-file is required.")
    return None


def _verdict_exit_code(status: VerdictStatus) -> int:
    return 0 if status == "PASS" else 1


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Cross-vendor blind Lean 4 specification back-translation and alignment auditor."
    )
    subparsers = parser.add_subparsers(dest="command", required=True)

    pkt = subparsers.add_parser(
        "packet",
        help="Build a deterministic blind audit packet for a Lean 4 file.",
    )
    pkt.add_argument("lean_file", type=Path, help="Path to the Lean 4 file to audit.")
    pkt_src = pkt.add_mutually_exclusive_group()
    pkt_src.add_argument("--source", type=str, default=None, help="Verbatim source statement text.")
    pkt_src.add_argument(
        "--source-file", type=Path, default=None, help="File containing the source statement."
    )
    pkt.add_argument(
        "--keep-comments",
        action="store_true",
        help="Preserve Lean comments and docstrings instead of stripping them.",
    )
    pkt.add_argument(
        "--format",
        choices=("json", "markdown"),
        default="json",
        help="Output format (default: json).",
    )

    ver = subparsers.add_parser(
        "verify",
        help="Verify a saved verdict JSON against the current Lean file SHA-256 and rules.",
    )
    ver.add_argument("verdict_json", type=Path, help="Path to the saved verdict JSON file.")
    ver.add_argument(
        "--lean",
        type=Path,
        required=True,
        help="Path to the current Lean 4 file to check SHA-256 against.",
    )
    ver_src = ver.add_mutually_exclusive_group()
    ver_src.add_argument("--source", type=str, default=None, help="Verbatim source statement text.")
    ver_src.add_argument(
        "--source-file", type=Path, default=None, help="File containing the source statement."
    )
    ver.add_argument(
        "--keep-comments",
        action="store_true",
        help="Verify blind hash without stripping comments.",
    )
    ver.add_argument(
        "--format",
        choices=("markdown", "json"),
        default="markdown",
        help="Output format (default: markdown).",
    )

    run = subparsers.add_parser(
        "run",
        help="Execute Pass 1 (blind translation) and Pass 2 (referee alignment) in empty directories.",
    )
    run.add_argument("lean_file", type=Path, help="Path to the Lean 4 file to audit.")
    run_src = run.add_mutually_exclusive_group(required=True)
    run_src.add_argument("--source", type=str, default=None, help="Verbatim source statement text.")
    run_src.add_argument(
        "--source-file", type=Path, default=None, help="File containing the source statement."
    )
    run.add_argument(
        "--translator",
        choices=VALID_VENDORS,
        default=DEFAULT_TRANSLATOR,
        help=f"Vendor CLI for Pass 1 blind back-translation (default: {DEFAULT_TRANSLATOR}).",
    )
    run.add_argument(
        "--referee",
        choices=VALID_VENDORS,
        default=DEFAULT_REFEREE,
        help=f"Vendor CLI for Pass 2 alignment referee (default: {DEFAULT_REFEREE}).",
    )
    run.add_argument(
        "--keep-comments",
        action="store_true",
        help="Preserve Lean comments and docstrings instead of stripping them.",
    )
    run.add_argument(
        "--timeout",
        type=_positive_int,
        default=DEFAULT_TIMEOUT_SECONDS,
        help=f"Per-pass CLI timeout in seconds (default: {DEFAULT_TIMEOUT_SECONDS}).",
    )
    run.add_argument(
        "--format",
        choices=("markdown", "json"),
        default="markdown",
        help="Stdout output format (default: markdown).",
    )
    run.add_argument(
        "--write-json",
        type=Path,
        default=None,
        help="Optional output path to write the verdict JSON artifact.",
    )
    run.add_argument(
        "--write-markdown",
        type=Path,
        default=None,
        help="Optional output path to write the Markdown verdict report.",
    )

    return parser


def _write_artifact(path: Path, content: str) -> None:
    try:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content, encoding="utf-8")
    except OSError as exc:
        raise ValueError(f"Could not write artifact {path}: {exc}") from exc


def main(
    argv: Sequence[str] | None = None,
    *,
    runner: CommandRunner | None = None,
) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)

    if args.command == "packet":
        try:
            lean_source = _load_text_file(args.lean_file, label="Lean file")
            source_statement = _resolve_source_statement(
                args.source, args.source_file, required=False
            )
            spec = extract_blind_spec(
                lean_source,
                path_label=args.lean_file.as_posix(),
                strip_comments=not args.keep_comments,
            )
        except ValueError as exc:
            print(f"Error: {exc}", file=sys.stderr)
            return 2

        if args.format == "json":
            print(json.dumps(build_packet_dict(spec, source_statement=source_statement), indent=2))
        else:
            print(format_packet_markdown(spec, source_statement=source_statement))
        return 0

    if args.command == "verify":
        try:
            lean_source = _load_text_file(args.lean, label="Lean file")
            raw_json = _load_text_file(args.verdict_json, label="verdict JSON file")
            source_statement = _resolve_source_statement(
                args.source, args.source_file, required=False
            )
            try:
                payload = json.loads(raw_json)
            except json.JSONDecodeError as exc:
                raise ValueError(f"Invalid JSON in {args.verdict_json}: {exc}") from exc
            if not isinstance(payload, dict):
                raise ValueError(f"Saved verdict in {args.verdict_json} must be a JSON object.")
            verdict = verify_verdict_payload(
                payload,
                lean_source=lean_source,
                path_label=args.lean.as_posix(),
                keep_comments=args.keep_comments,
            )
        except ValueError as exc:
            print(f"Error: {exc}", file=sys.stderr)
            return 2

        rendered_source = source_statement or ""
        if args.format == "json":
            print(json.dumps(verdict_to_dict(verdict), indent=2))
        else:
            print(format_verdict_markdown(verdict, source_statement=rendered_source))
        return _verdict_exit_code(verdict.status)

    if args.command == "run":
        try:
            lean_source = _load_text_file(args.lean_file, label="Lean file")
            source_statement = _resolve_source_statement(
                args.source, args.source_file, required=True
            )
            if source_statement is None:
                raise ValueError("Source statement is required.")
            spec = extract_blind_spec(
                lean_source,
                path_label=args.lean_file.as_posix(),
                strip_comments=not args.keep_comments,
            )
            if args.translator == args.referee:
                print(
                    f"Warning: translator and referee both use {args.translator!r} "
                    "(cross_vendor=false).",
                    file=sys.stderr,
                )
            verdict = run_audit(
                spec,
                source_statement,
                translator=args.translator,
                referee=args.referee,
                timeout=args.timeout,
                runner=runner,
            )
            json_payload = verdict_to_dict(verdict)
            json_payload["path"] = spec.path
            json_payload["stripped_comments"] = spec.stripped_comments
            json_text = json.dumps(json_payload, indent=2)
            md_text = format_verdict_markdown(verdict, source_statement=source_statement)
            if args.write_json is not None:
                _write_artifact(args.write_json, json_text + "\n")
            if args.write_markdown is not None:
                _write_artifact(args.write_markdown, md_text + "\n")
        except (ValueError, VendorRunError) as exc:
            print(f"Error: {exc}", file=sys.stderr)
            return 2

        if args.format == "json":
            print(json_text)
        else:
            print(md_text)
        return _verdict_exit_code(verdict.status)

    return 2


if __name__ == "__main__":
    raise SystemExit(main())
