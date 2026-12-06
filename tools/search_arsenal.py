#!/usr/bin/env python3
"""Index and search reusable Truth Mines Lean 4 libraries, verifiers, and PaperLib checkouts.

Indexes three surfaces with conservative axiom hygiene:
- `TruthMines/**/*.lean`: module entries and public declarations
- `experiments/**/{verify,independent,check}*.py` (excluding `test_*.py`): verifier scripts
- Optional `--paperlib PATH`: external `formal-papers` (`PaperLib/`) Lean files

Items from any Lean file (or declaration attribute) containing `@[megatheorem]`,
`@[megatheorem_corollary]`, raw `axiom` declarations, bare `sorry`, or `native_decide`
are marked `axiom_clean=False` and excluded from search, catalog, and tags by default
unless `--include-axiomatic` is passed.

Usage:
    python3 tools/search_arsenal.py search nullstellensatz
    python3 tools/search_arsenal.py search --tag sdp-flag-algebra --kind lean-decl
    python3 tools/search_arsenal.py catalog --format markdown
    python3 tools/search_arsenal.py tags
"""
from __future__ import annotations

import argparse
import ast
import collections
import dataclasses
import io
import json
import multiprocessing
import os
import re
import sys
import threading
import tokenize
from collections.abc import Collection, Sequence
from pathlib import Path
from typing import Literal

ItemSource = Literal["truth-mines", "paper-lib"]
ItemKind = Literal["lean-decl", "lean-module", "verifier"]
DeclKind = Literal[
    "theorem",
    "lemma",
    "def",
    "abbrev",
    "structure",
    "inductive",
    "class",
    "instance",
]

VALID_ITEM_SOURCES: tuple[ItemSource, ...] = ("truth-mines", "paper-lib")
VALID_ITEM_KINDS: tuple[ItemKind, ...] = ("lean-decl", "lean-module", "verifier")
VALID_DECL_KINDS: tuple[DeclKind, ...] = (
    "theorem",
    "lemma",
    "def",
    "abbrev",
    "structure",
    "inductive",
    "class",
    "instance",
)
_DECL_KIND_MAP: dict[str, DeclKind] = {kind: kind for kind in VALID_DECL_KINDS}
_LEADING_TRIVIA_TOKENS: frozenset[int] = frozenset(
    {tokenize.ENCODING, tokenize.NL, tokenize.NEWLINE, tokenize.COMMENT}
)
_STATEMENT_TERMINATOR_TOKENS: frozenset[int] = frozenset(
    {tokenize.NEWLINE, tokenize.NL, tokenize.COMMENT, tokenize.ENDMARKER}
)

_SCORE_EXACT_NAME = 1000.0
_SCORE_EXACT_BASENAME = 400.0
_SCORE_NAME_MATCH = 150.0
_SCORE_PACKAGE_MATCH = 120.0
_SCORE_EXACT_TAG = 60.0
_SCORE_TAG_MATCH = 45.0
_SCORE_SIGNATURE_MATCH = 20.0
_SCORE_SUMMARY_MATCH = 8.0
_BONUS_FULL_QUERY_EXACT_NAME = 10000.0
_BONUS_FULL_QUERY_EXACT_BASENAME = 4000.0

SKIPPED_DIR_NAMES: frozenset[str] = frozenset(
    {".git", ".lake", ".venv", "__pycache__", "node_modules"}
)
VERIFIER_PREFIXES: tuple[str, ...] = ("verify", "independent", "check")
MAX_SIGNATURE_CHARS = 220
MAX_SUMMARY_CHARS = 240
DEFAULT_SEARCH_LIMIT = 25


@dataclasses.dataclass(frozen=True)
class ArsenalItem:
    source: ItemSource
    kind: ItemKind
    package: str
    name: str
    decl_kind: DeclKind | None
    signature: str
    path: str
    line: int
    tags: tuple[str, ...]
    summary: str
    axiom_clean: bool
    axiom_flags: tuple[str, ...]


@dataclasses.dataclass(frozen=True)
class ArsenalIndex:
    items: tuple[ArsenalItem, ...]
    lean_files: int
    verifier_files: int
    paperlib_files: int


@dataclasses.dataclass(frozen=True)
class SearchHit:
    item: ArsenalItem
    score: float
    matched_terms: tuple[str, ...]


@dataclasses.dataclass(frozen=True)
class PackageCatalogEntry:
    source: ItemSource
    package: str
    lean_modules: int
    theorems: int
    definitions: int
    verifiers: int
    axiomatic_items: int
    tags: tuple[str, ...]
    highlights: tuple[str, ...]


@dataclasses.dataclass(frozen=True)
class TagCount:
    tag: str
    total: int
    lean_decls: int
    lean_modules: int
    verifiers: int


@dataclasses.dataclass(frozen=True)
class _DocComment:
    start_offset: int
    end_offset: int
    start_line: int
    end_line: int
    body: str


@dataclasses.dataclass(frozen=True)
class _ScannedLean:
    stripped: str
    module_docs: tuple[str, ...]
    doc_comments: tuple[_DocComment, ...]


@dataclasses.dataclass(frozen=True)
class _RawLeanDecl:
    line: int
    char_start: int
    char_end: int
    kind: DeclKind
    name: str
    is_private: bool
    mods_text: str


TECHNIQUE_TAG_RULES: tuple[tuple[str, re.Pattern[str]], ...] = (
    (
        "decide-kernel",
        re.compile(
            r"\bdecide\s*\+kernel\b"
            r"|\bby\s+decide\b"
            r"|\bCertEngine\b"
            r"|\bkernel[- ]verif(?:ied|ication)\b"
            r"|\bpure[- ]kernel\b",
            re.I | re.ASCII,
        ),
    ),
    (
        "nullstellensatz",
        re.compile(
            r"\bnullstellensatz\b|\balon[\s\-\u2013]+tarsi\b",
            re.I | re.ASCII,
        ),
    ),
    (
        "convex-hull",
        re.compile(
            r"\bconvex(?:ity)?\b|\bpolytop(?:e|es|al|ality)\b|\bconvex[- ]hull\b"
            r"|\btverberg\b|\bradon\b|\bhelly\b|\bcaratheodory\b|\bcarathéodory\b"
            r"|\btriangulat(?:ion|ions|ed)\b|\bsimplicial\b",
            re.I | re.ASCII,
        ),
    ),
    (
        "interval-arithmetic",
        re.compile(
            r"\binterval[- ]arithmetic\b|\baffine[- ]arithmetic\b|\bfixed[- ]point\b"
            r"|\bball[- ]arithmetic\b|\binterval\s+enclosure\b|\bflint\b|\barb\b",
            re.I | re.ASCII,
        ),
    ),
    (
        "sdp-flag-algebra",
        re.compile(
            r"\bsdp\b|\bsemidefinite\b|\bflag[- ]algebra\b|\bsum[- ]of[- ]squares\b"
            r"|\bgram[- ]matrix\b|\bpositive[- ]semidefinite\b|\bpsd\b"
            r"|\bkronecker\s+(?:sdp|psd)\b|\bKroneckerSDP\b",
            re.I | re.ASCII,
        ),
    ),
    (
        "oriented-matroid",
        re.compile(
            r"\boriented[- ]matroid\b|\bchirotope\b|\brealization[- ]space\b"
            r"|\bsign[- ]vector\b|\bplucker\b|\bplücker\b|\bgrassmann\b",
            re.I | re.ASCII,
        ),
    ),
    (
        "p-adic",
        re.compile(
            r"\bp[- ]adic\b|\bpadic\b|\bpadicVal\w*\b|\bp_adic\b|\bhensel\b",
            re.I | re.ASCII,
        ),
    ),
    (
        "graph-theory",
        re.compile(
            r"\bSimpleGraph\b|\bgraph\b|\bchromatic\b|\bchoosab(?:le|ility)\b"
            r"|\bpaintab(?:le|ility)\b|\bbipartite\b|\beulerian\b|\bhamilton(?:ian)?\b"
            r"|\bturan\b|\bturán\b|\bclique\b|\badjacency\b|\bline[- ]graph\b"
            r"|\bcycle[- ]decomposition\b|\bweak[- ]saturation\b",
            re.I | re.ASCII,
        ),
    ),
    (
        "game-strategy",
        re.compile(
            r"\bstrateg(?:y|ies)\b|\brendezvous\b|\bevasiveness\b|\bminimax\b"
            r"|\badversar(?:y|ial)\b|\bpaint(?:ing)?[- ]game\b|\bstopping[- ]rule\b"
            r"|\bPureStrategy\b|\bMixedStrategy\b",
            re.I | re.ASCII,
        ),
    ),
    (
        "spectral",
        re.compile(
            r"\bspectral\b|\beigenvalue\w*\b|\beigenvector\w*\b|\blaplacian\b"
            r"|\bfourier\b|\brayleigh\b|\bhadamard\b|\bbutson\b|\btrace[- ]norm\b"
            r"|\bsingular[- ]value\b|\bnumerical[- ]range\b",
            re.I | re.ASCII,
        ),
    ),
    (
        "exact-rational",
        re.compile(
            r"\bFraction\b|\bRat\b|ℚ"
            r"|\bexact[- ]rational\b|\brational[- ]certificate\b|\bdyadic\b",
            re.ASCII,
        ),
    ),
    (
        "polynomial",
        re.compile(
            r"\bMvPolynomial\b|\bPolynomial\b|\bpolynomial\w*\b|\bbernstein\b"
            r"|\bgrobner\b|\bgröbner\b|\bresultant\b|\bdiscriminant\b|\bmonomial\w*\b"
            r"|\bcyclotomic\b|\bvandermonde\b",
            re.I | re.ASCII,
        ),
    ),
    (
        "number-theory",
        re.compile(
            r"\bnumber[- ]theory\b|\bdivisor\w*\b|\bdiophantine\b|\bcoprime\b"
            r"|\btotient\b|\brado\b|\blegendre\b|\bdirichlet\b|\bprime[- ]ideal\b"
            r"|\bsylow\b|\barithmetic[- ]progression\b|\bmodular\b",
            re.I | re.ASCII,
        ),
    ),
    (
        "geometry",
        re.compile(
            r"\bgeometr(?:y|ic)\b|\bpolygon\w*\b|\bquadrilateral\b|\bspherical\b"
            r"|\bpacking\b|\bcovering\b|\bopaque[- ]set\b|\bbilliard\w*\b"
            r"|\beuclidean\b|\bhyperplane\w*\b|\bcircumscribed\b|\bball[- ]covering\b"
            r"|\bdisk[- ]covering\b",
            re.I | re.ASCII,
        ),
    ),
    (
        "probability",
        re.compile(
            r"\bprobabilit(?:y|ies|istic)\b|\bMeasureTheory\b|\bProbabilityTheory\b"
            r"|\bstochastic\b|\bpercolation\b|\bmarkov(?:ian)?\b|\bdistribution\w*\b"
            r"|\bgaussian\b|\bmartingale\b|\bexpectation\b|\bvoting\b",
            re.I | re.ASCII,
        ),
    ),
    (
        "combinatorics",
        re.compile(
            r"\bcombinator(?:ics|ial)\b|\bpartition\w*\b|\bpermutation\w*\b"
            r"|\blatin[- ]square\b|\bramsey\b|\bsunflower\b|\bcatalan\b"
            r"|\bposet\b|\bhypercube\b|\btiling\b|\btransversal\w*\b|\bmatroid\b",
            re.I | re.ASCII,
        ),
    ),
)

AXIOM_FLAG_RULES: tuple[tuple[str, str, re.Pattern[str]], ...] = (
    ("@[megatheorem]", "megatheorem", re.compile(r"@\[[^\]]*\bmegatheorem\b[^\]]*\]")),
    (
        "@[megatheorem_corollary]",
        "megatheorem_corollary",
        re.compile(r"@\[[^\]]*\bmegatheorem_corollary\b[^\]]*\]"),
    ),
    (
        "axiom",
        "axiom",
        re.compile(
            r"(?m)^[ \t]*(?:@\[[^\]]*\][ \t]*)*"
            r"(?:(?:private|protected|public|noncomputable|unsafe|local|scoped)[ \t]+)*"
            r"axiom\b"
        ),
    ),
    ("sorry", "sorry", re.compile(r"(?<![A-Za-z0-9_.'])sorry(?![A-Za-z0-9_'])")),
    ("native_decide", "native_decide", re.compile(r"(?<![A-Za-z0-9_'])native_decide(?![A-Za-z0-9_'])")),
)

_WORD_SCAN_ASCII_RE = re.compile(r"[a-z_][a-z0-9_]*", re.ASCII)
_WORD_SCAN_UNICODE_RE = re.compile(r"[a-z_éáüö][a-z0-9_éáüö]*|ℚ")
_EXACT_WORD_BRANCH_RE = re.compile(r"^\\b([A-Za-z_éáüö][A-Za-z0-9_éáüö]*)\\b$")
_FINITE_ALT_WORD_RE = re.compile(
    r"^\\b([A-Za-z_éáüö][A-Za-z0-9_éáüö]*)\(\?:([A-Za-z0-9_|]+)\)(\?)?\\b$"
)
_PHRASE_WORDS_RE = re.compile(
    r"^\\b([A-Za-z_éáüö][A-Za-z0-9_éáüö]*)(?:\\s\+|\[- \]|\[\\s\\-\\u2013\]\+)([A-Za-z_éáüö][A-Za-z0-9_éáüö]*)\\b$"
)
_ANCHOR_STRIP_RE = re.compile(r"\(\?[^)]*\)|\[[^\]]*\]|\([^)]*\)|\\[A-Za-z]|[*+?]")


@dataclasses.dataclass(frozen=True)
class _CompiledTagMatcher:
    tag: str
    case_insensitive: bool
    exact_words_ci: frozenset[str]
    exact_words_cs: tuple[tuple[str, re.Pattern[str]], ...]
    complex_branches: tuple[tuple[tuple[str, ...], tuple[str, ...], re.Pattern[str]], ...]


def _split_top_level_branches(pattern_str: str) -> list[str]:
    branches: list[str] = []
    depth = 0
    cur: list[str] = []
    i = 0
    n = len(pattern_str)
    while i < n:
        ch = pattern_str[i]
        if ch == "\\" and i + 1 < n:
            cur.append(pattern_str[i : i + 2])
            i += 2
            continue
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
        elif ch == "|" and depth == 0:
            branches.append("".join(cur))
            cur = []
            i += 1
            continue
        cur.append(ch)
        i += 1
    branches.append("".join(cur))
    return branches


def _compile_tag_matchers(
    rules: Sequence[tuple[str, re.Pattern[str]]],
) -> tuple[_CompiledTagMatcher, ...]:
    compiled: list[_CompiledTagMatcher] = []
    for tag, pattern in rules:
        ci = bool(pattern.flags & re.I)
        exact_words_ci: set[str] = set()
        exact_words_cs: list[tuple[str, re.Pattern[str]]] = []
        complex_branches: list[tuple[tuple[str, ...], tuple[str, ...], re.Pattern[str]]] = []
        for branch in _split_top_level_branches(pattern.pattern):
            exact_match = _EXACT_WORD_BRANCH_RE.match(branch)
            if exact_match:
                word = exact_match.group(1)
                if ci:
                    exact_words_ci.add(word.lower())
                else:
                    exact_words_cs.append((word, re.compile(branch, re.ASCII)))
                continue
            if branch == "ℚ":
                exact_words_ci.add("ℚ")
                continue
            finite_match = _FINITE_ALT_WORD_RE.match(branch)
            if finite_match and ci:
                stem = finite_match.group(1).lower()
                suffixes = finite_match.group(2).lower().split("|")
                if finite_match.group(3) == "?":
                    exact_words_ci.add(stem)
                for suf in suffixes:
                    exact_words_ci.add(stem + suf)
                continue
            phrase_match = _PHRASE_WORDS_RE.match(branch)
            req_words: tuple[str, ...] = ()
            if phrase_match:
                w1, w2 = phrase_match.group(1), phrase_match.group(2)
                req_words = (w1.lower(), w2.lower())
            stripped_branch = _ANCHOR_STRIP_RE.sub(" ", branch)
            anchors = [
                tok.lower() if ci else tok
                for raw_tok in stripped_branch.split()
                if (tok := raw_tok.strip())
                and (len(tok) >= 2 or any(ord(ch) > 127 for ch in tok))
            ]
            anchors.sort(key=len, reverse=True)
            bp = re.compile(branch.lower() if ci else branch, re.ASCII)
            complex_branches.append((req_words, tuple(anchors), bp))
        compiled.append(
            _CompiledTagMatcher(
                tag=tag,
                case_insensitive=ci,
                exact_words_ci=frozenset(exact_words_ci),
                exact_words_cs=tuple(exact_words_cs),
                complex_branches=tuple(complex_branches),
            )
        )
    return tuple(compiled)


_COMPILED_TAG_MATCHERS: tuple[_CompiledTagMatcher, ...] = _compile_tag_matchers(
    TECHNIQUE_TAG_RULES
)
_DECIDE_LEAN_RE = re.compile(
    r"\bdecide\s*\+kernel\b|\bby\s+decide\b|\bCertEngine\b",
    re.ASCII,
)

_LEAN_SCAN_SIMPLE_RE = re.compile(
    r'--[^\n]*|/\-|"(?:\\[\s\S]|[^"\\])*"|\'(?:\\"|")\'',
)
_LEAN_SCAN_RAW_RE = re.compile(
    r'--[^\n]*|/\-|"(?:\\[\s\S]|[^"\\])*"|\'(?:\\"|")\'|r#+"',
)
_LEAN_BLOCK_TOKEN_RE = re.compile(r"/-|-/")

_IDENT_HEAD = r"(?:«[^»]+»|(?:[^\W\d]|_)[\w'?!]*)"
_IDENT_SEG = r"(?:«[^»]+»|[\w'?!]+)"
_QUAL_NAME = rf"{_IDENT_HEAD}(?:\.{_IDENT_SEG})*"
_ATTR_INLINE = r"@\[[^\]]*\]"
_MOD_TOKEN = r"(?:private|protected|public|noncomputable|nonrec|unsafe|partial|local|scoped|meta)"
_DECL_MODS = rf"(?:(?:{_ATTR_INLINE}[ \t]*)|(?:{_MOD_TOKEN}[ \t]+))*"

_NAMESPACE_RE = re.compile(rf"^[ \t]*namespace[ \t]+({_QUAL_NAME})\b")
_SECTION_RE = re.compile(
    rf"^[ \t]*(?:{_ATTR_INLINE}[ \t]*)*(?:(?:public|noncomputable)[ \t]+)*section(?:[ \t]+({_QUAL_NAME}))?\b"
)
_MUTUAL_RE = re.compile(r"^[ \t]*mutual\b")
_END_RE = re.compile(rf"^[ \t]*end(?:[ \t]+({_QUAL_NAME}))?[ \t]*$")
_DECL_LINE_RE = re.compile(
    rf"^[ \t]*(?P<mods>{_DECL_MODS})"
    rf"(?:"
    rf"(?P<kind>theorem|lemma|def|abbrev|structure|inductive)\b[ \t]+(?P<name>{_QUAL_NAME})"
    rf"|(?P<cls_kind>class)\b(?:[ \t]+inductive\b)?[ \t]+(?P<cls_name>{_QUAL_NAME})"
    rf"|(?P<inst_kind>instance)\b(?:[ \t]+\(priority[ \t]*:=[^)]*\))?(?:[ \t]+(?P<inst_name>{_QUAL_NAME}))?(?:\.\{{[^}}]*\}})?(?=[ \t]*[:(\[{{]|$)"
    rf")"
)
_SCOPE_FIRST_WORDS: frozenset[str] = frozenset({"namespace", "section", "mutual", "end"})
_DECL_FIRST_WORDS: frozenset[str] = frozenset(
    {
        "theorem",
        "lemma",
        "def",
        "abbrev",
        "structure",
        "inductive",
        "class",
        "instance",
        "private",
        "protected",
        "public",
        "noncomputable",
        "nonrec",
        "unsafe",
        "partial",
        "local",
        "scoped",
        "meta",
    }
)
_BOUNDARY_ONLY_FIRST_WORDS: frozenset[str] = frozenset(
    {
        "axiom",
        "opaque",
        "example",
        "variable",
        "open",
        "universe",
        "attribute",
        "set_option",
        "export",
        "macro",
        "syntax",
        "elab",
    }
)
_ALL_LEAD_FIRST_WORDS: frozenset[str] = (
    _SCOPE_FIRST_WORDS | _DECL_FIRST_WORDS | _BOUNDARY_ONLY_FIRST_WORDS
)

_LEADING_ATTRS_RE = re.compile(r"^(?:@\[[^\]]*\]\s*)+")
_PRIVATE_MOD_RE = re.compile(r"(?:^|\s)private\b")
_ONLY_WHITESPACE_AND_ATTRS_RE = re.compile(r"^(?:\s|@\[[^\]]*\])*$")
_MD_HEADING_PREFIX_RE = re.compile(r"^#+\s*")
_PY_TOP_DEF_RE = re.compile(r"^(?:async[ \t]+)?def[ \t]+([A-Za-z_][A-Za-z0-9_]*)[ \t]*\(", re.M)

_CAMEL_BOUNDARY_RE = re.compile(r"(?<=[a-z0-9])(?=[A-Z])|(?<=[A-Z])(?=[A-Z][a-z])")
_ALNUM_TOKEN_RE = re.compile(r"[a-z0-9]+", re.I)
_QUERY_SPLIT_RE = re.compile(r'[\s,;:\(\)\[\]\{\}"`]+')
_NON_ALNUM_RE = re.compile(r"[^a-z0-9]+")


def _truncate(text: str, max_chars: int) -> str:
    clean = " ".join(text.split())
    if len(clean) <= max_chars:
        return clean
    return clean[: max_chars - 3].rstrip() + "..."


def _clean_doc_summary(raw: str, max_chars: int = MAX_SUMMARY_CHARS) -> str:
    lines = [line.strip() for line in raw.strip().splitlines()]
    paragraphs: list[str] = []
    current: list[str] = []
    for line in lines:
        if not line:
            if current:
                paragraphs.append(" ".join(current))
                current = []
            continue
        cleaned = _MD_HEADING_PREFIX_RE.sub("", line).strip()
        if cleaned:
            current.append(cleaned)
    if current:
        paragraphs.append(" ".join(current))
    if not paragraphs:
        return ""
    if len(paragraphs) >= 2 and len(paragraphs[0]) < 90:
        combined = f"{paragraphs[0]} — {paragraphs[1]}"
        return _truncate(combined, max_chars)
    return _truncate(paragraphs[0], max_chars)


def _readme_first_line(readme_path: Path) -> str:
    if not readme_path.is_file():
        return ""
    try:
        text = readme_path.read_text(encoding="utf-8", errors="replace")
    except OSError:
        return ""
    for line in text.splitlines():
        stripped = line.strip()
        if not stripped or stripped.startswith("<!--") or stripped.startswith("[!["):
            continue
        cleaned = _MD_HEADING_PREFIX_RE.sub("", stripped).strip()
        if cleaned:
            return _truncate(cleaned, MAX_SUMMARY_CHARS)
    return ""


def _scan_lean_source(text: str) -> _ScannedLean:
    rx = _LEAN_SCAN_RAW_RE if "r#" in text else _LEAN_SCAN_SIMPLE_RE
    out: list[str] = []
    module_docs: list[str] = []
    doc_comments: list[_DocComment] = []

    pos = 0
    stripped_len = 0
    n = len(text)
    line_cursor_pos = 0
    line_cursor_num = 1

    def line_at(offset: int) -> int:
        nonlocal line_cursor_pos, line_cursor_num
        if offset > line_cursor_pos:
            line_cursor_num += text.count("\n", line_cursor_pos, offset)
            line_cursor_pos = offset
        return line_cursor_num

    def append_chunk(piece: str) -> None:
        nonlocal stripped_len
        out.append(piece)
        stripped_len += len(piece)

    for match in rx.finditer(text):
        start, end = match.span()
        if start < pos:
            continue
        if start > pos:
            append_chunk(text[pos:start])

        tok = match.group(0)
        if tok.startswith("--"):
            append_chunk(" ")
            pos = end
            continue

        if tok == "/-":
            start_line = line_at(start)
            depth = 1
            cur = end
            while depth > 0:
                bmatch = _LEAN_BLOCK_TOKEN_RE.search(text, cur)
                if bmatch is None:
                    cur = n
                    break
                depth += 1 if bmatch.group(0) == "/-" else -1
                cur = bmatch.end()
            end_line = line_at(cur)
            nl_count = end_line - start_line
            replacement = " " if nl_count == 0 else (" " + ("\n" * nl_count) + " ")
            doc_start_in_stripped = stripped_len
            append_chunk(replacement)
            closed = depth == 0 and cur - start >= 4
            if closed and cur - start >= 5:
                marker = text[end]
                body = text[end + 1 : cur - 2]
                if marker == "!":
                    module_docs.append(body)
                elif marker == "-":
                    doc_comments.append(
                        _DocComment(
                            start_offset=doc_start_in_stripped,
                            end_offset=stripped_len,
                            start_line=start_line,
                            end_line=end_line,
                            body=body,
                        )
                    )
            pos = cur
            continue

        if tok.startswith("r#"):
            if start > 0 and (text[start - 1].isalnum() or text[start - 1] == "_"):
                append_chunk(text[start : end - 1])
                pos = end - 1
                continue
            hashes = len(tok) - 2
            closer = '"' + ("#" * hashes)
            cidx = text.find(closer, end)
            cur = n if cidx == -1 else cidx + len(closer)
            nl_count = text.count("\n", start, cur)
            append_chunk(" " if nl_count == 0 else (" " + ("\n" * nl_count) + " "))
            pos = cur
            continue

        nl_count = tok.count("\n")
        append_chunk(" " if nl_count == 0 else (" " + ("\n" * nl_count) + " "))
        pos = end

    if pos < n:
        append_chunk(text[pos:])

    return _ScannedLean(
        stripped="".join(out),
        module_docs=tuple(module_docs),
        doc_comments=tuple(doc_comments),
    )


def detect_axiom_flags(stripped_text: str) -> tuple[str, ...]:
    """Return all axiom-hygiene flags matched in comment-stripped Lean text."""
    return tuple(
        flag
        for flag, quick_needle, pattern in AXIOM_FLAG_RULES
        if quick_needle in stripped_text and pattern.search(stripped_text)
    )


def _matcher_hits(
    matcher: _CompiledTagMatcher,
    text: str,
    low: str,
    words_ci: frozenset[str],
) -> bool:
    if matcher.exact_words_ci and not matcher.exact_words_ci.isdisjoint(words_ci):
        return True
    for exact_word, exact_pat in matcher.exact_words_cs:
        if exact_word.lower() in words_ci and exact_word in text and exact_pat.search(text):
            return True
    target = low if matcher.case_insensitive else text
    for req_words, anchors, bp in matcher.complex_branches:
        if req_words and not all(w in words_ci for w in req_words):
            continue
        if anchors and not all(a in target for a in anchors):
            continue
        if bp.search(target):
            return True
    return False


def infer_technique_tags(
    *texts: str,
    candidate_tags: Collection[str] | None = None,
) -> tuple[str, ...]:
    """Infer deterministic technique tags from text using `TECHNIQUE_TAG_RULES`."""
    haystack = "\n".join(part for part in texts if part)
    if not haystack:
        return ()
    if candidate_tags is not None and not candidate_tags:
        return ()
    low = haystack.lower()
    word_re = _WORD_SCAN_ASCII_RE if low.isascii() else _WORD_SCAN_UNICODE_RE
    words_ci = frozenset(word_re.findall(low))
    matched: list[str] = []
    for matcher in _COMPILED_TAG_MATCHERS:
        if candidate_tags is not None and matcher.tag not in candidate_tags:
            continue
        if _matcher_hits(matcher, haystack, low, words_ci):
            matched.append(matcher.tag)
    return tuple(matched)


def _has_decide_kernel_proof(stripped_text: str) -> bool:
    if "decide" not in stripped_text and "CertEngine" not in stripped_text:
        return False
    return _DECIDE_LEAN_RE.search(stripped_text) is not None


def _extract_leading_imports(stripped: str) -> str:
    imports: list[str] = []
    pos = 0
    n = len(stripped)
    while pos < n:
        nl = stripped.find("\n", pos)
        if nl == -1:
            line = stripped[pos:]
            pos = n
        else:
            line = stripped[pos:nl]
            pos = nl + 1
        ls = line.strip()
        if not ls:
            continue
        if ls.startswith("import "):
            imports.append(ls)
            continue
        if ls.startswith("module") or ls.startswith("prelude"):
            continue
        break
    return "\n".join(imports)


def _split_lean_name(name: str) -> list[str]:
    return re.findall(r"«[^»]+»|[^.]+", name)


def _update_scope_stack(
    stack: list[tuple[str, list[str]]],
    line: str,
) -> bool:
    ns_match = _NAMESPACE_RE.match(line)
    if ns_match:
        stack.append(("namespace", _split_lean_name(ns_match.group(1))))
        return True

    sec_match = _SECTION_RE.match(line)
    if sec_match:
        segs = _split_lean_name(sec_match.group(1)) if sec_match.group(1) else []
        stack.append(("section", segs))
        return True

    if _MUTUAL_RE.match(line):
        stack.append(("mutual", []))
        return True

    end_match = _END_RE.match(line)
    if end_match:
        target = end_match.group(1)
        if not stack:
            return True
        if not target:
            stack.pop()
            return True
        target_segs = _split_lean_name(target)
        remaining = list(target_segs)
        while stack and remaining:
            kind, segs = stack[-1]
            if not segs:
                stack.pop()
                continue
            if len(segs) <= len(remaining) and remaining[-len(segs) :] == segs:
                stack.pop()
                remaining = remaining[: len(remaining) - len(segs)]
            elif len(segs) > len(remaining) and segs[-len(remaining) :] == remaining:
                stack[-1] = (kind, segs[: len(segs) - len(remaining)])
                remaining = []
            else:
                break
        return True

    return False


def _active_namespace_prefix(stack: Sequence[tuple[str, list[str]]]) -> list[str]:
    prefix: list[str] = []
    for kind, segs in stack:
        if kind == "namespace":
            prefix.extend(segs)
    return prefix


def _qualify_name(prefix: Sequence[str], raw_name: str) -> str:
    if raw_name.startswith("_root_."):
        return raw_name[len("_root_.") :]
    if not prefix:
        return raw_name
    return ".".join([*prefix, raw_name])


_SIG_TOKEN_RE = re.compile(
    r"[()\[\]{}⟨⟩]|:=|\n[ \t]*\|(?![|=])|\b(?:where|by)\b",
    re.ASCII,
)
_BRACKET_DELTA: dict[str, tuple[int, int]] = {
    "(": (0, 1),
    ")": (0, -1),
    "[": (1, 1),
    "]": (1, -1),
    "{": (2, 1),
    "}": (2, -1),
    "⟨": (3, 1),
    "⟩": (3, -1),
}


def _try_balanced_assign_signature(window: str) -> str | None:
    eq = window.find(":=")
    if eq == -1:
        return None
    head = window[:eq]
    if (
        head.count("(") == head.count(")")
        and head.count("[") == head.count("]")
        and head.count("{") == head.count("}")
        and "⟨" not in head
        and "where" not in head
        and " by" not in head
        and "\n|" not in head
        and "\n  |" not in head
        and "\n\t|" not in head
    ):
        raw_sig = head.lstrip()
        if raw_sig.startswith("@["):
            raw_sig = _LEADING_ATTRS_RE.sub("", raw_sig)
        return _truncate(raw_sig, MAX_SIGNATURE_CHARS)
    return None


def _extract_lean_signature(stripped: str, char_start: int, max_end: int) -> str:
    window = stripped[char_start : min(max_end, char_start + 1200)]

    fast_sig = _try_balanced_assign_signature(window)
    if fast_sig is not None:
        return fast_sig

    depths = [0, 0, 0, 0]
    cut = len(window)

    for match in _SIG_TOKEN_RE.finditer(window):
        tok = match.group(0)
        delta = _BRACKET_DELTA.get(tok)
        if delta is not None:
            idx, change = delta
            depths[idx] = max(0, depths[idx] + change)
            continue
        if depths[0] == 0 and depths[1] == 0 and depths[2] == 0 and depths[3] == 0:
            cut = match.start()
            break

    raw_sig = window[:cut].lstrip()
    if raw_sig.startswith("@["):
        raw_sig = _LEADING_ATTRS_RE.sub("", raw_sig)
    return _truncate(raw_sig, MAX_SIGNATURE_CHARS)


def _is_private_signature(signature: str) -> bool:
    return bool(_PRIVATE_MOD_RE.match(signature.lstrip()))


_LEAD_KEYWORD_ALT = (
    r"@\[|#|(?:"
    r"theorem|lemma|def|abbrev|structure|inductive|class|instance|"
    r"private|protected|public|noncomputable|nonrec|unsafe|partial|local|scoped|meta|"
    r"namespace|section|end|"
    r"axiom|opaque|example|mutual|variable|open|universe|attribute|set_option|export|macro|syntax|elab"
    r")\b"
)
_LEAD_COL0_RE = re.compile(rf"(?m)^(?:{_LEAD_KEYWORD_ALT})[^\n]*", re.ASCII)
_LEAD_ANY_INDENT_RE = re.compile(rf"(?m)^[ \t]*(?:{_LEAD_KEYWORD_ALT})[^\n]*", re.ASCII)
_INDENTED_DECL_PROBE_RE = re.compile(
    r"\n[ \t]+(?:theorem|lemma|def|abbrev|structure|inductive|class|instance|"
    r"private|protected|public|noncomputable|namespace)\b",
    re.ASCII,
)


def _extract_lean_declarations(
    stripped: str,
) -> tuple[list[_RawLeanDecl], list[int]]:
    decls: list[_RawLeanDecl] = []
    boundaries: list[int] = []
    scope_stack: list[tuple[str, list[str]]] = []

    use_indented = _INDENTED_DECL_PROBE_RE.search(stripped) is not None
    lead_re = _LEAD_ANY_INDENT_RE if use_indented else _LEAD_COL0_RE

    boundary_only = _BOUNDARY_ONLY_FIRST_WORDS
    scope_words = _SCOPE_FIRST_WORDS
    line_cursor_pos = 0
    line_cursor_num = 1

    for m in lead_re.finditer(stripped):
        offset = m.start()
        end_offset = m.end()
        line_no_nl = m.group(0).rstrip("\r")
        ls = line_no_nl.lstrip(" \t")
        is_col0 = len(ls) == len(line_no_nl)
        lc0 = ls[0]

        if lc0 == "#":
            if is_col0:
                boundaries.append(offset)
            continue

        is_attr = lc0 == "@"
        if is_attr:
            first = "@"
        else:
            sp = ls.find(" ")
            first = ls[:sp] if sp != -1 else ls
            if first not in _ALL_LEAD_FIRST_WORDS:
                first = re.split(r"[\s:(\[{]", first, maxsplit=1)[0]

        if first in boundary_only:
            if is_col0:
                boundaries.append(offset)
            continue

        if first in scope_words or first in ("public", "noncomputable") or is_attr:
            if _update_scope_stack(scope_stack, line_no_nl):
                if is_col0:
                    boundaries.append(offset)
                continue

        match = _DECL_LINE_RE.match(line_no_nl)
        if match is not None:
            if offset > line_cursor_pos:
                line_cursor_num += stripped.count("\n", line_cursor_pos, offset)
                line_cursor_pos = offset
            lineno = line_cursor_num
            if is_col0:
                boundaries.append(offset)
            mods = match.group("mods") or ""
            raw_kind = match.group("kind") or match.group("cls_kind") or match.group("inst_kind")
            raw_name = match.group("name") or match.group("cls_name") or match.group("inst_name")
            if raw_kind == "instance" and not raw_name:
                raw_name = f"instance@L{lineno}"
            decl_kind = _DECL_KIND_MAP.get(raw_kind) if raw_kind is not None else None
            if decl_kind is None or raw_name is None:
                continue
            prefix = _active_namespace_prefix(scope_stack)
            full_name = _qualify_name(prefix, raw_name)
            is_private = bool(_PRIVATE_MOD_RE.search(mods))
            decls.append(
                _RawLeanDecl(
                    line=lineno,
                    char_start=offset,
                    char_end=end_offset,
                    kind=decl_kind,
                    name=full_name,
                    is_private=is_private,
                    mods_text=mods,
                )
            )
        elif is_col0 and is_attr:
            boundaries.append(offset)

    return decls, boundaries


def _next_boundary(boundaries: Sequence[int], pos: int, fallback: int) -> int:
    lo = 0
    hi = len(boundaries)
    while lo < hi:
        mid = (lo + hi) // 2
        if boundaries[mid] <= pos:
            lo = mid + 1
        else:
            hi = mid
    return boundaries[lo] if lo < len(boundaries) else fallback


def _match_preceding_doc(
    doc_comments: Sequence[_DocComment],
    stripped: str,
    decl_start: int,
    doc_cursor: int,
) -> tuple[str, int]:
    candidate: _DocComment | None = None
    idx = doc_cursor
    while idx < len(doc_comments) and doc_comments[idx].end_offset <= decl_start:
        candidate = doc_comments[idx]
        idx += 1
    if candidate is None:
        return "", idx
    between = stripped[candidate.end_offset : decl_start]
    if not between or between.isspace() or _ONLY_WHITESPACE_AND_ATTRS_RE.match(between):
        return _clean_doc_summary(candidate.body), idx
    return "", idx


def _lean_module_name_and_package(
    file_path: Path,
    *,
    root_for_rel: Path,
    package_base_dir: Path,
) -> tuple[str, str, str]:
    rel_path = file_path.relative_to(root_for_rel).as_posix()
    mod_name = ".".join(file_path.relative_to(root_for_rel).with_suffix("").parts)
    rel_to_pkg = file_path.relative_to(package_base_dir)
    package = rel_to_pkg.parts[0] if len(rel_to_pkg.parts) > 1 else rel_to_pkg.stem
    return rel_path, mod_name, package


def index_lean_file(
    file_path: Path,
    *,
    source: ItemSource,
    root_for_rel: Path,
    package_base_dir: Path,
    include_private: bool = False,
    readme_cache: dict[Path, str] | None = None,
) -> tuple[ArsenalItem, ...]:
    """Index one Lean 4 file into its module item and declaration items."""
    text = file_path.read_text(encoding="utf-8", errors="replace")
    scanned = _scan_lean_source(text)
    stripped = scanned.stripped
    file_flags = detect_axiom_flags(stripped)
    axiom_clean = len(file_flags) == 0

    rel_path, mod_name, package = _lean_module_name_and_package(
        file_path,
        root_for_rel=root_for_rel,
        package_base_dir=package_base_dir,
    )

    imports_block = _extract_leading_imports(stripped)
    module_doc_raw = "\n\n".join(scanned.module_docs)
    module_summary = _clean_doc_summary(scanned.module_docs[0]) if scanned.module_docs else ""
    if not module_summary:
        parent = file_path.parent
        if readme_cache is not None and parent in readme_cache:
            module_summary = readme_cache[parent]
        else:
            module_summary = _readme_first_line(parent / "README.md")
            if readme_cache is not None:
                readme_cache[parent] = module_summary

    header_tags = infer_technique_tags(
        rel_path, package, module_doc_raw, module_summary, imports_block
    )
    header_tag_set = frozenset(header_tags)

    raw_decls, boundaries = _extract_lean_declarations(stripped)
    n = len(stripped)

    decl_records: list[tuple[_RawLeanDecl, str, str, int]] = []
    public_export_names: list[str] = []
    doc_cursor = 0

    for idx, decl in enumerate(raw_decls):
        doc_summary, doc_cursor = _match_preceding_doc(
            scanned.doc_comments, stripped, decl.char_start, doc_cursor
        )
        if not decl.is_private:
            public_export_names.append(decl.name.rsplit(".", 1)[-1])
        if decl.is_private and not include_private:
            continue

        next_decl_start = raw_decls[idx + 1].char_start if idx + 1 < len(raw_decls) else n
        boundary_end = _next_boundary(boundaries, decl.char_start, n)
        sig_limit = min(next_decl_start, boundary_end)
        signature = _extract_lean_signature(stripped, decl.char_start, sig_limit)
        decl_records.append((decl, doc_summary, signature, next_decl_start))

    semantic_extras = "\n".join(
        part
        for _, doc_summary, signature, _ in decl_records
        for part in (doc_summary, signature)
        if part
    )
    extra_module_tags = infer_technique_tags(
        semantic_extras,
        candidate_tags={t for t, _ in TECHNIQUE_TAG_RULES if t not in header_tag_set},
    )
    module_tag_set = set(header_tag_set) | set(extra_module_tags)
    if "decide-kernel" not in module_tag_set and _has_decide_kernel_proof(stripped):
        module_tag_set.add("decide-kernel")
    module_tags = tuple(tag for tag, _ in TECHNIQUE_TAG_RULES if tag in module_tag_set)

    decl_candidate_tags = module_tag_set - header_tag_set
    check_decl_decide = "decide-kernel" in decl_candidate_tags
    non_decide_candidates = decl_candidate_tags - {"decide-kernel"}

    decl_items: list[ArsenalItem] = []
    for decl, doc_summary, signature, next_decl_start in decl_records:
        if not decl_candidate_tags:
            tags = header_tags
        else:
            own_set: set[str] = set()
            if non_decide_candidates:
                own_set.update(
                    infer_technique_tags(
                        decl.name,
                        doc_summary,
                        signature,
                        candidate_tags=non_decide_candidates,
                    )
                )
            if check_decl_decide:
                body_slice = stripped[decl.char_start : next_decl_start]
                if _has_decide_kernel_proof(body_slice) or _has_decide_kernel_proof(doc_summary):
                    own_set.add("decide-kernel")
            if own_set:
                combined = header_tag_set | own_set
                tags = tuple(tag for tag, _ in TECHNIQUE_TAG_RULES if tag in combined)
            else:
                tags = header_tags

        decl_summary = doc_summary or module_summary
        decl_items.append(
            ArsenalItem(
                source=source,
                kind="lean-decl",
                package=package,
                name=decl.name,
                decl_kind=decl.kind,
                signature=signature,
                path=rel_path,
                line=decl.line,
                tags=tags,
                summary=decl_summary,
                axiom_clean=axiom_clean,
                axiom_flags=file_flags,
            )
        )

    if not module_summary:
        pub_count = len(public_export_names)
        noun = "declaration" if pub_count == 1 else "declarations"
        module_summary = f"Lean module {mod_name} ({pub_count} public {noun})."

    if public_export_names:
        exports_preview = ", ".join(public_export_names[:8])
        suffix = ", ..." if len(public_export_names) > 8 else ""
        module_signature = _truncate(f"exports: {exports_preview}{suffix}", MAX_SIGNATURE_CHARS)
    else:
        module_signature = _truncate(f"module {mod_name}", MAX_SIGNATURE_CHARS)

    module_item = ArsenalItem(
        source=source,
        kind="lean-module",
        package=package,
        name=mod_name,
        decl_kind=None,
        signature=module_signature,
        path=rel_path,
        line=1,
        tags=module_tags,
        summary=module_summary,
        axiom_clean=axiom_clean,
        axiom_flags=file_flags,
    )
    return (module_item, *decl_items)


def _is_verifier_script(path: Path) -> bool:
    name = path.name
    if not name.endswith(".py") or name.startswith("test_"):
        return False
    return name.startswith(VERIFIER_PREFIXES)


def _extract_python_module_docstring(text: str) -> str:
    parts: list[str] = []
    started = False
    try:
        for tok in tokenize.generate_tokens(io.StringIO(text).readline):
            tt = tok.type
            if not started:
                if tt in _LEADING_TRIVIA_TOKENS:
                    continue
                if tt == tokenize.STRING:
                    val = ast.literal_eval(tok.string)
                    if isinstance(val, str):
                        parts.append(val)
                        started = True
                        continue
                return ""
            else:
                if tt == tokenize.STRING:
                    val = ast.literal_eval(tok.string)
                    if isinstance(val, str):
                        parts.append(val)
                        continue
                if tt in _STATEMENT_TERMINATOR_TOKENS:
                    break
                return ""
    except (tokenize.TokenError, SyntaxError, ValueError):
        return ""
    return "".join(parts)


def index_verifier_file(
    file_path: Path,
    *,
    repo_root: Path,
    experiments_dir: Path,
    readme_cache: dict[Path, str] | None = None,
) -> ArsenalItem:
    text = file_path.read_text(encoding="utf-8", errors="replace")
    rel_path = file_path.relative_to(repo_root).as_posix()
    rel_exp = file_path.relative_to(experiments_dir)
    package = rel_exp.parts[0] if len(rel_exp.parts) > 1 else rel_exp.stem
    item_name = rel_exp.as_posix()

    docstring = _extract_python_module_docstring(text)
    func_names = [
        m.group(1)
        for m in _PY_TOP_DEF_RE.finditer(text)
        if not m.group(1).startswith("_")
    ]

    summary = _clean_doc_summary(docstring)
    if not summary:
        exp_pkg_dir = experiments_dir / package
        if readme_cache is not None and exp_pkg_dir in readme_cache:
            summary = readme_cache[exp_pkg_dir]
        else:
            summary = _readme_first_line(exp_pkg_dir / "README.md")
            if readme_cache is not None:
                readme_cache[exp_pkg_dir] = summary
    if not summary:
        summary = f"Verification script {item_name}."

    if func_names:
        signature = _truncate("def " + ", ".join(func_names), MAX_SIGNATURE_CHARS)
    else:
        signature = _truncate(f"script {file_path.name}", MAX_SIGNATURE_CHARS)

    tags = infer_technique_tags(rel_path, package, docstring, text)
    return ArsenalItem(
        source="truth-mines",
        kind="verifier",
        package=package,
        name=item_name,
        decl_kind=None,
        signature=signature,
        path=rel_path,
        line=1,
        tags=tags,
        summary=summary,
        axiom_clean=True,
        axiom_flags=(),
    )


def _walk_files(base_dir: Path, suffix: str) -> list[Path]:
    if not base_dir.is_dir():
        return []
    found: list[Path] = []
    for root_str, dirnames, filenames in os.walk(base_dir):
        dirnames[:] = sorted(d for d in dirnames if d not in SKIPPED_DIR_NAMES)
        root_path = Path(root_str)
        for filename in sorted(filenames):
            if filename.endswith(suffix):
                found.append(root_path / filename)
    return found


def _index_lean_chunk(
    args: tuple[list[Path], ItemSource, Path, Path, bool],
) -> list[ArsenalItem]:
    paths, source, root_for_rel, package_base_dir, include_private = args
    readme_cache: dict[Path, str] = {}
    out: list[ArsenalItem] = []
    for path in paths:
        out.extend(
            index_lean_file(
                path,
                source=source,
                root_for_rel=root_for_rel,
                package_base_dir=package_base_dir,
                include_private=include_private,
                readme_cache=readme_cache,
            )
        )
    return out


def _index_verifier_chunk(
    args: tuple[list[Path], Path, Path],
) -> list[ArsenalItem]:
    paths, repo_root, experiments_dir = args
    readme_cache: dict[Path, str] = {}
    return [
        index_verifier_file(
            path,
            repo_root=repo_root,
            experiments_dir=experiments_dir,
            readme_cache=readme_cache,
        )
        for path in paths
    ]


def _can_use_fork_pool(total_files: int, workers: int) -> bool:
    return (
        workers > 1
        and total_files >= 64
        and os.name == "posix"
        and sys.platform != "darwin"
        and threading.active_count() == 1
    )


def build_arsenal_index(
    repo_root: Path,
    *,
    paperlib_root: Path | None = None,
    include_private: bool = False,
    workers: int | None = None,
) -> ArsenalIndex:
    """Build a complete immutable `ArsenalIndex` over Truth Mines and optional PaperLib."""
    truth_mines_dir = repo_root / "TruthMines"
    lean_paths = _walk_files(truth_mines_dir, ".lean")

    experiments_dir = repo_root / "experiments"
    verifier_paths = [p for p in _walk_files(experiments_dir, ".py") if _is_verifier_script(p)]

    paperlib_paths: list[Path] = []
    paperlib_scan_dir: Path | None = None
    if paperlib_root is not None:
        paperlib_sub = paperlib_root / "PaperLib"
        paperlib_scan_dir = paperlib_sub if paperlib_sub.is_dir() else paperlib_root
        paperlib_paths = _walk_files(paperlib_scan_dir, ".lean")

    effective_workers = min(4, os.cpu_count() or 1) if workers is None else max(1, workers)
    total_files = len(lean_paths) + len(verifier_paths) + len(paperlib_paths)

    items: list[ArsenalItem] = []
    if _can_use_fork_pool(total_files, effective_workers):
        lean_tasks: list[tuple[list[Path], ItemSource, Path, Path, bool]] = []
        if lean_paths:
            for i in range(effective_workers):
                chunk = lean_paths[i::effective_workers]
                if chunk:
                    lean_tasks.append(
                        (chunk, "truth-mines", repo_root, truth_mines_dir, include_private)
                    )
        if paperlib_paths and paperlib_root is not None and paperlib_scan_dir is not None:
            for i in range(effective_workers):
                chunk = paperlib_paths[i::effective_workers]
                if chunk:
                    lean_tasks.append(
                        (chunk, "paper-lib", paperlib_root, paperlib_scan_dir, include_private)
                    )
        verifier_tasks: list[tuple[list[Path], Path, Path]] = []
        if verifier_paths:
            for i in range(effective_workers):
                chunk = verifier_paths[i::effective_workers]
                if chunk:
                    verifier_tasks.append((chunk, repo_root, experiments_dir))

        ctx = multiprocessing.get_context("fork")
        with ctx.Pool(effective_workers) as pool:
            lean_async = pool.map_async(_index_lean_chunk, lean_tasks) if lean_tasks else None
            ver_async = (
                pool.map_async(_index_verifier_chunk, verifier_tasks) if verifier_tasks else None
            )
            if lean_async is not None:
                for sub in lean_async.get():
                    items.extend(sub)
            if ver_async is not None:
                for sub in ver_async.get():
                    items.extend(sub)
    else:
        readme_cache: dict[Path, str] = {}
        for lean_path in lean_paths:
            items.extend(
                index_lean_file(
                    lean_path,
                    source="truth-mines",
                    root_for_rel=repo_root,
                    package_base_dir=truth_mines_dir,
                    include_private=include_private,
                    readme_cache=readme_cache,
                )
            )
        for verifier_path in verifier_paths:
            items.append(
                index_verifier_file(
                    verifier_path,
                    repo_root=repo_root,
                    experiments_dir=experiments_dir,
                    readme_cache=readme_cache,
                )
            )
        if paperlib_paths and paperlib_root is not None and paperlib_scan_dir is not None:
            for pl_path in paperlib_paths:
                items.extend(
                    index_lean_file(
                        pl_path,
                        source="paper-lib",
                        root_for_rel=paperlib_root,
                        package_base_dir=paperlib_scan_dir,
                        include_private=include_private,
                        readme_cache=readme_cache,
                    )
                )

    items.sort(key=lambda it: (it.source, it.package, it.path, it.line, it.name))
    return ArsenalIndex(
        items=tuple(items),
        lean_files=len(lean_paths),
        verifier_files=len(verifier_paths),
        paperlib_files=len(paperlib_paths),
    )


def tokenize_identifier(text: str) -> tuple[str, ...]:
    """Split text into lowercase tokens across punctuation, snake_case, and camelCase."""
    split_camel = _CAMEL_BOUNDARY_RE.sub(" ", text)
    return tuple(tok.lower() for tok in _ALNUM_TOKEN_RE.findall(split_camel))


def _compact_alnum(text: str) -> str:
    return _NON_ALNUM_RE.sub("", text.lower())


def tokenize_query(query: str) -> tuple[str, ...]:
    """Tokenize a query string into normalized non-empty search terms."""
    stripped = query.strip()
    if not stripped:
        return ()
    chunks = [chunk.strip() for chunk in _QUERY_SPLIT_RE.split(stripped) if chunk.strip()]
    seen: set[str] = set()
    terms: list[str] = []
    for chunk in chunks:
        low = chunk.lower()
        if low not in seen:
            seen.add(low)
            terms.append(low)
    return tuple(terms)


def _symbol_basename(item: ArsenalItem) -> str:
    if item.kind == "verifier":
        return item.name.rsplit("/", 1)[-1]
    return item.name.rsplit(".", 1)[-1]


def _term_matches_field(
    term_lower: str,
    term_compact: str,
    term_subtokens: tuple[str, ...],
    field_lower: str,
    field_compact: str,
    field_tokens: frozenset[str],
) -> bool:
    if term_lower in field_lower:
        return True
    if term_compact and len(term_compact) >= 2 and term_compact in field_compact:
        return True
    if term_subtokens and all(sub in field_tokens for sub in term_subtokens):
        return True
    return False


def _fast_compact_blob(blob_lower: str) -> str:
    return (
        blob_lower.replace("_", "")
        .replace("-", "")
        .replace(".", "")
        .replace("/", "")
        .replace(" ", "")
        .replace("\n", "")
    )


def _score_item(
    item: ArsenalItem,
    full_query_lower: str,
    full_query_compact: str,
    term_specs: tuple[tuple[str, str, tuple[str, ...]], ...],
) -> tuple[float, tuple[str, ...]] | None:
    if not term_specs:
        return 0.0, ()

    tags_joined = " ".join(item.tags)
    id_blob_lower = f"{item.name}\n{item.package}\n{tags_joined}".lower()
    blob_lower = f"{id_blob_lower}\n{item.signature.lower()}\n{item.summary.lower()}"
    id_compact: str | None = None
    blob_compact: str | None = None

    for term, t_compact, t_subtokens in term_specs:
        if term in blob_lower:
            continue
        if len(t_subtokens) > 1 and all(sub in blob_lower for sub in t_subtokens):
            continue
        if t_compact and len(t_compact) >= 2:
            if id_compact is None:
                id_compact = _fast_compact_blob(id_blob_lower)
            if t_compact in id_compact:
                continue
            if term != t_compact or len(t_subtokens) > 1:
                if blob_compact is None:
                    blob_compact = _fast_compact_blob(blob_lower)
                if t_compact in blob_compact:
                    continue
        return None

    name_lower = item.name.lower()
    name_compact = _compact_alnum(item.name)
    name_tokens = frozenset(tokenize_identifier(item.name))

    basename = _symbol_basename(item)
    basename_lower = basename.lower()
    basename_compact = _compact_alnum(basename)
    basename_stem_lower = (
        basename_lower[:-3]
        if item.kind == "verifier" and basename_lower.endswith(".py")
        else basename_lower
    )

    package_lower = item.package.lower()
    package_compact = _compact_alnum(item.package)
    package_tokens = frozenset(tokenize_identifier(item.package))

    tags_lower = item.tags
    tags_compact = _compact_alnum(tags_joined)
    tags_tokens = frozenset(tok for tag in tags_lower for tok in tokenize_identifier(tag))

    sig_lower = item.signature.lower()
    sig_compact = _compact_alnum(item.signature)
    sig_tokens = frozenset(tokenize_identifier(item.signature))

    sum_lower = item.summary.lower()
    sum_compact = _compact_alnum(item.summary)
    sum_tokens = frozenset(tokenize_identifier(item.summary))

    matched_terms: list[str] = []
    term_score_sum = 0.0

    for term, t_compact, t_subtokens in term_specs:
        t_score = 0.0

        if term == name_lower:
            t_score += _SCORE_EXACT_NAME
        elif (
            term == basename_lower
            or term == basename_stem_lower
            or (t_compact and len(t_compact) >= 2 and t_compact == basename_compact)
        ):
            t_score += _SCORE_EXACT_BASENAME
        elif _term_matches_field(
            term, t_compact, t_subtokens, name_lower, name_compact, name_tokens
        ):
            t_score += _SCORE_NAME_MATCH
        elif _term_matches_field(
            term, t_compact, t_subtokens, package_lower, package_compact, package_tokens
        ):
            t_score += _SCORE_PACKAGE_MATCH

        if term in tags_lower:
            t_score += _SCORE_EXACT_TAG
        elif _term_matches_field(
            term, t_compact, t_subtokens, tags_joined, tags_compact, tags_tokens
        ):
            t_score += _SCORE_TAG_MATCH

        if _term_matches_field(term, t_compact, t_subtokens, sig_lower, sig_compact, sig_tokens):
            t_score += _SCORE_SIGNATURE_MATCH

        if _term_matches_field(term, t_compact, t_subtokens, sum_lower, sum_compact, sum_tokens):
            t_score += _SCORE_SUMMARY_MATCH

        if t_score <= 0.0:
            return None

        matched_terms.append(term)
        term_score_sum += t_score

    score = (term_score_sum / len(term_specs)) + _full_query_bonus(
        full_query_lower=full_query_lower,
        full_query_compact=full_query_compact,
        term_count=len(term_specs),
        name_lower=name_lower,
        basename_lower=basename_lower,
        basename_stem_lower=basename_stem_lower,
        basename_compact=basename_compact,
    )
    return round(score, 4), tuple(matched_terms)


def _full_query_bonus(
    *,
    full_query_lower: str,
    full_query_compact: str,
    term_count: int,
    name_lower: str,
    basename_lower: str,
    basename_stem_lower: str,
    basename_compact: str,
) -> float:
    if full_query_lower == name_lower:
        return _BONUS_FULL_QUERY_EXACT_NAME
    if (
        full_query_lower == basename_lower
        or full_query_lower == basename_stem_lower
        or (
            term_count == 1
            and full_query_compact
            and len(full_query_compact) >= 2
            and full_query_compact == basename_compact
        )
    ):
        return _BONUS_FULL_QUERY_EXACT_BASENAME
    return 0.0


def _passes_filters(
    item: ArsenalItem,
    *,
    kind: ItemKind | None = None,
    tag: str | None = None,
    package: str | None = None,
    source: ItemSource | None = None,
    include_axiomatic: bool = False,
    include_private: bool = False,
) -> bool:
    if not include_axiomatic and not item.axiom_clean:
        return False
    if not include_private and item.kind == "lean-decl" and _is_private_signature(item.signature):
        return False
    if kind is not None and item.kind != kind:
        return False
    if source is not None and item.source != source:
        return False
    if tag is not None and tag.strip().lower() not in item.tags:
        return False
    if package is not None and item.package.lower() != package.strip().lower():
        return False
    return True


def search_arsenal(
    index: ArsenalIndex,
    query: str = "",
    *,
    kind: ItemKind | None = None,
    tag: str | None = None,
    package: str | None = None,
    source: ItemSource | None = None,
    include_axiomatic: bool = False,
    include_private: bool = False,
    limit: int | None = None,
) -> tuple[SearchHit, ...]:
    """Filter and deterministically rank items in an `ArsenalIndex`."""
    terms = tokenize_query(query)
    term_specs = tuple((t, _compact_alnum(t), tokenize_identifier(t)) for t in terms)
    full_query_lower = query.strip().lower()
    full_query_compact = _compact_alnum(full_query_lower)

    hits: list[SearchHit] = []
    for item in index.items:
        if not _passes_filters(
            item,
            kind=kind,
            tag=tag,
            package=package,
            source=source,
            include_axiomatic=include_axiomatic,
            include_private=include_private,
        ):
            continue
        scored = _score_item(item, full_query_lower, full_query_compact, term_specs)
        if scored is None:
            continue
        score, matched = scored
        hits.append(SearchHit(item=item, score=score, matched_terms=matched))

    hits.sort(
        key=lambda h: (
            -h.score,
            h.item.source,
            h.item.package,
            h.item.path,
            h.item.line,
            h.item.name,
        )
    )
    if limit is not None:
        return tuple(hits[: max(0, limit)])
    return tuple(hits)


def build_catalog(
    index: ArsenalIndex,
    *,
    tag: str | None = None,
    include_axiomatic: bool = False,
) -> tuple[PackageCatalogEntry, ...]:
    """Build a compact per-package summary across the filtered index."""
    grouped: dict[tuple[ItemSource, str], list[ArsenalItem]] = collections.defaultdict(list)
    for item in index.items:
        if not _passes_filters(
            item,
            tag=tag,
            include_axiomatic=include_axiomatic,
            include_private=False,
        ):
            continue
        grouped[(item.source, item.package)].append(item)

    entries: list[PackageCatalogEntry] = []
    for (source, package) in sorted(grouped):
        pkg_items = grouped[(source, package)]
        lean_modules = 0
        theorems = 0
        definitions = 0
        verifiers = 0
        axiomatic_items = 0
        tag_set: set[str] = set()
        module_highlights: list[str] = []
        verifier_highlights: list[str] = []
        decl_highlights: list[str] = []

        for item in pkg_items:
            tag_set.update(item.tags)
            if not item.axiom_clean:
                axiomatic_items += 1
            if item.kind == "lean-module":
                lean_modules += 1
                if len(module_highlights) < 2:
                    short_mod = item.name.rsplit(".", 1)[-1]
                    module_highlights.append(f"{short_mod}: {_truncate(item.summary, 100)}")
            elif item.kind == "verifier":
                verifiers += 1
                if len(verifier_highlights) < 2:
                    verifier_highlights.append(
                        f"{_symbol_basename(item)}: {_truncate(item.summary, 90)}"
                    )
            elif item.kind == "lean-decl":
                if item.decl_kind in ("theorem", "lemma"):
                    theorems += 1
                    if len(decl_highlights) < 3:
                        decl_highlights.append(_symbol_basename(item))
                else:
                    definitions += 1

        ordered_tags = tuple(t for t, _ in TECHNIQUE_TAG_RULES if t in tag_set)
        highlights: list[str] = []
        highlights.extend(module_highlights[:2])
        highlights.extend(verifier_highlights[:2])
        if not highlights and decl_highlights:
            highlights.append("decls: " + ", ".join(decl_highlights))

        entries.append(
            PackageCatalogEntry(
                source=source,
                package=package,
                lean_modules=lean_modules,
                theorems=theorems,
                definitions=definitions,
                verifiers=verifiers,
                axiomatic_items=axiomatic_items,
                tags=ordered_tags,
                highlights=tuple(highlights),
            )
        )
    return tuple(entries)


def count_tags(
    index: ArsenalIndex,
    *,
    include_axiomatic: bool = False,
) -> tuple[TagCount, ...]:
    """Count all technique tags present in the filtered index."""
    totals: dict[str, list[int]] = {}
    for item in index.items:
        if not _passes_filters(item, include_axiomatic=include_axiomatic, include_private=False):
            continue
        for tag in item.tags:
            bucket = totals.setdefault(tag, [0, 0, 0, 0])
            bucket[0] += 1
            if item.kind == "lean-decl":
                bucket[1] += 1
            elif item.kind == "lean-module":
                bucket[2] += 1
            elif item.kind == "verifier":
                bucket[3] += 1

    rows = [
        TagCount(
            tag=tag,
            total=counts[0],
            lean_decls=counts[1],
            lean_modules=counts[2],
            verifiers=counts[3],
        )
        for tag, counts in totals.items()
    ]
    rows.sort(key=lambda r: (-r.total, r.tag))
    return tuple(rows)


def _format_axiom_badge(item: ArsenalItem) -> str:
    if item.axiom_clean:
        return ""
    return f" [axiomatic: {', '.join(item.axiom_flags)}]"


def format_search_text(
    hits: Sequence[SearchHit],
    *,
    total_hits: int,
    query: str,
) -> str:
    header = f"Hits: {len(hits)}/{total_hits}"
    if query:
        header += f" for {query!r}"
    lines = [header]
    if not hits:
        lines.append("No matching arsenal items.")
        return "\n".join(lines)

    for idx, hit in enumerate(hits, start=1):
        item = hit.item
        kind_label = f"{item.kind}:{item.decl_kind}" if item.decl_kind else item.kind
        badge = _format_axiom_badge(item)
        lines.append(
            f"{idx}. [{kind_label}] {item.name} ({item.path}:{item.line}) "
            f"[score={hit.score:.1f}]{badge}"
        )
        if item.signature:
            lines.append(f"   sig: {item.signature}")
        if item.tags:
            lines.append(f"   tags: {', '.join(item.tags)}")
        if item.summary:
            lines.append(f"   summary: {item.summary}")
    return "\n".join(lines)


def format_search_markdown(
    hits: Sequence[SearchHit],
    *,
    total_hits: int,
    query: str,
) -> str:
    title = f"# Arsenal Search Results ({len(hits)}/{total_hits})"
    if query:
        title += f" — `{query}`"
    lines = [title, ""]
    if not hits:
        lines.append("_No matching arsenal items._")
        return "\n".join(lines)

    lines.append("| # | Kind | Name | Location | Tags | Axiom Status |")
    lines.append("|---:|---|---|---|---|---|")
    for idx, hit in enumerate(hits, start=1):
        item = hit.item
        kind_label = f"`{item.kind}` ({item.decl_kind})" if item.decl_kind else f"`{item.kind}`"
        tags_str = ", ".join(f"`{t}`" for t in item.tags) if item.tags else "-"
        axiom_str = "clean" if item.axiom_clean else ", ".join(f"`{f}`" for f in item.axiom_flags)
        lines.append(
            f"| {idx} | {kind_label} | `{item.name}` | `{item.path}:{item.line}` | {tags_str} | {axiom_str} |"
        )
    lines.append("")
    for idx, hit in enumerate(hits, start=1):
        item = hit.item
        lines.append(f"### {idx}. `{item.name}`")
        lines.append(
            f"- **Location**: `{item.path}:{item.line}` (`{item.source}` / `{item.package}`)"
        )
        if item.signature:
            lines.append(f"- **Signature**: `{item.signature}`")
        if item.summary:
            lines.append(f"- **Summary**: {item.summary}")
        lines.append("")
    return "\n".join(lines).rstrip()


def format_catalog_markdown(
    entries: Sequence[PackageCatalogEntry],
    *,
    index: ArsenalIndex,
    include_axiomatic: bool,
) -> str:
    lines = [
        "# Truth Mines Arsenal Catalog",
        "",
        (
            f"Indexed {index.lean_files} Truth Mines Lean files, "
            f"{index.verifier_files} experiment verifiers, and "
            f"{index.paperlib_files} PaperLib Lean files "
            f"({'including axiomatic items' if include_axiomatic else 'axiom-clean items only'})."
        ),
        "",
    ]
    if not entries:
        lines.append("_No matching packages._")
        return "\n".join(lines)

    lines.append("| Source | Package | Modules | Theorems | Defs | Verifiers | Tags |")
    lines.append("|---|---|---:|---:|---:|---:|---|")
    for entry in entries:
        tags_str = ", ".join(f"`{t}`" for t in entry.tags) if entry.tags else "-"
        lines.append(
            f"| `{entry.source}` | `{entry.package}` | {entry.lean_modules} | "
            f"{entry.theorems} | {entry.definitions} | {entry.verifiers} | {tags_str} |"
        )
    return "\n".join(lines)


def format_tags_text(rows: Sequence[TagCount]) -> str:
    if not rows:
        return "No matching tags."
    width = max(len(r.tag) for r in rows)
    lines = [f"{'TAG'.ljust(width)}  TOTAL  DECLS  MODS  VERIFIERS"]
    for row in rows:
        lines.append(
            f"{row.tag.ljust(width)}  {row.total:5d}  {row.lean_decls:5d}  "
            f"{row.lean_modules:4d}  {row.verifiers:9d}"
        )
    return "\n".join(lines)


def _default_repo_root() -> Path:
    return Path(__file__).resolve().parent.parent


def _add_common_source_args(subparser: argparse.ArgumentParser) -> None:
    subparser.add_argument(
        "--repo-root",
        type=Path,
        default=_default_repo_root(),
        help="Path to the Truth Mines repository root.",
    )
    subparser.add_argument(
        "--paperlib",
        type=Path,
        default=None,
        help="Optional path to a formal-papers / PaperLib checkout.",
    )
    subparser.add_argument(
        "--include-axiomatic",
        action="store_true",
        help="Include items flagged with @[megatheorem], axiom, sorry, or native_decide.",
    )


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Index and search reusable Truth Mines Lean libraries and verifiers.",
    )
    subparsers = parser.add_subparsers(dest="command", required=True)

    search_cmd = subparsers.add_parser(
        "search",
        help="Search indexed Lean modules, declarations, and Python verifiers.",
    )
    search_cmd.add_argument(
        "query",
        nargs="*",
        help="Optional search query terms.",
    )
    _add_common_source_args(search_cmd)
    search_cmd.add_argument(
        "--kind",
        choices=VALID_ITEM_KINDS,
        default=None,
        help="Filter by item kind.",
    )
    search_cmd.add_argument(
        "--tag",
        default=None,
        help="Filter by technique tag.",
    )
    search_cmd.add_argument(
        "--package",
        default=None,
        help="Filter by package or experiment slug.",
    )
    search_cmd.add_argument(
        "--source",
        choices=VALID_ITEM_SOURCES,
        default=None,
        help="Filter by item source.",
    )
    search_cmd.add_argument(
        "--include-private",
        action="store_true",
        help="Include private Lean declarations.",
    )
    search_cmd.add_argument(
        "--limit",
        type=int,
        default=DEFAULT_SEARCH_LIMIT,
        help=f"Maximum number of results to display (default: {DEFAULT_SEARCH_LIMIT}).",
    )
    search_cmd.add_argument(
        "--format",
        choices=("text", "markdown", "json"),
        default="text",
        help="Output format (default: text).",
    )

    catalog_cmd = subparsers.add_parser(
        "catalog",
        help="Show a per-package summary of reusable theorems, definitions, tags, and verifiers.",
    )
    _add_common_source_args(catalog_cmd)
    catalog_cmd.add_argument(
        "--tag",
        default=None,
        help="Restrict catalog entries to items matching a technique tag.",
    )
    catalog_cmd.add_argument(
        "--format",
        choices=("markdown", "json"),
        default="markdown",
        help="Output format (default: markdown).",
    )

    tags_cmd = subparsers.add_parser(
        "tags",
        help="List technique tags with item counts.",
    )
    _add_common_source_args(tags_cmd)
    tags_cmd.add_argument(
        "--format",
        choices=("text", "json"),
        default="text",
        help="Output format (default: text).",
    )

    return parser


def _validate_roots(repo_root: Path, paperlib: Path | None) -> tuple[Path, Path | None] | None:
    resolved_root = repo_root.resolve()
    if not resolved_root.is_dir():
        print(f"Error: repository root does not exist: {repo_root}", file=sys.stderr)
        return None
    resolved_paperlib: Path | None = None
    if paperlib is not None:
        resolved_paperlib = paperlib.resolve()
        if not resolved_paperlib.is_dir():
            print(f"Error: paperlib directory does not exist: {paperlib}", file=sys.stderr)
            return None
    return resolved_root, resolved_paperlib


def main(argv: Sequence[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)

    validated = _validate_roots(args.repo_root, args.paperlib)
    if validated is None:
        return 2
    repo_root, paperlib_root = validated

    if args.command == "search":
        if args.limit is not None and args.limit <= 0:
            print("Error: --limit must be a positive integer.", file=sys.stderr)
            return 2
        index = build_arsenal_index(
            repo_root,
            paperlib_root=paperlib_root,
            include_private=args.include_private,
        )
        query_str = " ".join(args.query).strip()
        all_hits = search_arsenal(
            index,
            query_str,
            kind=args.kind,
            tag=args.tag,
            package=args.package,
            source=args.source,
            include_axiomatic=args.include_axiomatic,
            include_private=args.include_private,
            limit=None,
        )
        shown_hits = all_hits[: args.limit]
        if args.format == "json":
            payload = {
                "query": query_str,
                "filters": {
                    "kind": args.kind,
                    "tag": args.tag,
                    "package": args.package,
                    "source": args.source,
                    "include_axiomatic": args.include_axiomatic,
                    "include_private": args.include_private,
                    "limit": args.limit,
                },
                "index_stats": {
                    "lean_files": index.lean_files,
                    "verifier_files": index.verifier_files,
                    "paperlib_files": index.paperlib_files,
                    "total_items": len(index.items),
                },
                "total_hits": len(all_hits),
                "hits": [
                    {
                        "score": h.score,
                        "matched_terms": list(h.matched_terms),
                        "item": dataclasses.asdict(h.item),
                    }
                    for h in shown_hits
                ],
            }
            print(json.dumps(payload, indent=2))
        elif args.format == "markdown":
            print(format_search_markdown(shown_hits, total_hits=len(all_hits), query=query_str))
        else:
            print(format_search_text(shown_hits, total_hits=len(all_hits), query=query_str))
        return 0

    if args.command == "catalog":
        index = build_arsenal_index(
            repo_root,
            paperlib_root=paperlib_root,
            include_private=False,
        )
        entries = build_catalog(
            index,
            tag=args.tag,
            include_axiomatic=args.include_axiomatic,
        )
        if args.format == "json":
            payload = {
                "index_stats": {
                    "lean_files": index.lean_files,
                    "verifier_files": index.verifier_files,
                    "paperlib_files": index.paperlib_files,
                    "total_items": len(index.items),
                },
                "include_axiomatic": args.include_axiomatic,
                "tag": args.tag,
                "packages": [dataclasses.asdict(e) for e in entries],
            }
            print(json.dumps(payload, indent=2))
        else:
            print(
                format_catalog_markdown(
                    entries,
                    index=index,
                    include_axiomatic=args.include_axiomatic,
                )
            )
        return 0

    if args.command == "tags":
        index = build_arsenal_index(
            repo_root,
            paperlib_root=paperlib_root,
            include_private=False,
        )
        rows = count_tags(index, include_axiomatic=args.include_axiomatic)
        if args.format == "json":
            payload = {
                "index_stats": {
                    "lean_files": index.lean_files,
                    "verifier_files": index.verifier_files,
                    "paperlib_files": index.paperlib_files,
                    "total_items": len(index.items),
                },
                "include_axiomatic": args.include_axiomatic,
                "tags": [dataclasses.asdict(r) for r in rows],
            }
            print(json.dumps(payload, indent=2))
        else:
            print(format_tags_text(rows))
        return 0

    return 2


if __name__ == "__main__":
    raise SystemExit(main())
