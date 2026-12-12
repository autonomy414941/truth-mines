import bisect
import json
import os
import re
import subprocess
from collections.abc import Callable, Iterable
from dataclasses import dataclass, field
from pathlib import Path
from tempfile import TemporaryDirectory

from frontier.ranker import Evidence, Frontier, Investigation, Literal, Question, rank_investigations

_REPO_ROOT = Path(__file__).resolve().parents[1]

_HEADER_CHUNK_BYTES = 4096
_HEADER_IMPORT_RE = re.compile(r"^(?:(?:public|private|meta)\s+)*import(?:\s+all)?\s+([A-Za-z0-9_.]+)")
_HEADER_IMPORT_BYTES_RE = re.compile(
    rb"^(?:(?:public|private|meta)\s+)*import(?:\s+all)?\s+(TruthMines\.[A-Za-z0-9_.]+)"
)
_AXIOM_DECL_BYTES_RE = re.compile(
    rb"(?m)^[ \t]*(?:@\[[^\]]*\][ \t]+)*"
    rb"(?:(?:private|protected|public|noncomputable|unsafe|partial|scoped|local|meta)[ \t]+)*"
    rb"axiom[ \t]+"
)
_OUTSIDE_COMMENT_RE = re.compile(
    r'"[^"\\]*(?:\\.[^"\\]*)*"|(?<![A-Za-z0-9_\'])\'(?:\\.|[^\'\\\n])\'|«[^»]*»|/-|--[^\n]*'
)
_BLOCK_COMMENT_RE = re.compile(r"/-|-/")
_STRING_LITERAL_RE = re.compile(r'"([^"\\]*(?:\\.[^"\\]*)*)"')
_ATTR_OR_STRING_RE = re.compile(r'"[^"\\]*(?:\\.[^"\\]*)*"|@\[')
_LEAN_IDENT_CHARS = r"[A-Za-z0-9_.']+"
_LEAN_IDENT_RE = re.compile(rf"^{_LEAN_IDENT_CHARS}$")
_SCOPE_LINE_RE = re.compile(
    rf"(?m)^[ \t]*(?:"
    rf"namespace[ \t]+(?P<ns>{_LEAN_IDENT_CHARS})"
    rf"|(?:@\[[^\]]*\][ \t]+)*(?:(?:public|private|protected|noncomputable|scoped|local)[ \t]+)*"
    rf"(?P<sec>section)(?:[ \t]+(?P<sec_name>{_LEAN_IDENT_CHARS}))?"
    rf"|(?P<end>end)(?:[ \t]+(?P<end_name>{_LEAN_IDENT_CHARS}))?"
    rf")[ \t]*$"
)
_OPEN_LINE_RE = re.compile(r"(?m)^[ \t]*(?:(?:scoped|local)[ \t]+)?open[ \t]+([^\n]+)$")
_DECL_MODIFIERS = r"(?:(?:private|protected|public|noncomputable|unsafe|partial|scoped|local|meta)\s+)*"
_OPEN_QUESTION_DECL_RE = re.compile(
    rf"{_DECL_MODIFIERS}(?:def|abbrev|structure|inductive|theorem|lemma)\s+({_LEAN_IDENT_CHARS})"
)
_TOP_LEVEL_KEYWORDS = frozenset({
    "theorem", "lemma", "def", "abbrev", "structure", "inductive", "class", "instance",
    "axiom", "opaque", "example", "namespace", "section", "end", "open", "variable",
    "universe", "set_option", "attribute", "mutual", "export", "syntax", "macro",
    "elab", "initialize", "declare_syntax_cat", "notation", "infix", "infixl", "infixr",
    "prefix", "postfix", "private", "protected", "public", "noncomputable", "partial",
    "unsafe", "scoped", "local", "meta",
})
_THEOREM_LINE_RE = re.compile(
    rf"^(?:@\[[^\]]*\]\s+)*{_DECL_MODIFIERS}(?:theorem|lemma)\s+({_LEAN_IDENT_CHARS})\b"
)
_AXIOM_LINE_RE = re.compile(rf"^(?:@\[[^\]]*\]\s+)*{_DECL_MODIFIERS}axiom\s+({_LEAN_IDENT_CHARS})\b")
_FORBIDDEN_PROOF_RE = re.compile(r"(?<![A-Za-z0-9_'])(?:sorry|admit|axiom)(?![A-Za-z0-9_'])")
_NOT_PREFIX_RE = re.compile(r"^Not(?:\s+|\()")
_OPEN_QUESTION_ITEM_RE = re.compile(r"^(?:(?:local|scoped)\s+)?open_question$")
_SEARCH_KEYS_ITEM_RE = re.compile(r"^(?:(?:local|scoped)\s+)?search_keys\b")
_LEAN_ESCAPES = {"n": "\n", "r": "\r", "t": "\t", "\\": "\\", '"': '"', "'": "'"}


def _parse_truthmines_imports_from_lines(lines: Iterable[str]) -> set[str]:
    """Extract `TruthMines.*` imports from Lean module header lines."""
    imports: set[str] = set()
    block_depth = 0
    for line in lines:
        stripped = line.strip()
        if block_depth:
            block_depth = max(0, block_depth + stripped.count("/-") - stripped.count("-/"))
            continue
        if not stripped or stripped.startswith("--"):
            continue
        if stripped.startswith("/-"):
            block_depth = max(0, stripped.count("/-") - stripped.count("-/"))
            continue
        if stripped in {"module", "prelude"}:
            continue
        match = _HEADER_IMPORT_RE.match(stripped)
        if match:
            mod = match.group(1)
            if mod.startswith("TruthMines."):
                imports.add(mod)
            continue
        break
    return imports


def _parse_truthmines_imports(text: str) -> set[str]:
    """Extract `TruthMines.*` imports from the Lean module header only."""
    return _parse_truthmines_imports_from_lines(text.splitlines())


def _parse_truthmines_imports_bytes(data: bytes) -> tuple[set[str], bool]:
    """Extract `TruthMines.*` imports from a module header, returning `(imports, header_finished)`."""
    imports: set[str] = set()
    block_depth = 0
    pos = 0
    length = len(data)
    while pos < length:
        newline = data.find(b"\n", pos)
        line = data[pos:] if newline == -1 else data[pos:newline]
        pos = length if newline == -1 else newline + 1
        stripped = line.strip()
        if block_depth:
            if b"/-" in stripped or b"-/" in stripped:
                block_depth = max(0, block_depth + stripped.count(b"/-") - stripped.count(b"-/"))
            continue
        if not stripped or stripped.startswith(b"--"):
            continue
        if stripped.startswith(b"/-"):
            block_depth = max(0, stripped.count(b"/-") - stripped.count(b"-/"))
            continue
        if stripped == b"module" or stripped == b"prelude":
            continue
        if stripped.startswith((b"import ", b"public import ", b"private import ", b"meta import ")):
            idx = stripped.find(b"TruthMines.")
            if idx != -1:
                end = stripped.find(b" ", idx)
                mod_bytes = stripped[idx:] if end == -1 else stripped[idx:end]
                imports.add(mod_bytes.decode("ascii", errors="ignore"))
            continue
        if b"import" in stripped:
            match = _HEADER_IMPORT_BYTES_RE.match(stripped)
            if match:
                imports.add(match.group(1).decode("ascii", errors="ignore"))
                continue
        return imports, True
    return imports, False


def _read_header_peek(path: str, *, full_read: bool = False) -> tuple[bytes, set[str], bool]:
    """Read a Lean file's header (or full content when `full_read` is set) and parse `TruthMines.*` imports."""
    with open(path, "rb") as handle:
        if full_read:
            data = handle.read()
            imports, _ = _parse_truthmines_imports_bytes(data)
            return data, imports, True
        chunk = handle.read(_HEADER_CHUNK_BYTES)
        is_complete = len(chunk) < _HEADER_CHUNK_BYTES
        if b"import" not in chunk and b"/-" not in chunk:
            return chunk, set(), is_complete
        imports, done = _parse_truthmines_imports_bytes(chunk)
        if not done and not is_complete:
            chunk += handle.read()
            is_complete = True
            imports, _ = _parse_truthmines_imports_bytes(chunk)
        return chunk, imports, is_complete


def _read_truthmines_imports(path: Path) -> set[str]:
    """Read only the module header of a Lean file to extract `TruthMines.*` imports."""
    with path.open(encoding="utf-8", errors="replace") as handle:
        return _parse_truthmines_imports_from_lines(handle)


def _strip_lean_comments(text: str) -> str:
    """Strip `--` line comments and nested `/- ... -/` (and `/-- ... -/`) comments, preserving newlines."""
    out: list[str] = []
    pos = 0
    length = len(text)
    while pos < length:
        match = _OUTSIDE_COMMENT_RE.search(text, pos)
        if match is None:
            out.append(text[pos:])
            break
        start, end = match.span()
        token = match.group(0)
        if token == "/-":
            out.append(text[pos:start])
            depth = 1
            cursor = end
            while depth > 0:
                inner = _BLOCK_COMMENT_RE.search(text, cursor)
                if inner is None:
                    cursor = length
                    break
                depth += 1 if inner.group(0) == "/-" else -1
                cursor = inner.end()
            newlines = text.count("\n", start, cursor)
            out.append("\n" * newlines if newlines else " ")
            pos = cursor
        elif token.startswith("--"):
            out.append(text[pos:start])
            out.append(" " * (end - start))
            pos = end
        else:
            out.append(text[pos:end])
            pos = end
    return "".join(out)


def _unescape_lean_string(raw: str) -> str:
    """Decode common backslash escapes inside a Lean string literal."""
    if "\\" not in raw:
        return raw
    return re.sub(r"\\(.)", lambda m: _LEAN_ESCAPES.get(m.group(1), m.group(1)), raw)


def _build_scope_lookup(text: str) -> Callable[[int], str]:
    """Track `namespace`/`section`/`end` stacks and return a character-offset -> namespace lookup."""
    stack: list[tuple[str, str | None]] = []
    offsets: list[int] = [0]
    namespaces: list[str] = [""]
    current_ns = ""
    for match in _SCOPE_LINE_RE.finditer(text):
        ns = match.group("ns")
        if ns is not None:
            for part in ns.split("."):
                stack.append(("namespace", part))
        elif match.group("sec") is not None:
            sec_name = match.group("sec_name")
            if sec_name:
                for part in sec_name.split("."):
                    stack.append(("section", part))
            else:
                stack.append(("section", None))
        else:
            target = match.group("end_name")
            if target is None:
                if stack:
                    stack.pop()
            else:
                parts = target.split(".")
                count = len(parts)
                if len(stack) >= count and [name for _, name in stack[-count:]] == parts:
                    del stack[-count:]
                else:
                    for idx in range(len(stack) - count, -1, -1):
                        if [name for _, name in stack[idx : idx + count]] == parts:
                            del stack[idx:]
                            break
        new_ns = ".".join(name for kind, name in stack if kind == "namespace" and name)
        if new_ns != current_ns:
            current_ns = new_ns
            offsets.append(match.start())
            namespaces.append(current_ns)

    def lookup(char_pos: int) -> str:
        idx = bisect.bisect_right(offsets, char_pos) - 1
        return namespaces[max(0, idx)]

    return lookup


def _qualify_name(name: str, namespace: str) -> str:
    if name.startswith("_root_."):
        return name.removeprefix("_root_.")
    return f"{namespace}.{name}" if namespace else name


def _scan_bracket_end(text: str, start: int) -> int | None:
    """Find the closing `]` matching an attribute `@[` opened at `start - 2`, respecting strings."""
    pos = start
    length = len(text)
    depth = 1
    in_string = False
    while pos < length:
        ch = text[pos]
        if in_string:
            if ch == "\\" and pos + 1 < length:
                pos += 2
                continue
            if ch == '"':
                in_string = False
        else:
            if ch == '"':
                in_string = True
            elif ch == "[":
                depth += 1
            elif ch == "]":
                depth -= 1
                if depth == 0:
                    return pos
        pos += 1
    return None


def _split_attr_items(attr_body: str) -> list[str]:
    """Split an attribute block body on top-level commas outside strings and nested delimiters."""
    items: list[str] = []
    start = 0
    pos = 0
    length = len(attr_body)
    depth = 0
    in_string = False
    while pos < length:
        ch = attr_body[pos]
        if in_string:
            if ch == "\\" and pos + 1 < length:
                pos += 2
                continue
            if ch == '"':
                in_string = False
        else:
            if ch == '"':
                in_string = True
            elif ch in "([{":
                depth += 1
            elif ch in ")]}":
                depth = max(0, depth - 1)
            elif ch == "," and depth == 0:
                items.append(attr_body[start:pos].strip())
                start = pos + 1
        pos += 1
    tail = attr_body[start:].strip()
    if tail:
        items.append(tail)
    return items


def _extract_open_questions(
    text: str, get_namespace: Callable[[int], str]
) -> list[tuple[str, tuple[str, ...]]]:
    """Extract `(full_claim_name, search_keys)` for every `@[open_question]` declaration."""
    results: list[tuple[str, tuple[str, ...]]] = []
    pos = 0
    length = len(text)
    while pos < length:
        match = _ATTR_OR_STRING_RE.search(text, pos)
        if match is None:
            break
        if match.group(0) != "@[":
            pos = match.end()
            continue

        blocks: list[str] = []
        cursor = match.start()
        while cursor < length and text[cursor : cursor + 2] == "@[":
            close_pos = _scan_bracket_end(text, cursor + 2)
            if close_pos is None:
                cursor = length
                break
            blocks.append(text[cursor + 2 : close_pos])
            cursor = close_pos + 1
            while cursor < length and text[cursor].isspace():
                cursor += 1
        pos = cursor

        has_open_question = False
        keys: list[str] = []
        for block in blocks:
            for item in _split_attr_items(block):
                if _OPEN_QUESTION_ITEM_RE.match(item):
                    has_open_question = True
                elif m_sk := _SEARCH_KEYS_ITEM_RE.match(item):
                    for str_match in _STRING_LITERAL_RE.finditer(item, m_sk.end()):
                        keys.append(_unescape_lean_string(str_match.group(1)))
        if not has_open_question:
            continue

        decl_match = _OPEN_QUESTION_DECL_RE.match(text, cursor)
        if decl_match is None:
            continue
        full_name = _qualify_name(decl_match.group(1), get_namespace(cursor))
        results.append((full_name, tuple(keys)))
    return results


def _strip_outer_parens(expr: str) -> str:
    """Strip balanced enclosing parentheses around an expression."""
    expr = expr.strip()
    while len(expr) >= 2 and expr[0] == "(" and expr[-1] == ")":
        depth = 0
        wraps_all = True
        for idx, ch in enumerate(expr):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and idx < len(expr) - 1:
                    wraps_all = False
                    break
        if not wraps_all or depth != 0:
            break
        expr = expr[1:-1].strip()
    return expr


def _extract_opened_namespaces(text: str) -> tuple[str, ...]:
    """Collect namespaces mentioned in top-level `open` commands."""
    opened: list[str] = []
    seen: set[str] = set()
    for match in _OPEN_LINE_RE.finditer(text):
        for token in match.group(1).split():
            if token in {"scoped", "classical", "Classical"}:
                continue
            if token in {"in", "hiding", "renaming"} or token.startswith("("):
                break
            if _LEAN_IDENT_RE.match(token) and token not in seen:
                seen.add(token)
                opened.append(token)
    return tuple(opened)


def _extract_declared_axioms(text: str, get_namespace: Callable[[int], str]) -> set[str]:
    """Collect names of `axiom` declarations in a comment-stripped Lean file."""
    axioms: set[str] = set()
    offset = 0
    for line in text.splitlines(keepends=True):
        stripped = line.strip()
        if "axiom" in stripped:
            if match := _AXIOM_LINE_RE.match(stripped):
                name = match.group(1)
                full_name = _qualify_name(name, get_namespace(offset))
                axioms.update((name, name.rsplit(".", 1)[-1], full_name))
        offset += len(line)
    return axioms


def _resolve_claim_ref(
    claim_ref: str,
    namespace: str,
    opened_namespaces: tuple[str, ...],
    all_claims: set[str],
    pkg_claims: tuple[str, ...],
) -> str | None:
    """Resolve a Lean type identifier against declared `@[open_question]` names."""
    if claim_ref.startswith("_root_."):
        rooted = claim_ref.removeprefix("_root_.")
        return rooted if rooted in all_claims else None
    if claim_ref in all_claims:
        return claim_ref
    if namespace:
        ns_parts = namespace.split(".")
        for count in range(len(ns_parts), 0, -1):
            candidate = ".".join(ns_parts[:count]) + "." + claim_ref
            if candidate in all_claims:
                return candidate
    for opened in opened_namespaces:
        candidate = f"{opened}.{claim_ref}"
        if candidate in all_claims:
            return candidate
        if namespace:
            ns_parts = namespace.split(".")
            for count in range(len(ns_parts), 0, -1):
                nested = ".".join(ns_parts[:count]) + f".{opened}.{claim_ref}"
                if nested in all_claims:
                    return nested
    suffix = "." + claim_ref
    pkg_matches = [claim for claim in pkg_claims if claim == claim_ref or claim.endswith(suffix)]
    if len(pkg_matches) == 1:
        return pkg_matches[0]
    return None


def _is_top_level_cmd(stripped: str) -> bool:
    if stripped.startswith(("@[", "#")):
        return True
    first = stripped.split(None, 1)[0]
    return first in _TOP_LEVEL_KEYWORDS


def _extract_settlements(
    text: str,
    get_namespace: Callable[[int], str],
    all_claims: set[str],
    pkg_claims: tuple[str, ...],
    declared_axioms: set[str],
) -> list[tuple[str, bool, str]]:
    """Find `theorem`/`lemma` declarations settling registered claims without `sorry` or `axiom`."""
    if "theorem" not in text and "lemma" not in text:
        return []
    lines = text.splitlines(keepends=True)
    cmd_starts: list[tuple[int, int]] = []
    theorems: list[tuple[int, int, int, str]] = []
    offset = 0
    for line in lines:
        stripped = line.lstrip()
        if stripped and _is_top_level_cmd(stripped):
            indent = len(line) - len(stripped)
            cmd_starts.append((offset, indent))
            if "theorem" in stripped or "lemma" in stripped:
                if match := _THEOREM_LINE_RE.match(stripped):
                    theorems.append((offset, indent, offset + indent + match.end(), match.group(1)))
        offset += len(line)

    if not theorems:
        return []

    opened = _extract_opened_namespaces(text)
    axiom_re = (
        re.compile(
            r"(?<![A-Za-z0-9_'])(?:"
            + "|".join(re.escape(name) for name in sorted(declared_axioms, key=len, reverse=True))
            + r")(?![A-Za-z0-9_'])"
        )
        if declared_axioms
        else None
    )

    cmd_offsets = [pos for pos, _ in cmd_starts]
    settlements: list[tuple[str, bool, str]] = []
    length = len(text)
    for decl_start, decl_indent, name_end, thm_name in theorems:
        # Declaration extends until the next top-level command at indent <= decl_indent.
        next_idx = bisect.bisect_right(cmd_offsets, decl_start)
        decl_end = length
        while next_idx < len(cmd_starts):
            pos, indent = cmd_starts[next_idx]
            if indent <= decl_indent:
                decl_end = pos
                break
            next_idx += 1

        chunk = text[name_end:decl_end]
        assign_idx = chunk.find(":=")
        if assign_idx == -1:
            continue
        sig = chunk[:assign_idx].strip()
        if not sig.startswith(":"):
            continue
        type_expr = _strip_outer_parens(sig[1:])
        holds = True
        if type_expr.startswith("¬"):
            holds = False
            type_expr = _strip_outer_parens(type_expr[1:])
        elif _NOT_PREFIX_RE.match(type_expr):
            holds = False
            type_expr = _strip_outer_parens(type_expr[3:])
        if not _LEAN_IDENT_RE.match(type_expr):
            continue

        body = _STRING_LITERAL_RE.sub('""', chunk[assign_idx + 2 :])
        if _FORBIDDEN_PROOF_RE.search(body):
            continue
        if axiom_re is not None and axiom_re.search(body):
            continue

        namespace = get_namespace(decl_start)
        matched_claim = _resolve_claim_ref(type_expr, namespace, opened, all_claims, pkg_claims)
        if matched_claim is None:
            continue
        thm_full = _qualify_name(thm_name, namespace)
        if thm_full == matched_claim:
            continue
        settlements.append((matched_claim, holds, thm_full))
    return settlements


@dataclass(frozen=True)
class LeanFrontier:
    claims: tuple[str, ...]
    evidence: tuple[Evidence, ...]
    search_keys: dict[str, tuple[str, ...]] = field(default_factory=dict)
    static: bool = False

    def rank(
        self, investigations: Iterable[Investigation], attempted: Iterable[str] = ()
    ) -> Frontier:
        investigations = tuple(investigations)
        mentioned = {
            literal.statement
            for investigation in investigations
            for literal in investigation.requires | {investigation.seeks}
        }
        if unknown := mentioned.difference(self.claims):
            raise ValueError(f"Unknown Lean claims: {', '.join(sorted(unknown))}")
        questions = []
        for claim in self.claims:
            literal = Literal(claim)
            questions.append(Question(claim, (frozenset({literal}),), literal.negated()))
        return rank_investigations(questions, investigations, self.evidence, attempted)


def load_static_frontier(root: Path | None = None) -> LeanFrontier:
    """Statically scan `TruthMines/**/*.lean` for `@[open_question]` claims without spawning Lake."""
    base_root = _REPO_ROOT if root is None else Path(root)
    tm_dir = base_root / "TruthMines"
    if not tm_dir.is_dir():
        return LeanFrontier((), (), {}, static=True)

    has_frontier_mod = (tm_dir / "Frontier.lean").is_file()
    tm_dir_str = os.fspath(tm_dir)
    tm_prefix_len = len(tm_dir_str)

    mod_pkg: dict[str, str] = {}
    mod_path: dict[str, str] = {}
    full_bytes_cache: dict[str, bytes] = {}
    files_by_pkg: dict[str, list[str]] = {}
    imp_by_mod: dict[str, set[str]] = {}
    peek_oq_mods: set[str] = set()
    peek_axiom_mods: set[str] = set()

    for dirpath, dirnames, filenames in os.walk(tm_dir_str):
        dirnames[:] = [d for d in sorted(dirnames) if d and not d.startswith(".") and " " not in d]
        rel_dir = dirpath[tm_prefix_len:].lstrip(os.sep)
        if rel_dir:
            dir_parts = rel_dir.split(os.sep)
            pkg = dir_parts[0]
            mod_prefix = "TruthMines." + ".".join(dir_parts) + "."
        else:
            pkg = ""
            mod_prefix = "TruthMines."
        pkg_mods = files_by_pkg.setdefault(pkg, [])
        for filename in sorted(filenames):
            if not filename.endswith(".lean") or filename.startswith(".") or " " in filename:
                continue
            mod = mod_prefix + filename[:-5]
            fpath = os.path.join(dirpath, filename)
            head, imports, is_complete = _read_header_peek(fpath, full_read=not has_frontier_mod)
            mod_pkg[mod] = pkg
            mod_path[mod] = fpath
            pkg_mods.append(mod)
            if is_complete:
                full_bytes_cache[mod] = head
            if imports:
                imp_by_mod[mod] = imports
            if mod != "TruthMines.Frontier" and b"open_question" in head:
                peek_oq_mods.add(mod)
            if b"axiom" in head and _AXIOM_DECL_BYTES_RE.search(head):
                peek_axiom_mods.add(mod)

    def read_full(mod: str) -> bytes:
        cached = full_bytes_cache.get(mod)
        if cached is not None:
            return cached
        with open(mod_path[mod], "rb") as handle:
            data = handle.read()
        full_bytes_cache[mod] = data
        return data

    rev_imports: dict[str, set[str]] = {}
    for mod, deps in imp_by_mod.items():
        for dep in deps:
            rev_imports.setdefault(dep, set()).add(mod)

    # Every Lean module using `@[open_question]` transitively imports `TruthMines.Frontier`;
    # `peek_oq_mods` additionally catches small or standalone files without that import.
    frontier_importers: set[str] = set()
    if has_frontier_mod:
        stack = ["TruthMines.Frontier"]
        while stack:
            current = stack.pop()
            for dependent in rev_imports.get(current, ()):
                if dependent not in frontier_importers and dependent != "TruthMines.Frontier":
                    frontier_importers.add(dependent)
                    stack.append(dependent)

    oq_mods: list[str] = []
    for mod in sorted(frontier_importers | peek_oq_mods):
        if mod == "TruthMines.Frontier" or mod not in mod_path:
            continue
        if b"open_question" in read_full(mod):
            oq_mods.append(mod)

    parsed_cache: dict[str, tuple[str, Callable[[int], str]]] = {}
    claim_pkg: dict[str, str] = {}
    pkg_claims: dict[str, list[str]] = {}
    search_keys: dict[str, tuple[str, ...]] = {}

    for mod in oq_mods:
        pkg = mod_pkg[mod]
        stripped = _strip_lean_comments(read_full(mod).decode("utf-8", errors="replace"))
        get_ns = _build_scope_lookup(stripped)
        parsed_cache[mod] = (stripped, get_ns)
        for claim_name, keys in _extract_open_questions(stripped, get_ns):
            if claim_name not in claim_pkg:
                claim_pkg[claim_name] = pkg
                pkg_claims.setdefault(pkg, []).append(claim_name)
                search_keys[claim_name] = keys

    if not claim_pkg:
        return LeanFrontier((), (), {}, static=True)

    # Scan transitive importers of declaring modules plus non-ancestor files in the same package.
    candidate_mods: set[str] = set(oq_mods)
    stack = list(oq_mods)
    while stack:
        current = stack.pop()
        for dependent in rev_imports.get(current, ()):
            if dependent not in candidate_mods and dependent != "TruthMines.Frontier" and dependent in mod_path:
                candidate_mods.add(dependent)
                stack.append(dependent)

    ancestors: set[str] = set()
    stack = [dep for mod in oq_mods for dep in imp_by_mod.get(mod, ())]
    while stack:
        current = stack.pop()
        if current in ancestors:
            continue
        ancestors.add(current)
        for dep in imp_by_mod.get(current, ()):
            if dep not in ancestors:
                stack.append(dep)

    for pkg, names in pkg_claims.items():
        short_bytes = tuple({name.rsplit(".", 1)[-1].encode("utf-8") for name in names})
        for mod in files_by_pkg.get(pkg, ()):
            if mod in candidate_mods or mod in ancestors or mod == "TruthMines.Frontier":
                continue
            data = read_full(mod)
            if any(short in data for short in short_bytes):
                candidate_mods.add(mod)

    pkg_axioms: dict[str, set[str]] = {}
    axiom_scan_mods = candidate_mods | {
        mod for mod in peek_axiom_mods if mod_pkg.get(mod) in pkg_claims
    }
    for mod in sorted(axiom_scan_mods):
        pkg = mod_pkg[mod]
        if mod not in parsed_cache:
            stripped = _strip_lean_comments(read_full(mod).decode("utf-8", errors="replace"))
            parsed_cache[mod] = (stripped, _build_scope_lookup(stripped))
        stripped, get_ns = parsed_cache[mod]
        if "axiom" in stripped:
            pkg_axioms.setdefault(pkg, set()).update(_extract_declared_axioms(stripped, get_ns))

    all_claims = set(claim_pkg)
    pkg_claims_tuple = {pkg: tuple(names) for pkg, names in pkg_claims.items()}
    candidates_by_claim: dict[str, set[tuple[bool, str]]] = {}

    for mod in sorted(candidate_mods):
        pkg = mod_pkg[mod]
        stripped, get_ns = parsed_cache[mod]
        axioms = pkg_axioms.get(pkg, set())
        for claim_name, holds, thm_full in _extract_settlements(
            stripped, get_ns, all_claims, pkg_claims_tuple.get(pkg, ()), axioms
        ):
            candidates_by_claim.setdefault(claim_name, set()).add((holds, thm_full))

    sorted_claims = tuple(sorted(claim_pkg))
    evidence: list[Evidence] = []
    for claim in sorted_claims:
        records = candidates_by_claim.get(claim)
        if not records:
            continue
        polarities = {holds for holds, _ in records}
        if len(polarities) > 1:
            continue
        (holds,) = polarities
        thm_full = min(thm for _, thm in records)
        evidence.append(Evidence(Literal(claim, holds), thm_full))

    return LeanFrontier(sorted_claims, tuple(evidence), search_keys, static=True)


def _decode_snapshot(stdout: str) -> LeanFrontier:
    prefix = "truth-mines-frontier "
    snapshots = []
    for line in stdout.splitlines():
        try:
            message = json.loads(line)
        except json.JSONDecodeError:
            continue
        if not isinstance(message, dict) or message.get("severity") != "information":
            continue
        data = message.get("data")
        if isinstance(data, str) and data.startswith(prefix):
            snapshots.append(json.loads(data.removeprefix(prefix)))
    if len(snapshots) != 1 or not isinstance(snapshots[0], list):
        raise ValueError("Expected one Lean frontier snapshot")

    claims = {}
    search_keys = {}
    for entry in snapshots[0]:
        if not isinstance(entry, dict):
            raise ValueError("Invalid Lean frontier entry")
        claim, proofs = entry.get("claim"), entry.get("proofs")
        if not isinstance(claim, str) or not claim.strip() or not isinstance(proofs, list):
            raise ValueError("Invalid Lean frontier entry")
        if claim in claims:
            raise ValueError(f"Duplicate Lean claim: {claim}")
        keys = entry.get("search_keys", [])
        if not isinstance(keys, list) or any(not isinstance(key, str) for key in keys):
            raise ValueError(f"Invalid Lean search keys for {claim}")
        search_keys[claim] = tuple(keys)

        records = set()
        for proof in proofs:
            if not isinstance(proof, dict) or not isinstance(proof.get("holds"), bool):
                raise ValueError(f"Invalid Lean theorem for {claim}")
            records.add(Evidence(Literal(claim, proof["holds"]), proof.get("theorem")))
        if len({record.literal for record in records}) > 1:
            raise ValueError(f"Conflicting evidence for {claim}")
        claims[claim] = sorted(records, key=lambda record: record.source)

    evidence = tuple(record for records in claims.values() for record in records)
    return LeanFrontier(tuple(claims), evidence, search_keys)


def _default_frontier_modules(root: Path) -> list[str]:
    """List leaf Lean modules under `TruthMines/`, prefixed with `TruthMines.Frontier`."""
    tm_dir = root / "TruthMines"
    if not tm_dir.is_dir():
        return ["TruthMines.Frontier"]
    imp_map: dict[str, set[str]] = {}
    for dirpath, dirnames, filenames in os.walk(tm_dir):
        dirnames[:] = [d for d in sorted(dirnames) if d and not d.startswith(".") and " " not in d]
        for filename in sorted(filenames):
            if not filename.endswith(".lean") or filename.startswith(".") or " " in filename:
                continue
            lean_file = Path(dirpath) / filename
            rel_parts = lean_file.relative_to(root).with_suffix("").parts
            if any(not part or part.startswith(".") or " " in part for part in rel_parts):
                continue
            mod = ".".join(rel_parts)
            imp_map[mod] = _read_truthmines_imports(lean_file)
    imported_by_other: set[str] = set()
    for deps in imp_map.values():
        imported_by_other.update(deps)
    leaves = sorted(set(imp_map) - imported_by_other)
    ordered: list[str] = []
    if "TruthMines.Frontier" in imp_map:
        ordered.append("TruthMines.Frontier")
    for mod in leaves:
        if mod != "TruthMines.Frontier":
            ordered.append(mod)
    return ordered or ["TruthMines.Frontier"]


def _default_frontier_source(root: Path) -> str:
    """Build import statements covering every Lean module under TruthMines/."""
    return "\n".join(f"import {mod}" for mod in _default_frontier_modules(root))


def _olean_build_complete(root: Path) -> bool:
    """Check cheaply whether `TruthMines.Frontier` and every leaf module have compiled `.olean`s."""
    build_dir = root / ".lake" / "build" / "lib" / "lean"
    if not (build_dir / "TruthMines" / "Frontier.olean").is_file():
        return False
    return all(
        build_dir.joinpath(*mod.split(".")).with_suffix(".olean").is_file()
        for mod in _default_frontier_modules(root)
    )


def load_frontier(
    source: str | None = None,
    *,
    timeout: float = 120,
    allow_static_fallback: bool = False,
) -> LeanFrontier:
    """Run the Lean frontier command against the current project build."""
    root = _REPO_ROOT
    if source is None and allow_static_fallback and not _olean_build_complete(root):
        return load_static_frontier(root)
    effective_source = _default_frontier_source(root) if source is None else source
    with TemporaryDirectory() as directory:
        probe = Path(directory) / "FrontierSnapshot.lean"
        probe.write_text(effective_source + "\n#frontier_json\n", encoding="utf-8")
        try:
            result = subprocess.run(
                ["lake", "env", "lean", "--json", str(probe)],
                cwd=root,
                capture_output=True,
                encoding="utf-8",
                timeout=timeout,
            )
        except FileNotFoundError as error:
            raise RuntimeError("Lake is required to load the Lean frontier") from error
        except subprocess.TimeoutExpired as error:
            raise RuntimeError("Lean timed out while loading the frontier") from error
    if result.returncode:
        diagnostics = "\n".join(output.strip() for output in (result.stdout, result.stderr) if output.strip())
        raise RuntimeError(f"Lean could not load the frontier\n{diagnostics}")
    return _decode_snapshot(result.stdout)
