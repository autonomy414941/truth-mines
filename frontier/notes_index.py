"""Parse and validate living research notes under frontier/notes/."""
from __future__ import annotations

import re
import unicodedata
from dataclasses import dataclass
from pathlib import Path

VALID_NOTE_STATUSES: tuple[str, ...] = (
    "hypothesis",
    "active",
    "obstructed",
    "settled",
)
ACTIVE_NOTE_STATUSES: frozenset[str] = frozenset({"active", "hypothesis"})

_ORDERED_ITEM_RE = re.compile(r"^\d+\.\s+(.*)$")
_FRONTMATTER_KEY_RE = re.compile(r"^([A-Za-z0-9_-]+)\s*:\s*(.*)$")


@dataclass(frozen=True)
class FrontierNote:
    slug: str
    path: str
    title: str
    status: str
    related: tuple[str, ...] = ()
    summary: str = ""
    obstructions: tuple[str, ...] = ()
    hypotheses: tuple[str, ...] = ()
    has_frontmatter: bool = False


def _fold_heading(text: str) -> str:
    decomposed = unicodedata.normalize("NFKD", text)
    ascii_only = "".join(ch for ch in decomposed if not unicodedata.combining(ch))
    return " ".join(re.sub(r"[^a-z0-9]+", " ", ascii_only.lower()).split())


def _strip_quotes(value: str) -> str:
    cleaned = value.strip()
    if len(cleaned) >= 2 and cleaned[0] == cleaned[-1] and cleaned[0] in {"'", '"'}:
        return cleaned[1:-1].strip()
    return cleaned


def _parse_inline_list(value: str) -> list[str]:
    cleaned = value.strip()
    if not cleaned:
        return []
    if cleaned.startswith("[") and cleaned.endswith("]"):
        inner = cleaned[1:-1].strip()
        if not inner:
            return []
        return [_strip_quotes(part) for part in inner.split(",") if _strip_quotes(part)]
    return [_strip_quotes(part) for part in cleaned.split(",") if _strip_quotes(part)]


def _split_frontmatter(lines: list[str], *, path: Path, strict: bool) -> tuple[dict[str, object], list[str], bool]:
    if not lines or lines[0].strip() != "---":
        return {}, lines, False

    end_idx = None
    for idx in range(1, len(lines)):
        if lines[idx].strip() == "---":
            end_idx = idx
            break
    if end_idx is None:
        if strict:
            raise ValueError(f"{path}: unterminated YAML frontmatter")
        return {}, lines, False

    meta: dict[str, object] = {}
    current_list_key: str | None = None
    for raw in lines[1:end_idx]:
        stripped = raw.strip()
        if not stripped or stripped.startswith("#"):
            continue
        if stripped.startswith("- ") and current_list_key is not None:
            item = _strip_quotes(stripped[2:])
            if item:
                existing = meta.setdefault(current_list_key, [])
                if isinstance(existing, list):
                    existing.append(item)
            continue
        match = _FRONTMATTER_KEY_RE.match(stripped)
        if match is None:
            if strict:
                raise ValueError(f"{path}: invalid frontmatter line {raw!r}")
            continue
        key = match.group(1).strip().lower()
        val = match.group(2).strip()
        if key == "related":
            if val:
                meta["related"] = _parse_inline_list(val)
                current_list_key = None
            else:
                meta["related"] = []
                current_list_key = "related"
        else:
            meta[key] = _strip_quotes(val)
            current_list_key = None

    return meta, lines[end_idx + 1 :], True


def _extract_summary(body_lines: list[str]) -> str:
    paragraph: list[str] = []
    for line in body_lines:
        stripped = line.strip()
        if not stripped:
            if paragraph:
                break
            continue
        if stripped.startswith("#") or stripped.startswith(("- ", "* ")) or _ORDERED_ITEM_RE.match(stripped):
            if paragraph:
                break
            continue
        paragraph.append(stripped)
    text = " ".join(paragraph).strip()
    if len(text) > 220:
        return text[:217].rstrip() + "..."
    return text


def parse_note(path: Path, *, repo_root: Path | None = None, strict: bool = False) -> FrontierNote:
    """Parse one frontier note's frontmatter, title, obstructions, and surviving hypotheses."""
    text = path.read_text(encoding="utf-8", errors="replace")
    lines = text.splitlines()
    meta, body_lines, has_frontmatter = _split_frontmatter(lines, path=path, strict=strict)

    raw_status = str(meta.get("status") or "").strip().lower()
    if not raw_status:
        status = "obstructed"
    elif raw_status in VALID_NOTE_STATUSES:
        status = raw_status
    else:
        if strict:
            raise ValueError(
                f"{path}: invalid status {raw_status!r} (expected one of {', '.join(VALID_NOTE_STATUSES)})"
            )
        status = "obstructed"

    raw_related = meta.get("related")
    related_list: list[str] = []
    if isinstance(raw_related, list):
        for item in raw_related:
            cleaned = str(item).strip()
            if cleaned and cleaned not in related_list:
                related_list.append(cleaned)
    elif isinstance(raw_related, str) and raw_related.strip():
        for item in _parse_inline_list(raw_related):
            if item and item not in related_list:
                related_list.append(item)

    title = ""
    section: str | None = None
    obstruction_bullets: list[list[str]] = []
    hypothesis_bullets: list[list[str]] = []

    for line in body_lines:
        stripped = line.strip()
        if not title and stripped.startswith("# "):
            title = stripped[2:].strip()
        if stripped.startswith("## "):
            heading = _fold_heading(stripped[3:].strip())
            if heading.startswith(("verified obstructions", "obstructions")):
                section = "obstructions"
            elif heading.startswith(
                ("open hypotheses", "surviving leads", "surviving hypotheses", "hypothesis", "open leads")
            ):
                section = "hypotheses"
            else:
                section = None
            continue
        if stripped.startswith("# "):
            section = None
            continue
        if section is None:
            continue
        target = obstruction_bullets if section == "obstructions" else hypothesis_bullets
        ordered = _ORDERED_ITEM_RE.match(line)
        if line.startswith(("- ", "* ")):
            target.append([line[2:].strip()])
        elif ordered is not None:
            target.append([ordered.group(1).strip()])
        elif stripped and target and (line.startswith(" ") or line.startswith("\t")):
            target[-1].append(stripped)

    if strict and not title:
        raise ValueError(f"{path}: missing level-1 `# Title` heading")

    summary = str(meta.get("summary") or "").strip() or _extract_summary(body_lines)
    if repo_root is not None:
        try:
            rel_path = path.resolve().relative_to(repo_root.resolve()).as_posix()
        except ValueError:
            rel_path = f"frontier/notes/{path.name}"
    else:
        rel_path = f"frontier/notes/{path.name}"

    return FrontierNote(
        slug=path.stem,
        path=rel_path,
        title=title,
        status=status,
        related=tuple(related_list),
        summary=summary,
        obstructions=tuple(" ".join(parts) for parts in obstruction_bullets if any(parts)),
        hypotheses=tuple(" ".join(parts) for parts in hypothesis_bullets if any(parts)),
        has_frontmatter=has_frontmatter,
    )


def load_notes(
    notes_dir: Path,
    *,
    repo_root: Path | None = None,
    strict: bool = False,
) -> tuple[FrontierNote, ...]:
    """Load all Markdown dossiers under `notes_dir` (skipping README.md and dotfiles)."""
    if not notes_dir.is_dir():
        return ()
    notes: list[FrontierNote] = []
    for entry in sorted(notes_dir.iterdir(), key=lambda p: p.name.lower()):
        if not entry.is_file() or entry.suffix.lower() != ".md":
            continue
        if entry.name.startswith(".") or entry.name.lower() == "readme.md":
            continue
        notes.append(parse_note(entry, repo_root=repo_root, strict=strict))
    return tuple(notes)


def validate_notes(notes_dir: Path, *, repo_root: Path | None = None) -> list[str]:
    """Return validation error strings for frontier/notes/*.md."""
    if not notes_dir.is_dir():
        return []
    errors: list[str] = []
    for entry in sorted(notes_dir.iterdir(), key=lambda p: p.name.lower()):
        if not entry.is_file() or entry.suffix.lower() != ".md":
            continue
        if entry.name.startswith(".") or entry.name.lower() == "readme.md":
            continue
        try:
            parse_note(entry, repo_root=repo_root, strict=True)
        except ValueError as exc:
            errors.append(str(exc))
    return errors
