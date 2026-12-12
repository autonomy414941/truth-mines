"""Zero-network worker pre-flight check against catalog, evidence, and local artifacts.

Usage from the repository root:

    python3 -B frontier/preflight.py alon-jaeger-tarsi
    python3 -B frontier/preflight.py bipartite-strong-self-permanent --json
    python3 -B frontier/preflight.py --id bipartite-strong-self-permanent --fail-on-settled
"""
from __future__ import annotations

import argparse
import csv
import json
import re
import sys
import unicodedata
from collections.abc import Mapping, Sequence
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import evidence as evidence_index
import notes_index

DEFAULT_REPO_ROOT = HERE.parent
DEFAULT_CURATED = HERE / "curated.csv"
DEFAULT_PROBLEMS = HERE / "data" / "problems.csv"
DEFAULT_EVIDENCE = HERE / "evidence.jsonl"
DEFAULT_LIMIT = 10

WARNING_ORDER: tuple[str, ...] = (
    "already_settled",
    "has_local_experiment",
    "has_frontier_note",
    "has_obstructions",
    "has_flaws",
    "drift_moved",
)

TIER_RANK: dict[str, int] = {
    "millennium": 0,
    "landmark": 1,
    "frontier": 2,
    "watch": 3,
    "catalog": 4,
}

ARTIFACT_KIND_RANK: dict[str, int] = {
    "experiment": 0,
    "lean": 1,
    "note": 2,
}

_FOLD_CHAR_MAP = str.maketrans({
    "ł": "l",
    "Ł": "l",
    "ø": "o",
    "Ø": "o",
    "đ": "d",
    "Đ": "d",
    "ß": "ss",
    "æ": "ae",
    "Æ": "ae",
    "œ": "oe",
    "Œ": "oe",
    "\u2010": "-",
    "\u2011": "-",
    "\u2012": "-",
    "\u2013": "-",
    "\u2014": "-",
    "\u2212": "-",
    "\u2018": "'",
    "\u2019": "'",
    "\u201c": '"',
    "\u201d": '"',
})
_CAMEL_SPLIT_1 = re.compile(r"([a-z0-9])([A-Z])")
_CAMEL_SPLIT_2 = re.compile(r"([A-Z]+)([A-Z][a-z])")
_NON_ALNUM_RE = re.compile(r"[^a-z0-9]+")
_SLUG_QUERY_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9_-]*$")
_REPO_REF_RE = re.compile(
    r"(?<![A-Za-z0-9_.-])"
    r"(experiments/[A-Za-z0-9_.-]+|TruthMines/[A-Za-z0-9_.-]+|"
    r"(?:frontier/notes|mining/prior-work)/[A-Za-z0-9_.-]+\.md)"
)
_STOPWORDS = frozenset({
    "a",
    "all",
    "an",
    "and",
    "are",
    "as",
    "at",
    "be",
    "bound",
    "bounds",
    "by",
    "conjecture",
    "for",
    "from",
    "in",
    "is",
    "it",
    "math",
    "non",
    "not",
    "of",
    "on",
    "or",
    "over",
    "problem",
    "the",
    "theorem",
    "to",
    "with",
})


@dataclass(frozen=True)
class LocalArtifact:
    kind: str
    path: str
    matched_by: str
    title: str = ""
    status: str = ""
    summary: str = ""
    obstructions: tuple[str, ...] = ()
    hypotheses: tuple[str, ...] = ()


@dataclass(frozen=True)
class ProblemMatch:
    id: str
    title: str
    is_curated: bool
    field: str
    tier: str
    status: str
    attention: str
    drift: str
    drift_hits: int
    drift_note: str
    evidence_date: str
    verified_at: str
    source_url: str
    boundary: str
    aliases: tuple[str, ...]
    truth_mines_path: str
    match_reason: str
    checked_results: tuple[dict[str, Any], ...]
    obstructions: tuple[dict[str, Any], ...]
    flaws: tuple[dict[str, Any], ...]
    flawed_records: tuple[str, ...]
    local_artifacts: tuple[LocalArtifact, ...]
    warnings: tuple[str, ...]

    @property
    def already_settled(self) -> bool:
        return "already_settled" in self.warnings

    @property
    def has_local_experiment(self) -> bool:
        return "has_local_experiment" in self.warnings

    @property
    def has_frontier_note(self) -> bool:
        return "has_frontier_note" in self.warnings

    @property
    def has_obstructions(self) -> bool:
        return "has_obstructions" in self.warnings

    @property
    def has_flaws(self) -> bool:
        return "has_flaws" in self.warnings

    @property
    def drift_moved(self) -> bool:
        return "drift_moved" in self.warnings


@dataclass(frozen=True)
class PreflightReport:
    queries: tuple[str, ...]
    ids: tuple[str, ...]
    matches: tuple[ProblemMatch, ...]
    local_artifacts: tuple[LocalArtifact, ...]
    warnings: tuple[str, ...]
    has_settled: bool


@dataclass(frozen=True)
class _CatalogEntry:
    id: str
    title: str
    is_curated: bool
    field: str
    tier: str
    status: str
    attention: str
    drift: str
    drift_hits: int
    drift_note: str
    evidence_date: str
    verified_at: str
    source_url: str
    boundary: str
    evidence: str
    watch_query: str
    aliases: tuple[str, ...]
    truth_mines_path: str


@dataclass(frozen=True)
class _ScannedArtifact:
    kind: str
    path: str
    stem: str
    compact: str
    spaced: str
    tokens: frozenset[str]
    title: str
    title_spaced: str
    title_tokens: frozenset[str]
    obstructions: tuple[str, ...]
    status: str = ""
    summary: str = ""
    related_compacts: frozenset[str] = frozenset()
    hypotheses: tuple[str, ...] = ()
    body_spaced: str = ""
    body_tokens: frozenset[str] = frozenset()


def fold_text(text: str) -> str:
    """Fold case, diacritics, and punctuation variants into comparable lowercase text."""
    translated = str(text or "").translate(_FOLD_CHAR_MAP)
    nfkd = unicodedata.normalize("NFKD", translated)
    stripped = "".join(ch for ch in nfkd if not unicodedata.combining(ch))
    return " ".join(stripped.lower().split())


def _split_camel(text: str) -> str:
    step = _CAMEL_SPLIT_2.sub(r"\1 \2", str(text or ""))
    return _CAMEL_SPLIT_1.sub(r"\1 \2", step)


def fold_spaced(text: str) -> str:
    return _NON_ALNUM_RE.sub(" ", fold_text(_split_camel(text))).strip()


def fold_compact(text: str) -> str:
    return _NON_ALNUM_RE.sub("", fold_text(text))


def _query_tokens(text: str) -> tuple[str, ...]:
    return tuple(
        tok
        for tok in fold_spaced(text).split()
        if len(tok) >= 2 or any(ch.isdigit() for ch in tok)
    )


def _distinctive_tokens(text: str) -> tuple[str, ...]:
    return tuple(
        tok
        for tok in fold_spaced(text).split()
        if tok not in _STOPWORDS and (len(tok) >= 3 or any(ch.isdigit() for ch in tok))
    )


def _parse_int(value: str | None) -> int:
    raw = (value or "").strip()
    if not raw:
        return 0
    try:
        return int(raw)
    except ValueError:
        return 0


def _parse_aliases(raw: str | None) -> tuple[str, ...]:
    return tuple(token.strip() for token in (raw or "").split(";") if token.strip())


def _parse_markdown_heading(path: Path) -> str:
    if not path.is_file():
        return ""
    for line in path.read_text(encoding="utf-8", errors="replace").splitlines():
        stripped = line.strip()
        if stripped.startswith("# "):
            return stripped[2:].strip()
    return ""


def _is_slug_query(query: str) -> bool:
    raw = query.strip()
    return bool(raw and ("-" in raw or "_" in raw) and _SLUG_QUERY_RE.match(raw))


def _read_note_body_text(path: Path, summary: str) -> str:
    if not path.is_file():
        return summary
    lines = path.read_text(encoding="utf-8", errors="replace").splitlines()
    if lines and lines[0].strip() == "---":
        for idx in range(1, len(lines)):
            if lines[idx].strip() == "---":
                lines = lines[idx + 1 :]
                break
    body = "\n".join(lines)
    return f"{summary}\n{body}" if summary else body


def parse_frontier_note(path: Path) -> tuple[str, tuple[str, ...]]:
    """Extract the first level-1 heading and any `## Verified obstructions` list items."""
    if not path.is_file():
        return "", ()
    parsed = notes_index.parse_note(path)
    return parsed.title, parsed.obstructions


def _load_catalog(
    curated_path: Path,
    problems_path: Path | None,
) -> list[_CatalogEntry]:
    problems_rows: list[dict[str, str]] = []
    problems_by_id: dict[str, dict[str, str]] = {}
    if problems_path is not None and problems_path.is_file():
        with problems_path.open("r", encoding="utf-8", newline="") as handle:
            for row in csv.DictReader(handle):
                raw_id = (row.get("id") or "").strip()
                if not raw_id:
                    continue
                problems_rows.append(row)
                problems_by_id[raw_id.lower()] = row

    entries: list[_CatalogEntry] = []
    curated_ids: set[str] = set()
    with curated_path.open("r", encoding="utf-8", newline="") as handle:
        for row in csv.DictReader(handle):
            raw_id = (row.get("id") or "").strip()
            if not raw_id:
                continue
            id_lower = raw_id.lower()
            curated_ids.add(id_lower)
            prob = problems_by_id.get(id_lower, {})
            drift = (prob.get("drift") or "").strip().lower() or "unchecked"
            drift_hits = _parse_int(prob.get("drift_hits"))
            drift_note = (prob.get("drift_note") or "").strip()
            truth_mines_path = (prob.get("truth_mines_path") or "").strip()
            entries.append(
                _CatalogEntry(
                    id=raw_id,
                    title=(row.get("title") or "").strip(),
                    is_curated=True,
                    field=(row.get("field") or "").strip(),
                    tier=(row.get("tier") or "").strip().lower(),
                    status=(row.get("status") or "").strip().lower(),
                    attention=(row.get("attention") or "").strip().lower(),
                    drift=drift,
                    drift_hits=drift_hits,
                    drift_note=drift_note,
                    evidence_date=(row.get("evidence_date") or "").strip(),
                    verified_at=(row.get("verified_at") or "").strip(),
                    source_url=(row.get("source_url") or "").strip(),
                    boundary=(row.get("boundary") or "").strip(),
                    evidence=(row.get("evidence") or "").strip(),
                    watch_query=(row.get("watch_query") or "").strip(),
                    aliases=_parse_aliases(row.get("aliases")),
                    truth_mines_path=truth_mines_path,
                )
            )

    for row in problems_rows:
        raw_id = (row.get("id") or "").strip()
        if not raw_id or raw_id.lower() in curated_ids:
            continue
        entries.append(
            _CatalogEntry(
                id=raw_id,
                title=(row.get("title") or "").strip(),
                is_curated=False,
                field=(row.get("field") or "").strip(),
                tier=(row.get("tier") or "catalog").strip().lower() or "catalog",
                status=(row.get("status") or "").strip().lower(),
                attention=(row.get("attention") or "").strip().lower(),
                drift=(row.get("drift") or "").strip().lower() or "unchecked",
                drift_hits=_parse_int(row.get("drift_hits")),
                drift_note=(row.get("drift_note") or "").strip(),
                evidence_date=(row.get("evidence_date") or "").strip(),
                verified_at=(row.get("verified_at") or "").strip(),
                source_url=(row.get("source_url") or "").strip(),
                boundary=(row.get("boundary") or "").strip(),
                evidence=(row.get("evidence") or "").strip(),
                watch_query="",
                aliases=(),
                truth_mines_path=(row.get("truth_mines_path") or "").strip(),
            )
        )
    return entries


def _load_evidence_projection(
    entries: Sequence[_CatalogEntry],
    evidence_path: Path | None,
) -> dict[str, Any]:
    catalog = {
        entry.id: {"id": entry.id, "status": entry.status, "boundary": entry.boundary}
        for entry in entries
    }
    if evidence_path is None or not evidence_path.is_file():
        return evidence_index.project(catalog, [])
    records = [
        json.loads(line)
        for line in evidence_path.read_text(encoding="utf-8").splitlines()
        if line.strip()
    ]
    return evidence_index.project(catalog, records)


def _scan_repo_artifacts(repo_root: Path | None) -> list[_ScannedArtifact]:
    if repo_root is None or not repo_root.is_dir():
        return []
    artifacts: list[_ScannedArtifact] = []

    experiments_dir = repo_root / "experiments"
    if experiments_dir.is_dir():
        for entry in sorted(experiments_dir.iterdir()):
            if not entry.is_dir() or entry.name.startswith("."):
                continue
            title = _parse_markdown_heading(entry / "README.md")
            spaced = fold_spaced(entry.name)
            title_spaced = fold_spaced(title)
            artifacts.append(
                _ScannedArtifact(
                    kind="experiment",
                    path=f"experiments/{entry.name}",
                    stem=entry.name,
                    compact=fold_compact(entry.name),
                    spaced=spaced,
                    tokens=frozenset(spaced.split()),
                    title=title,
                    title_spaced=title_spaced,
                    title_tokens=frozenset(title_spaced.split()),
                    obstructions=(),
                )
            )

    tm_dir = repo_root / "TruthMines"
    if tm_dir.is_dir():
        for entry in sorted(tm_dir.iterdir()):
            if entry.name.startswith("."):
                continue
            if entry.is_dir():
                rel_path = f"TruthMines/{entry.name}"
                stem = entry.name
                title = _parse_markdown_heading(entry / "README.md")
            elif entry.is_file() and entry.suffix == ".lean":
                rel_path = f"TruthMines/{entry.name}"
                stem = entry.stem
                title = ""
            else:
                continue
            spaced = fold_spaced(stem)
            title_spaced = fold_spaced(title)
            artifacts.append(
                _ScannedArtifact(
                    kind="lean",
                    path=rel_path,
                    stem=stem,
                    compact=fold_compact(stem),
                    spaced=spaced,
                    tokens=frozenset(spaced.split()),
                    title=title,
                    title_spaced=title_spaced,
                    title_tokens=frozenset(title_spaced.split()),
                    obstructions=(),
                )
            )

    notes_dir = repo_root / "frontier" / "notes"
    if notes_dir.is_dir():
        for parsed in notes_index.load_notes(notes_dir, repo_root=repo_root):
            spaced = fold_spaced(parsed.slug)
            title_spaced = fold_spaced(parsed.title)
            related_compacts = frozenset(fold_compact(rel) for rel in parsed.related if fold_compact(rel))
            body_spaced = fold_spaced(_read_note_body_text(repo_root / parsed.path, parsed.summary))
            artifacts.append(
                _ScannedArtifact(
                    kind="note",
                    path=parsed.path,
                    stem=parsed.slug,
                    compact=fold_compact(parsed.slug),
                    spaced=spaced,
                    tokens=frozenset(spaced.split()),
                    title=parsed.title,
                    title_spaced=title_spaced,
                    title_tokens=frozenset(title_spaced.split()),
                    obstructions=parsed.obstructions,
                    status=parsed.status,
                    summary=parsed.summary,
                    related_compacts=related_compacts,
                    hypotheses=parsed.hypotheses,
                    body_spaced=body_spaced,
                    body_tokens=frozenset(body_spaced.split()),
                )
            )

    return artifacts


def _to_local_artifact(scanned: _ScannedArtifact, matched_by: str) -> LocalArtifact:
    return LocalArtifact(
        kind=scanned.kind,
        path=scanned.path,
        matched_by=matched_by,
        title=scanned.title,
        status=scanned.status,
        summary=scanned.summary,
        obstructions=scanned.obstructions,
        hypotheses=scanned.hypotheses,
    )


def _score_query_against_entry(entry: _CatalogEntry, query: str) -> tuple[int, str] | None:
    q_folded = fold_text(query)
    q_spaced = fold_spaced(query)
    q_compact = fold_compact(query)
    if not q_folded or not q_compact:
        return None

    id_folded = fold_text(entry.id)
    id_spaced = fold_spaced(entry.id)
    id_compact = fold_compact(entry.id)
    if q_folded == id_folded or q_compact == id_compact:
        return (0, "exact_id")

    alias_folded = [fold_text(alias) for alias in entry.aliases]
    alias_spaced = [fold_spaced(alias) for alias in entry.aliases]
    alias_compact = [fold_compact(alias) for alias in entry.aliases]
    if any(q_folded == af or q_compact == ac for af, ac in zip(alias_folded, alias_compact)):
        return (1, "exact_alias")

    if (
        q_folded in id_folded
        or (q_spaced and q_spaced in id_spaced)
        or any(q_folded in af or (q_spaced and q_spaced in asp) for af, asp in zip(alias_folded, alias_spaced))
    ):
        return (2, "id_or_alias_substring")

    title_folded = fold_text(entry.title)
    title_spaced = fold_spaced(entry.title)
    if q_folded in title_folded or (q_spaced and q_spaced in title_spaced):
        return (3, "title_substring")

    raw_stripped = query.strip()
    is_slug_query = " " not in raw_stripped and ("-" in raw_stripped or "_" in raw_stripped)
    tokens = _query_tokens(query)
    header_spaced = " ".join(part for part in (id_spaced, *alias_spaced, title_spaced) if part)
    header_tokens = set(header_spaced.split())
    if (
        not is_slug_query
        and tokens
        and all(tok in header_tokens or (len(tok) >= 4 and tok in header_spaced) for tok in tokens)
    ):
        return (4, "title_tokens")

    body_text = " ".join(part for part in (entry.watch_query, entry.boundary, entry.evidence) if part)
    body_folded = fold_text(body_text)
    body_spaced = fold_spaced(body_text)
    if len(q_compact) >= 3 and (q_folded in body_folded or (q_spaced and q_spaced in body_spaced)):
        return (5, "text_substring")

    distinctive = _distinctive_tokens(query)
    if not is_slug_query and len(distinctive) >= 2:
        full_spaced = f"{header_spaced} {body_spaced}".strip()
        full_tokens = set(full_spaced.split())
        if all(tok in full_tokens or (len(tok) >= 4 and tok in full_spaced) for tok in distinctive):
            return (6, "text_tokens")

    return None


def _matches_exact_id_or_alias(entry: _CatalogEntry, target_id: str) -> str | None:
    q_folded = fold_text(target_id)
    q_compact = fold_compact(target_id)
    if not q_folded:
        return None
    if q_folded == fold_text(entry.id) or (q_compact and q_compact == fold_compact(entry.id)):
        return "exact_id"
    for alias in entry.aliases:
        if q_folded == fold_text(alias) or (q_compact and q_compact == fold_compact(alias)):
            return "exact_alias"
    return None


def _evidence_for_problem(
    problem_id: str,
    projection: Mapping[str, Any],
) -> tuple[
    tuple[dict[str, Any], ...],
    tuple[dict[str, Any], ...],
    tuple[dict[str, Any], ...],
    tuple[str, ...],
]:
    id_lower = problem_id.lower()
    prefix_lower = f"{id_lower}:"
    cases = projection.get("cases", {})
    matching_case_ids = [
        case_id
        for case_id in sorted(cases)
        if case_id.lower() == id_lower or case_id.lower().startswith(prefix_lower)
    ]

    checked_results: list[dict[str, Any]] = []
    obstructions: list[dict[str, Any]] = []
    flaws: list[dict[str, Any]] = []
    flawed_ids: set[str] = set()

    for case_id in matching_case_ids:
        case_data = cases[case_id]
        for record in case_data.get("checked_results", ()):
            if record.get("flawed"):
                flawed_ids.add(record["id"])
                continue
            if record.get("checked") and record.get("claim") not in {"obstruction", "flaw"}:
                checked_results.append(dict(record))
        for record in case_data.get("obstructions", ()):
            obstructions.append(dict(record))
        for record in case_data.get("flaws", ()):
            flaws.append(dict(record))

    for rec_id in projection.get("flawed_records", ()):
        rec_lower = rec_id.lower()
        if rec_lower == id_lower or rec_lower.startswith(prefix_lower):
            flawed_ids.add(rec_id)

    return (
        tuple(checked_results),
        tuple(obstructions),
        tuple(flaws),
        tuple(sorted(flawed_ids)),
    )


def _match_artifacts_for_entry(
    entry: _CatalogEntry,
    attached_records: Sequence[Mapping[str, Any]],
    scanned_artifacts: Sequence[_ScannedArtifact],
    repo_root: Path | None,
) -> tuple[LocalArtifact, ...]:
    by_path = {item.path: item for item in scanned_artifacts}
    by_path_lower = {item.path.lower(): item for item in scanned_artifacts}
    matched: dict[str, LocalArtifact] = {}

    def add_path(rel_path: str, matched_by: str) -> None:
        cleaned = rel_path.strip().strip("/")
        if not cleaned:
            return
        if cleaned.startswith("mining/prior-work/"):
            migrated = "frontier/notes/" + cleaned.removeprefix("mining/prior-work/")
            if migrated in by_path or migrated.lower() in by_path_lower or (
                repo_root is not None and (repo_root / migrated).exists()
            ):
                cleaned = migrated
        scanned = by_path.get(cleaned) or by_path_lower.get(cleaned.lower())
        if scanned is not None:
            matched.setdefault(scanned.path, _to_local_artifact(scanned, matched_by))
            return
        if repo_root is not None and (repo_root / cleaned).exists():
            if cleaned.startswith("experiments/"):
                kind = "experiment"
            elif cleaned.startswith("TruthMines/"):
                kind = "lean"
            elif cleaned.startswith("frontier/notes/"):
                kind = "note"
            else:
                return
            if kind == "note":
                parsed = notes_index.parse_note(repo_root / cleaned, repo_root=repo_root)
                matched.setdefault(
                    cleaned,
                    LocalArtifact(
                        kind=kind,
                        path=cleaned,
                        matched_by=matched_by,
                        title=parsed.title,
                        status=parsed.status,
                        summary=parsed.summary,
                        obstructions=parsed.obstructions,
                        hypotheses=parsed.hypotheses,
                    ),
                )
            else:
                matched.setdefault(
                    cleaned,
                    LocalArtifact(kind=kind, path=cleaned, matched_by=matched_by),
                )

    if entry.truth_mines_path:
        add_path(entry.truth_mines_path, "truth_mines_path")

    id_compact = fold_compact(entry.id)
    alias_compacts = {fold_compact(alias) for alias in entry.aliases if fold_compact(alias)}
    for item in scanned_artifacts:
        if item.compact and item.compact == id_compact:
            matched.setdefault(item.path, _to_local_artifact(item, "id"))
        elif item.compact and item.compact in alias_compacts:
            matched.setdefault(item.path, _to_local_artifact(item, "alias"))
        elif id_compact and id_compact in item.related_compacts:
            matched.setdefault(item.path, _to_local_artifact(item, "related"))

    ref_sources = [entry.evidence, entry.boundary, entry.source_url]
    for record in attached_records:
        for field in ("source", "check", "locator"):
            val = record.get(field)
            if isinstance(val, str) and val:
                ref_sources.append(val)
    for text in ref_sources:
        for match in _REPO_REF_RE.finditer(text):
            add_path(match.group(1), "evidence_ref")

    matched_exp_compacts = {
        fold_compact(Path(art.path).name)
        for art in matched.values()
        if art.kind == "experiment"
    }
    matched_lean_compacts = {
        fold_compact(Path(art.path).stem)
        for art in matched.values()
        if art.kind == "lean"
    }
    if matched_exp_compacts or matched_lean_compacts:
        for item in scanned_artifacts:
            if item.kind == "lean" and item.compact in matched_exp_compacts:
                matched.setdefault(item.path, _to_local_artifact(item, "companion"))
            elif item.kind == "experiment" and item.compact in matched_lean_compacts:
                matched.setdefault(item.path, _to_local_artifact(item, "companion"))

    return tuple(
        sorted(
            matched.values(),
            key=lambda art: (ARTIFACT_KIND_RANK.get(art.kind, 99), art.path),
        )
    )


def _artifact_matches_query(
    item: _ScannedArtifact,
    query: str,
    *,
    allow_body: bool = True,
) -> str | None:
    q_compact = fold_compact(query)
    q_spaced = fold_spaced(query)
    if not q_compact:
        return None
    if q_compact == item.compact or q_compact in item.related_compacts:
        return "query"

    search_spaced = item.spaced if item.kind != "note" else f"{item.spaced} {item.title_spaced}".strip()
    search_tokens = item.tokens if item.kind != "note" else (item.tokens | item.title_tokens)

    if len(q_spaced) >= 4 and q_spaced in search_spaced:
        return "query"

    tokens = _distinctive_tokens(query)
    if tokens and not (len(tokens) == 1 and len(tokens[0]) < 4):
        if all(
            tok in search_tokens or (len(tok) >= 5 and tok in search_spaced)
            for tok in tokens
        ):
            return "query"

    if allow_body and item.kind == "note" and item.body_spaced and not _is_slug_query(query):
        if " " in q_spaced and len(q_spaced) >= 6 and q_spaced in item.body_spaced:
            return "note_text"
        if (
            len(tokens) >= 2
            and any(len(tok) >= 4 for tok in tokens)
            and all(
                tok in item.body_tokens or (len(tok) >= 5 and tok in item.body_spaced)
                for tok in tokens
            )
        ):
            return "note_text"

    return None


def _compute_warnings(
    *,
    status: str,
    drift: str,
    truth_mines_path: str,
    obstructions: Sequence[Mapping[str, Any]],
    flaws: Sequence[Mapping[str, Any]],
    flawed_records: Sequence[str],
    local_artifacts: Sequence[LocalArtifact],
) -> tuple[str, ...]:
    active: set[str] = set()
    if status == "settled":
        active.add("already_settled")
    if truth_mines_path or any(art.kind in {"experiment", "lean"} for art in local_artifacts):
        active.add("has_local_experiment")
    if any(art.kind == "note" for art in local_artifacts):
        active.add("has_frontier_note")
    if obstructions or any(art.kind == "note" and art.obstructions for art in local_artifacts):
        active.add("has_obstructions")
    if flaws or flawed_records:
        active.add("has_flaws")
    if drift == "moved":
        active.add("drift_moved")
    return tuple(flag for flag in WARNING_ORDER if flag in active)


def run_preflight(
    queries: Sequence[str] = (),
    *,
    ids: Sequence[str] = (),
    curated_path: Path = DEFAULT_CURATED,
    problems_path: Path | None = DEFAULT_PROBLEMS,
    evidence_path: Path | None = DEFAULT_EVIDENCE,
    repo_root: Path | None = DEFAULT_REPO_ROOT,
    limit: int | None = DEFAULT_LIMIT,
) -> PreflightReport:
    """Run a zero-network pre-flight check and return a typed PreflightReport."""
    if limit is not None and limit < 0:
        raise ValueError("limit must be non-negative or None")

    clean_queries = tuple(q.strip() for q in queries if q and q.strip())
    clean_ids = tuple(i.strip() for i in ids if i and i.strip())

    entries = _load_catalog(curated_path, problems_path)
    projection = _load_evidence_projection(entries, evidence_path)
    scanned_artifacts = _scan_repo_artifacts(repo_root)

    joined_query = " ".join(clean_queries) if len(clean_queries) > 1 else ""
    ranked_entries: list[tuple[tuple[Any, ...], str, _CatalogEntry]] = []

    for entry in entries:
        id_reason: str | None = None
        for target_id in clean_ids:
            reason = _matches_exact_id_or_alias(entry, target_id)
            if reason is not None:
                id_reason = reason if id_reason != "exact_id" else id_reason

        joined_match = _score_query_against_entry(entry, joined_query) if joined_query else None
        per_query_matches = [
            match
            for query in clean_queries
            if (match := _score_query_against_entry(entry, query)) is not None
        ]

        if id_reason is None and joined_match is None and not per_query_matches:
            continue

        if id_reason is not None:
            best_score = 0 if id_reason == "exact_id" else 1
            best_reason = id_reason
        else:
            candidates = ([joined_match] if joined_match is not None else []) + per_query_matches
            best_score, best_reason = min(candidates, key=lambda item: item[0])

        rank_key = (
            0 if (id_reason is not None or best_score <= 1) else 1,
            0 if joined_match is not None else 1,
            -len(per_query_matches),
            best_score,
            0 if entry.is_curated else 1,
            TIER_RANK.get(entry.tier, len(TIER_RANK)),
            entry.id,
        )
        ranked_entries.append((rank_key, best_reason, entry))

    ranked_entries.sort(key=lambda item: item[0])
    if limit is not None:
        ranked_entries = ranked_entries[:limit]

    matches: list[ProblemMatch] = []
    all_artifacts_by_path: dict[str, LocalArtifact] = {}

    for _, reason, entry in ranked_entries:
        checked_results, obstructions, flaws, flawed_records = _evidence_for_problem(
            entry.id,
            projection,
        )
        attached_records = (*checked_results, *obstructions, *flaws)
        local_artifacts = _match_artifacts_for_entry(
            entry,
            attached_records,
            scanned_artifacts,
            repo_root,
        )
        for art in local_artifacts:
            all_artifacts_by_path.setdefault(art.path, art)

        warnings = _compute_warnings(
            status=entry.status,
            drift=entry.drift,
            truth_mines_path=entry.truth_mines_path,
            obstructions=obstructions,
            flaws=flaws,
            flawed_records=flawed_records,
            local_artifacts=local_artifacts,
        )
        matches.append(
            ProblemMatch(
                id=entry.id,
                title=entry.title,
                is_curated=entry.is_curated,
                field=entry.field,
                tier=entry.tier,
                status=entry.status,
                attention=entry.attention,
                drift=entry.drift,
                drift_hits=entry.drift_hits,
                drift_note=entry.drift_note,
                evidence_date=entry.evidence_date,
                verified_at=entry.verified_at,
                source_url=entry.source_url,
                boundary=entry.boundary,
                aliases=entry.aliases,
                truth_mines_path=entry.truth_mines_path,
                match_reason=reason,
                checked_results=checked_results,
                obstructions=obstructions,
                flaws=flaws,
                flawed_records=flawed_records,
                local_artifacts=local_artifacts,
                warnings=warnings,
            )
        )

    artifact_queries: list[tuple[str, bool]] = [(target_id, False) for target_id in clean_ids]
    artifact_queries.extend((q, True) for q in clean_queries)
    if joined_query:
        artifact_queries.append((joined_query, True))
    for item in scanned_artifacts:
        if item.path in all_artifacts_by_path:
            continue
        matched_by: str | None = None
        for q, allow_body in artifact_queries:
            reason = _artifact_matches_query(item, q, allow_body=allow_body)
            if reason == "query":
                matched_by = "query"
                break
            if reason is not None and matched_by is None:
                matched_by = reason
        if matched_by is not None:
            all_artifacts_by_path[item.path] = _to_local_artifact(item, matched_by)

    all_local_artifacts = tuple(
        sorted(
            all_artifacts_by_path.values(),
            key=lambda art: (ARTIFACT_KIND_RANK.get(art.kind, 99), art.path),
        )
    )

    top_warnings: set[str] = set()
    for match in matches:
        top_warnings.update(match.warnings)
    if any(art.kind in {"experiment", "lean"} for art in all_local_artifacts):
        top_warnings.add("has_local_experiment")
    if any(art.kind == "note" for art in all_local_artifacts):
        top_warnings.add("has_frontier_note")
    if any(art.kind == "note" and art.obstructions for art in all_local_artifacts):
        top_warnings.add("has_obstructions")

    has_settled = any(
        match.is_curated and match.status == "settled"
        for match in matches
    )

    return PreflightReport(
        queries=clean_queries,
        ids=clean_ids,
        matches=tuple(matches),
        local_artifacts=all_local_artifacts,
        warnings=tuple(flag for flag in WARNING_ORDER if flag in top_warnings),
        has_settled=has_settled,
    )


def _truncate(text: str, limit: int = 220) -> str:
    collapsed = " ".join(str(text or "").split())
    if len(collapsed) <= limit:
        return collapsed
    cut = collapsed[: limit - 3].rsplit(" ", 1)[0]
    return f"{cut}..." if cut else collapsed[: limit - 3] + "..."


def format_markdown(report: PreflightReport) -> str:
    """Render a concise Markdown pre-flight report."""
    lines: list[str] = ["# Pre-flight Report", ""]
    if report.queries:
        lines.append(f"- **Queries:** {', '.join(f'`{q}`' for q in report.queries)}")
    if report.ids:
        lines.append(f"- **IDs:** {', '.join(f'`{i}`' for i in report.ids)}")
    lines.append(f"- **Matches:** {len(report.matches)}")
    warnings_text = ", ".join(f"`{w}`" for w in report.warnings) if report.warnings else "none"
    lines.append(f"- **Warnings:** {warnings_text}")

    if not report.matches:
        lines.extend(["", "No matching problems found in catalog."])

    attached_paths: set[str] = set()
    for index, match in enumerate(report.matches, start=1):
        scope_label = "curated" if match.is_curated else "catalog"
        lines.extend(["", f"## {index}. `{match.id}` — {match.title or '(untitled)'}"])
        hit_label = "1 hit" if match.drift_hits == 1 else f"{match.drift_hits} hits"
        lines.append(
            f"- **Catalog:** {scope_label} | {match.field or '-'} | {match.tier or '-'} | "
            f"status=`{match.status or '-'}` | attention=`{match.attention or '-'}` | "
            f"drift=`{match.drift}` ({hit_label}) | match=`{match.match_reason}`"
        )
        if match.boundary:
            lines.append(f"- **Boundary:** {_truncate(match.boundary, 280)}")
        if match.evidence_date or match.verified_at:
            lines.append(
                f"- **Dates:** evidence=`{match.evidence_date or '-'}` | verified=`{match.verified_at or '-'}`"
            )
        if match.truth_mines_path:
            lines.append(f"- **Truth Mines Path:** `{match.truth_mines_path}`")
        match_warnings = ", ".join(f"`{w}`" for w in match.warnings) if match.warnings else "none"
        lines.append(f"- **Warnings:** {match_warnings}")
        if match.drift_note:
            lines.append(f"- **Drift Note:** {_truncate(match.drift_note, 220)}")

        if match.checked_results:
            lines.append(f"- **Checked Results ({len(match.checked_results)}):**")
            for rec in match.checked_results:
                bound = ""
                if "direction" in rec and "value" in rec:
                    qty = rec.get("quantity", "")
                    bound = f" [{qty} {rec['direction']} {rec['value']}]"
                lines.append(
                    f"  - `{rec['id']}` (`{rec['claim']}`){bound}: \"{_truncate(rec['quote'], 180)}\""
                )

        if match.obstructions:
            lines.append(f"- **Obstructions ({len(match.obstructions)}):**")
            for rec in match.obstructions:
                lines.append(
                    f"  - `{rec['case']}` (`{rec['check']}`): \"{_truncate(rec['quote'], 180)}\""
                )

        if match.flaws:
            lines.append(f"- **Flaws ({len(match.flaws)}):**")
            for rec in match.flaws:
                target = f" supersedes `{rec['supersedes']}`" if rec.get("supersedes") else ""
                lines.append(
                    f"  - `{rec['case']}`{target} (`{rec['check']}`): \"{_truncate(rec['quote'], 180)}\""
                )

        if match.flawed_records:
            lines.append(
                f"- **Flawed Records:** {', '.join(f'`{rid}`' for rid in match.flawed_records)}"
            )

        if match.local_artifacts:
            lines.append(f"- **Local Artifacts ({len(match.local_artifacts)}):**")
            for art in match.local_artifacts:
                attached_paths.add(art.path)
                status_suffix = f" [{art.status}]" if art.status else ""
                title_suffix = f" — {art.title}" if art.title else ""
                lines.append(f"  - `{art.kind}`{status_suffix}: `{art.path}`{title_suffix} (`{art.matched_by}`)")
                if art.summary:
                    lines.append(f"    - Summary: {_truncate(art.summary, 220)}")
                for bullet in art.obstructions:
                    lines.append(f"    - Obstruction: {_truncate(bullet, 200)}")
                for bullet in art.hypotheses:
                    lines.append(f"    - Hypothesis: {_truncate(bullet, 200)}")

    extra_artifacts = [art for art in report.local_artifacts if art.path not in attached_paths]
    if extra_artifacts:
        lines.extend(["", f"## Local Artifacts Matched by Query ({len(extra_artifacts)})"])
        for art in extra_artifacts:
            status_suffix = f" [{art.status}]" if art.status else ""
            title_suffix = f" — {art.title}" if art.title else ""
            lines.append(f"- `{art.kind}`{status_suffix}: `{art.path}`{title_suffix} (`{art.matched_by}`)")
            if art.summary:
                lines.append(f"  - Summary: {_truncate(art.summary, 220)}")
            for bullet in art.obstructions:
                lines.append(f"  - Obstruction: {_truncate(bullet, 200)}")
            for bullet in art.hypotheses:
                lines.append(f"  - Hypothesis: {_truncate(bullet, 200)}")

    return "\n".join(lines)


def _non_negative_int(value: str) -> int:
    try:
        parsed = int(value)
    except ValueError as exc:
        raise argparse.ArgumentTypeError(f"invalid integer value: {value!r}") from exc
    if parsed < 0:
        raise argparse.ArgumentTypeError("--limit must be >= 0")
    return parsed


def _build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Zero-network worker pre-flight check against catalog, evidence, and local repo artifacts."
    )
    parser.add_argument("queries", nargs="*", metavar="QUERY", help="Free-text or slug queries to match.")
    parser.add_argument("--id", action="append", default=[], dest="ids", metavar="PROBLEM_ID",
                        help="Exact problem ID (or alias) to inspect; may be passed multiple times.")
    parser.add_argument("--curated", type=Path, default=DEFAULT_CURATED)
    parser.add_argument("--problems", type=Path, default=DEFAULT_PROBLEMS)
    parser.add_argument("--evidence", type=Path, default=DEFAULT_EVIDENCE)
    parser.add_argument("--repo-root", type=Path, default=DEFAULT_REPO_ROOT)
    parser.add_argument("--limit", type=_non_negative_int, default=DEFAULT_LIMIT)
    parser.add_argument("--json", action="store_true", dest="as_json")
    parser.add_argument(
        "--fail-on-settled",
        action="store_true",
        help="Exit with code 2 when any matched curated problem has status 'settled'.",
    )
    return parser


def main(argv: Sequence[str] | None = None) -> int:
    parser = _build_parser()
    args = parser.parse_args(argv)
    if not args.queries and not args.ids:
        parser.error("provide at least one QUERY or --id PROBLEM_ID")

    report = run_preflight(
        args.queries,
        ids=args.ids,
        curated_path=args.curated,
        problems_path=args.problems,
        evidence_path=args.evidence,
        repo_root=args.repo_root,
        limit=None if args.limit == 0 else args.limit,
    )
    if args.as_json:
        print(json.dumps(asdict(report), indent=2, ensure_ascii=False))
    else:
        print(format_markdown(report))
    if args.fail_on_settled and report.has_settled:
        return 2
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
