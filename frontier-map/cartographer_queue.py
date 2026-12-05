"""Read-only Cartographer work queue across the four frontier-map responsibilities.

Usage from the repository root:

    python3 -B frontier-map/cartographer_queue.py
    python3 -B frontier-map/cartographer_queue.py --limit 5
    python3 -B frontier-map/cartographer_queue.py --responsibility negative_knowledge --limit 0
    python3 -B frontier-map/cartographer_queue.py --json --limit 3
"""
from __future__ import annotations

import argparse
import csv
import datetime
import json
import re
from collections import Counter
from collections.abc import Collection, Sequence
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
DEFAULT_REPO_ROOT = HERE.parent

RESPONSIBILITY_KINDS: tuple[str, ...] = (
    "truth_boundary",
    "negative_knowledge",
    "implication_graph",
    "editorial_consistency",
)

RESPONSIBILITY_TITLES: dict[str, str] = {
    "truth_boundary": "Truth and verification boundary",
    "negative_knowledge": "Negative knowledge",
    "implication_graph": "Implication graph",
    "editorial_consistency": "Editorial consistency",
}

HIGH_PRIORITY_TIERS: frozenset[str] = frozenset({"millennium", "landmark"})
OPEN_OR_BOUNDED_STATUSES: frozenset[str] = frozenset({"open", "bounded"})
NEGATIVE_CLAIMS: frozenset[str] = frozenset({"obstruction", "flaw"})
LOW_COVERAGE_TIERS: frozenset[str] = frozenset({"blind_spot", "low"})

MIN_CURATED_PER_FIELD = 10
MIN_LANDMARKS_PER_FIELD = 3
DEFAULT_FRESHNESS_DAYS = 30
DEFAULT_LIMIT = 10

_ISO_DATE_RE = re.compile(r"^\d{4}-\d{2}-\d{2}$")
_PRIOR_WORK_SOURCE_RE = re.compile(r"mining/prior-work/([^/\s?#@]+)", re.I)
_NEGATIVE_PROSE_RE = re.compile(r"\b(?:gate\s+holds?|obstructions?|flaws?)\b", re.I)


@dataclass(frozen=True)
class QueueItem:
    responsibility: str
    priority: int
    target_id: str
    reason: str
    action: str
    source_path: str = ""


@dataclass(frozen=True)
class CartographerAgenda:
    generated_at: str
    summary: dict[str, int]
    items_by_responsibility: dict[str, list[QueueItem]]


@dataclass(frozen=True)
class _CuratedRow:
    id: str
    title: str
    field: str
    tier: str
    status: str
    verification: str
    attention: str
    evidence: str
    evidence_date: str
    verified_at: str
    source_url: str
    aliases: tuple[str, ...]


@dataclass(frozen=True)
class _DriftState:
    drift: str
    drift_hits: int


@dataclass(frozen=True)
class _LandscapeField:
    field_code: str
    field_name: str
    coverage_tier: str


@dataclass(frozen=True)
class _EvidenceIndex:
    records_total: int
    results_total: int
    implication_edges_total: int
    result_counts: dict[str, int]
    any_record_counts: dict[str, int]
    negative_counts: dict[str, int]
    negative_claim_bases: frozenset[str]
    implication_bases: frozenset[str]
    referenced_prior_work_slugs: frozenset[str]


@dataclass(frozen=True)
class _PriorWorkNote:
    slug: str
    rel_path: str


def _parse_iso_date(value: str) -> datetime.date | None:
    cleaned = value.strip()
    if not _ISO_DATE_RE.match(cleaned):
        return None
    try:
        return datetime.date.fromisoformat(cleaned)
    except ValueError:
        return None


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


def _extract_prior_work_slugs(source: str) -> set[str]:
    slugs: set[str] = set()
    for match in _PRIOR_WORK_SOURCE_RE.finditer(source):
        token = match.group(1).strip().rstrip(".,;)")
        if token.lower().endswith(".md"):
            token = token[:-3]
        if token:
            slugs.add(token.lower())
    return slugs


def _resolve_base_id(case: object, curated_lower_ids: Collection[str]) -> str:
    if not isinstance(case, str):
        return ""
    candidate = case.strip()
    if not candidate:
        return ""
    probe = candidate
    while probe:
        if probe.lower() in curated_lower_ids:
            return probe.lower()
        probe = probe.rpartition(":")[0]
    return candidate.partition(":")[0].strip().lower()


def _load_curated(curated_path: Path) -> list[_CuratedRow]:
    rows: list[_CuratedRow] = []
    with curated_path.open("r", encoding="utf-8", newline="") as handle:
        for raw in csv.DictReader(handle):
            problem_id = (raw.get("id") or "").strip()
            if not problem_id:
                continue
            rows.append(
                _CuratedRow(
                    id=problem_id,
                    title=(raw.get("title") or "").strip(),
                    field=(raw.get("field") or "").strip(),
                    tier=(raw.get("tier") or "").strip().lower(),
                    status=(raw.get("status") or "").strip().lower(),
                    verification=(raw.get("verification") or "").strip().lower(),
                    attention=(raw.get("attention") or "").strip().lower(),
                    evidence=(raw.get("evidence") or "").strip(),
                    evidence_date=(raw.get("evidence_date") or "").strip(),
                    verified_at=(raw.get("verified_at") or "").strip(),
                    source_url=(raw.get("source_url") or "").strip(),
                    aliases=_parse_aliases(raw.get("aliases")),
                )
            )
    return rows


def _load_problems_drift(problems_path: Path) -> dict[str, _DriftState]:
    if not problems_path.is_file():
        return {}
    states: dict[str, _DriftState] = {}
    with problems_path.open("r", encoding="utf-8", newline="") as handle:
        for raw in csv.DictReader(handle):
            problem_id = (raw.get("id") or "").strip().lower()
            if not problem_id:
                continue
            drift = (raw.get("drift") or "").strip().lower() or "unchecked"
            states[problem_id] = _DriftState(
                drift=drift,
                drift_hits=_parse_int(raw.get("drift_hits")),
            )
    return states


def _load_landscape(landscape_path: Path) -> dict[str, _LandscapeField]:
    if not landscape_path.is_file():
        return {}
    fields: dict[str, _LandscapeField] = {}
    with landscape_path.open("r", encoding="utf-8", newline="") as handle:
        for raw in csv.DictReader(handle):
            code = (raw.get("field_code") or "").strip()
            if not code:
                continue
            fields[code] = _LandscapeField(
                field_code=code,
                field_name=(raw.get("field_name") or "").strip(),
                coverage_tier=(raw.get("coverage_tier") or "").strip().lower(),
            )
    return fields


def _load_evidence_index(
    evidence_path: Path,
    curated_lower_ids: Collection[str],
) -> _EvidenceIndex:
    if not evidence_path.is_file():
        return _EvidenceIndex(
            records_total=0,
            results_total=0,
            implication_edges_total=0,
            result_counts={},
            any_record_counts={},
            negative_counts={},
            negative_claim_bases=frozenset(),
            implication_bases=frozenset(),
            referenced_prior_work_slugs=frozenset(),
        )

    records_total = 0
    results_total = 0
    implication_edges_total = 0
    result_counts: Counter[str] = Counter()
    any_record_counts: Counter[str] = Counter()
    negative_counts: Counter[str] = Counter()
    negative_claim_bases: set[str] = set()
    implication_bases: set[str] = set()
    referenced_prior_work_slugs: set[str] = set()

    with evidence_path.open("r", encoding="utf-8") as handle:
        for lineno, raw_line in enumerate(handle, start=1):
            stripped = raw_line.strip()
            if not stripped:
                continue
            try:
                record = json.loads(stripped)
            except json.JSONDecodeError as exc:
                raise ValueError(
                    f"Invalid JSON in {evidence_path} line {lineno}: {exc}"
                ) from exc
            if not isinstance(record, dict):
                raise ValueError(
                    f"Expected JSON object in {evidence_path} line {lineno}"
                )

            records_total += 1
            source = str(record.get("source") or "").strip()
            prior_work_slugs = _extract_prior_work_slugs(source)
            referenced_prior_work_slugs.update(prior_work_slugs)
            has_prior_work_source = (
                bool(prior_work_slugs) or "mining/prior-work/" in source.lower()
            )
            record_type = str(record.get("type") or "").strip().lower()

            if record_type == "result":
                results_total += 1
                base = _resolve_base_id(record.get("case"), curated_lower_ids)
                claim = str(record.get("claim") or "").strip().lower()
                if base:
                    result_counts[base] += 1
                    any_record_counts[base] += 1
                    if claim in NEGATIVE_CLAIMS:
                        negative_claim_bases.add(base)
                        negative_counts[base] += 1
                    elif has_prior_work_source:
                        negative_counts[base] += 1
            elif record_type == "implication":
                implication_edges_total += 1
                refs: list[object] = [record.get("conclusion")]
                premises = record.get("premises")
                if isinstance(premises, list):
                    refs.extend(premises)
                edge_bases: set[str] = set()
                for ref in refs:
                    base = _resolve_base_id(ref, curated_lower_ids)
                    if base:
                        implication_bases.add(base)
                        edge_bases.add(base)
                for base in edge_bases:
                    any_record_counts[base] += 1
                    if has_prior_work_source:
                        negative_counts[base] += 1

    return _EvidenceIndex(
        records_total=records_total,
        results_total=results_total,
        implication_edges_total=implication_edges_total,
        result_counts=dict(result_counts),
        any_record_counts=dict(any_record_counts),
        negative_counts=dict(negative_counts),
        negative_claim_bases=frozenset(negative_claim_bases),
        implication_bases=frozenset(implication_bases),
        referenced_prior_work_slugs=frozenset(referenced_prior_work_slugs),
    )


def _load_prior_work_notes(prior_work_dir: Path) -> list[_PriorWorkNote]:
    if not prior_work_dir.is_dir():
        return []
    notes: list[_PriorWorkNote] = []
    for entry in sorted(prior_work_dir.glob("*.md"), key=lambda path: path.name.lower()):
        if not entry.is_file():
            continue
        if entry.name.lower() == "readme.md":
            continue
        notes.append(
            _PriorWorkNote(
                slug=entry.stem,
                rel_path=f"mining/prior-work/{entry.name}",
            )
        )
    return notes


def _build_truth_boundary_queue(
    curated_rows: Sequence[_CuratedRow],
    drift_by_id: dict[str, _DriftState],
    *,
    cutoff_date: datetime.date,
    freshness_days: int,
) -> list[QueueItem]:
    items: list[QueueItem] = []
    for row in curated_rows:
        reasons: list[str] = []
        priorities: list[int] = []
        source_path = "frontier-map/curated.csv"

        drift_state = drift_by_id.get(row.id.lower())
        if row.status != "settled" and drift_state is not None and drift_state.drift == "moved":
            is_high_tier = row.tier in HIGH_PRIORITY_TIERS
            priorities.append(1 if is_high_tier else 2)
            hit_label = "hit" if drift_state.drift_hits == 1 else "hits"
            reasons.append(
                f"drift=moved ({row.tier}, {drift_state.drift_hits} {hit_label})"
            )
            source_path = "frontier-map/data/problems.csv"

        if row.status == "claimed" or row.verification == "unverified":
            priorities.append(3)
            if row.status == "claimed":
                reasons.append("status=claimed")
            if row.verification == "unverified":
                reasons.append("verification=unverified")

        if row.status in OPEN_OR_BOUNDED_STATUSES and row.tier in HIGH_PRIORITY_TIERS:
            verified_date = _parse_iso_date(row.verified_at)
            if verified_date is None:
                priorities.append(4)
                reasons.append(
                    f"missing or invalid verified_at ({row.verified_at or 'empty'}) on {row.tier} row"
                )
            elif verified_date < cutoff_date:
                priorities.append(4)
                reasons.append(
                    f"verified_at={row.verified_at} is older than {freshness_days}d cutoff ({cutoff_date.isoformat()})"
                )

        if not priorities:
            continue

        items.append(
            QueueItem(
                responsibility="truth_boundary",
                priority=min(priorities),
                target_id=row.id,
                reason="; ".join(reasons),
                action=(
                    f"Audit primary sources for {row.id}, update status, verification, boundary, "
                    "and verified_at in frontier-map/curated.csv, and record scoped evidence in "
                    "frontier-map/evidence.jsonl."
                ),
                source_path=source_path,
            )
        )
    return items


def _build_negative_knowledge_queue(
    curated_rows: Sequence[_CuratedRow],
    prior_work_notes: Sequence[_PriorWorkNote],
    evidence_index: _EvidenceIndex,
) -> list[QueueItem]:
    curated_by_lower: dict[str, _CuratedRow] = {row.id.lower(): row for row in curated_rows}
    alias_to_id: dict[str, str] = {}
    for row in curated_rows:
        for alias in row.aliases:
            alias_to_id.setdefault(alias.lower(), row.id)

    prose_mentions_by_file: dict[str, list[str]] = {}
    for row in curated_rows:
        lowered_evidence = row.evidence.lower()
        for note in prior_work_notes:
            if note.rel_path.lower() in lowered_evidence:
                prose_mentions_by_file.setdefault(note.rel_path, []).append(row.id)

    items: list[QueueItem] = []
    covered_by_p1_curated_ids: set[str] = set()

    for note in prior_work_notes:
        slug_lower = note.slug.lower()
        matched_row = curated_by_lower.get(slug_lower)
        curated_id = matched_row.id if matched_row is not None else alias_to_id.get(slug_lower)

        is_linked = (
            slug_lower in evidence_index.referenced_prior_work_slugs
            or slug_lower in evidence_index.negative_claim_bases
            or (
                curated_id is not None
                and curated_id.lower() in evidence_index.negative_claim_bases
            )
        )
        if is_linked:
            continue

        if curated_id is not None:
            covered_by_p1_curated_ids.add(curated_id.lower())
            reason = (
                f"{note.rel_path} is not linked in evidence.jsonl "
                f"(curated row: {curated_id})"
            )
            action = (
                f"Promote verified obstructions or flaws from {note.rel_path} into "
                f"frontier-map/evidence.jsonl for {curated_id} with pinned quotes in "
                "frontier-map/evidence-sources.json."
            )
        else:
            prose_refs = sorted(prose_mentions_by_file.get(note.rel_path, ()))
            ref_suffix = (
                f" (mentioned in curated prose for {', '.join(prose_refs)})"
                if prose_refs
                else ""
            )
            reason = (
                f"{note.rel_path} is not linked in evidence.jsonl and has no row in "
                f"curated.csv{ref_suffix}"
            )
            action = (
                f"Register {note.slug} in frontier-map/curated.csv and promote verified "
                f"obstructions or flaws from {note.rel_path} into frontier-map/evidence.jsonl "
                "with pinned quotes in frontier-map/evidence-sources.json."
            )

        items.append(
            QueueItem(
                responsibility="negative_knowledge",
                priority=1,
                target_id=note.slug,
                reason=reason,
                action=action,
                source_path=note.rel_path,
            )
        )

    for row in curated_rows:
        row_lower = row.id.lower()
        if row_lower in covered_by_p1_curated_ids:
            continue
        if evidence_index.any_record_counts.get(row_lower, 0) > 0:
            continue
        match = _NEGATIVE_PROSE_RE.search(row.evidence)
        if match is None:
            continue
        matched_term = match.group(0)
        items.append(
            QueueItem(
                responsibility="negative_knowledge",
                priority=2,
                target_id=row.id,
                reason=(
                    f"curated.csv evidence prose mentions '{matched_term}' "
                    "but evidence.jsonl has 0 records for this problem"
                ),
                action=(
                    f"Promote the obstruction or flaw recorded for {row.id} into "
                    "frontier-map/evidence.jsonl with a versioned source and pinned quote "
                    "in frontier-map/evidence-sources.json."
                ),
                source_path="frontier-map/curated.csv",
            )
        )

    return items


def _build_implication_graph_queue(
    curated_rows: Sequence[_CuratedRow],
    evidence_index: _EvidenceIndex,
) -> list[QueueItem]:
    items: list[QueueItem] = []
    for row in curated_rows:
        if row.attention != "ours" and row.tier not in HIGH_PRIORITY_TIERS:
            continue
        row_lower = row.id.lower()
        result_count = evidence_index.result_counts.get(row_lower, 0)
        if result_count <= 0:
            continue
        if row_lower in evidence_index.implication_bases:
            continue
        result_label = "result" if result_count == 1 else "results"
        items.append(
            QueueItem(
                responsibility="implication_graph",
                priority=1,
                target_id=row.id,
                reason=(
                    f"{row.tier} row (attention={row.attention}) has {result_count} "
                    f"{result_label} in evidence.jsonl but 0 implication edges"
                ),
                action=(
                    f"Audit established reductions involving {row.id} and add reviewed "
                    "implication edges in frontier-map/evidence.jsonl with pinned quotes."
                ),
                source_path="frontier-map/evidence.jsonl",
            )
        )
    return items


def _build_editorial_consistency_queue(
    curated_rows: Sequence[_CuratedRow],
    landscape_by_code: dict[str, _LandscapeField],
    evidence_index: _EvidenceIndex,
) -> list[QueueItem]:
    items: list[QueueItem] = []

    for row in curated_rows:
        if row.attention != "ours":
            continue
        if evidence_index.result_counts.get(row.id.lower(), 0) == 0:
            items.append(
                QueueItem(
                    responsibility="editorial_consistency",
                    priority=1,
                    target_id=row.id,
                    reason=(
                        "attention=ours row in curated.csv has 0 result records "
                        "in evidence.jsonl"
                    ),
                    action=(
                        f"Promote {row.id} into frontier-map/evidence.jsonl with a versioned "
                        "source and pinned verbatim quote in frontier-map/evidence-sources.json."
                    ),
                    source_path="frontier-map/curated.csv",
                )
            )

    curated_by_field: Counter[str] = Counter()
    landmarks_by_field: Counter[str] = Counter()
    for row in curated_rows:
        if not row.field:
            continue
        curated_by_field[row.field] += 1
        if row.tier in HIGH_PRIORITY_TIERS:
            landmarks_by_field[row.field] += 1

    all_fields = sorted(set(landscape_by_code.keys()) | set(curated_by_field.keys()))
    for field_code in all_fields:
        landscape_field = landscape_by_code.get(field_code)
        curated_count = curated_by_field.get(field_code, 0)
        landmark_count = landmarks_by_field.get(field_code, 0)

        reasons: list[str] = []
        if landscape_field is not None and landscape_field.coverage_tier in LOW_COVERAGE_TIERS:
            reasons.append(f"landscape coverage_tier={landscape_field.coverage_tier}")
        if curated_count < MIN_CURATED_PER_FIELD:
            reasons.append(f"curated_count={curated_count} (< {MIN_CURATED_PER_FIELD})")
        if landmark_count < MIN_LANDMARKS_PER_FIELD:
            reasons.append(
                f"millennium/landmark count={landmark_count} (< {MIN_LANDMARKS_PER_FIELD})"
            )
        if not reasons:
            continue

        source_path = (
            "frontier-map/data/landscape.csv"
            if landscape_field is not None
            else "frontier-map/curated.csv"
        )
        items.append(
            QueueItem(
                responsibility="editorial_consistency",
                priority=2,
                target_id=field_code,
                reason="; ".join(reasons),
                action=(
                    f"Add curated landmark and frontier rows for {field_code} in "
                    "frontier-map/curated.csv until the field reaches at least "
                    f"{MIN_CURATED_PER_FIELD} curated rows and {MIN_LANDMARKS_PER_FIELD} "
                    "millennium/landmark rows, then refresh data/landscape.csv."
                ),
                source_path=source_path,
            )
        )

    for row in curated_rows:
        if row.attention != "ours":
            continue
        inconsistencies: list[str] = []
        verified_date = _parse_iso_date(row.verified_at)
        evidence_date = _parse_iso_date(row.evidence_date)
        if verified_date is None:
            inconsistencies.append(
                f"missing or invalid verified_at ({row.verified_at or 'empty'})"
            )
        elif evidence_date is not None and verified_date < evidence_date:
            inconsistencies.append(
                f"verified_at ({row.verified_at}) is older than evidence_date ({row.evidence_date})"
            )
        if not row.source_url:
            inconsistencies.append("missing source_url")
        if not inconsistencies:
            continue

        items.append(
            QueueItem(
                responsibility="editorial_consistency",
                priority=3,
                target_id=row.id,
                reason="; ".join(inconsistencies),
                action=(
                    f"Fix metadata consistency for {row.id} in frontier-map/curated.csv "
                    "(ensure verified_at >= evidence_date and source_url is populated)."
                ),
                source_path="frontier-map/curated.csv",
            )
        )

    return items


def _sort_queue(items: list[QueueItem]) -> list[QueueItem]:
    return sorted(items, key=lambda item: (item.priority, item.target_id, item.reason))


def build_cartographer_agenda(
    *,
    repo_root: Path,
    today: datetime.date | None = None,
    freshness_days: int = DEFAULT_FRESHNESS_DAYS,
) -> CartographerAgenda:
    """Build deterministic Cartographer queues across all four map responsibilities."""
    if freshness_days < 0:
        raise ValueError("freshness_days must be non-negative")

    effective_today = (
        today
        if today is not None
        else datetime.datetime.now(datetime.timezone.utc).date()
    )
    cutoff_date = effective_today - datetime.timedelta(days=freshness_days)

    frontier_dir = repo_root / "frontier-map"
    curated_rows = _load_curated(frontier_dir / "curated.csv")
    curated_lower_ids = {row.id.lower() for row in curated_rows}
    drift_by_id = _load_problems_drift(frontier_dir / "data" / "problems.csv")
    landscape_by_code = _load_landscape(frontier_dir / "data" / "landscape.csv")
    evidence_index = _load_evidence_index(
        frontier_dir / "evidence.jsonl",
        curated_lower_ids,
    )
    prior_work_notes = _load_prior_work_notes(repo_root / "mining" / "prior-work")

    items_by_responsibility: dict[str, list[QueueItem]] = {
        "truth_boundary": _sort_queue(
            _build_truth_boundary_queue(
                curated_rows,
                drift_by_id,
                cutoff_date=cutoff_date,
                freshness_days=freshness_days,
            )
        ),
        "negative_knowledge": _sort_queue(
            _build_negative_knowledge_queue(
                curated_rows,
                prior_work_notes,
                evidence_index,
            )
        ),
        "implication_graph": _sort_queue(
            _build_implication_graph_queue(
                curated_rows,
                evidence_index,
            )
        ),
        "editorial_consistency": _sort_queue(
            _build_editorial_consistency_queue(
                curated_rows,
                landscape_by_code,
                evidence_index,
            )
        ),
    }

    summary: dict[str, int] = {
        "total_items": sum(len(items) for items in items_by_responsibility.values()),
        "truth_boundary": len(items_by_responsibility["truth_boundary"]),
        "negative_knowledge": len(items_by_responsibility["negative_knowledge"]),
        "implication_graph": len(items_by_responsibility["implication_graph"]),
        "editorial_consistency": len(items_by_responsibility["editorial_consistency"]),
        "curated_total": len(curated_rows),
        "evidence_records_total": evidence_index.records_total,
        "evidence_results_total": evidence_index.results_total,
        "implication_edges_total": evidence_index.implication_edges_total,
        "problems_with_results": len(evidence_index.result_counts),
        "problems_with_implications": len(evidence_index.implication_bases),
        "negative_evidence_problems": len(evidence_index.negative_counts),
        "prior_work_notes_total": len(prior_work_notes),
    }

    return CartographerAgenda(
        generated_at=effective_today.isoformat(),
        summary=summary,
        items_by_responsibility=items_by_responsibility,
    )


def _select_responsibilities(
    responsibilities: Sequence[str] | None,
) -> tuple[str, ...]:
    if not responsibilities:
        return RESPONSIBILITY_KINDS
    unknown = [kind for kind in responsibilities if kind not in RESPONSIBILITY_KINDS]
    if unknown:
        raise ValueError(f"Unknown responsibility kind(s): {', '.join(unknown)}")
    wanted = set(responsibilities)
    return tuple(kind for kind in RESPONSIBILITY_KINDS if kind in wanted)


def _validate_limit(limit: int | None) -> int | None:
    if limit is not None and limit < 0:
        raise ValueError("limit must be non-negative or None")
    return limit


def agenda_to_dict(
    agenda: CartographerAgenda,
    limit: int | None = None,
    *,
    responsibilities: Sequence[str] | None = None,
) -> dict[str, Any]:
    """Serialize a CartographerAgenda to a JSON-safe dictionary."""
    cap = _validate_limit(limit)
    selected = _select_responsibilities(responsibilities)
    items_payload: dict[str, list[dict[str, Any]]] = {}
    for kind in selected:
        raw_items = agenda.items_by_responsibility.get(kind, [])
        sliced = raw_items if cap is None else raw_items[:cap]
        items_payload[kind] = [asdict(item) for item in sliced]
    return {
        "generated_at": agenda.generated_at,
        "summary": dict(agenda.summary),
        "items_by_responsibility": items_payload,
    }


def _escape_markdown_cell(value: str) -> str:
    return " ".join(value.splitlines()).replace("|", r"\|")


def format_agenda_markdown(
    agenda: CartographerAgenda,
    limit: int | None = None,
    *,
    responsibilities: Sequence[str] | None = None,
) -> str:
    """Format a CartographerAgenda as deterministic GitHub-flavored Markdown."""
    cap = _validate_limit(limit)
    selected = _select_responsibilities(responsibilities)
    summary = agenda.summary

    lines: list[str] = [
        f"# Cartographer queue ({agenda.generated_at})",
        "",
        (
            f"Summary: total={summary.get('total_items', 0)} | "
            f"truth_boundary={summary.get('truth_boundary', 0)} | "
            f"negative_knowledge={summary.get('negative_knowledge', 0)} | "
            f"implication_graph={summary.get('implication_graph', 0)} | "
            f"editorial_consistency={summary.get('editorial_consistency', 0)}"
        ),
        (
            f"Evidence coverage: curated={summary.get('curated_total', 0)} | "
            f"problems_with_results={summary.get('problems_with_results', 0)} | "
            f"implication_edges={summary.get('implication_edges_total', 0)} | "
            f"problems_with_implications={summary.get('problems_with_implications', 0)} | "
            f"prior_work_notes={summary.get('prior_work_notes_total', 0)}"
        ),
    ]

    for kind in selected:
        all_items = agenda.items_by_responsibility.get(kind, [])
        shown = all_items if cap is None else all_items[:cap]
        title = RESPONSIBILITY_TITLES.get(kind, kind)
        lines.append("")
        lines.append(f"## {title} (`{kind}`: {len(all_items)})")
        lines.append("")
        if not shown:
            lines.append("No open items.")
            continue
        lines.append("| Priority | Target | Reason | Action | Source |")
        lines.append("| --- | --- | --- | --- | --- |")
        for item in shown:
            lines.append(
                "| "
                + " | ".join(
                    (
                        f"P{item.priority}",
                        f"`{_escape_markdown_cell(item.target_id)}`",
                        _escape_markdown_cell(item.reason),
                        _escape_markdown_cell(item.action),
                        f"`{_escape_markdown_cell(item.source_path)}`"
                        if item.source_path
                        else "",
                    )
                )
                + " |"
            )
        if len(shown) < len(all_items):
            lines.append("")
            lines.append(
                f"Showing {len(shown)} of {len(all_items)} items (pass `--limit 0` for all)."
            )

    return "\n".join(lines)


def _non_negative_int(value: str) -> int:
    try:
        parsed = int(value)
    except ValueError as exc:
        raise argparse.ArgumentTypeError(f"invalid integer value: {value!r}") from exc
    if parsed < 0:
        raise argparse.ArgumentTypeError("value must be >= 0")
    return parsed


def _build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description=(
            "Generate the deterministic Cartographer work queue across the four "
            "epistemic responsibilities of frontier-map."
        )
    )
    parser.add_argument(
        "--repo-root",
        type=Path,
        default=DEFAULT_REPO_ROOT,
        help="Repository root containing frontier-map/ and mining/prior-work/.",
    )
    parser.add_argument(
        "--responsibility",
        action="append",
        choices=RESPONSIBILITY_KINDS,
        default=None,
        help="Filter output to one or more responsibility queues (repeatable).",
    )
    parser.add_argument(
        "--limit",
        type=_non_negative_int,
        default=DEFAULT_LIMIT,
        help=f"Maximum items printed per responsibility (default: {DEFAULT_LIMIT}, 0 = unlimited).",
    )
    parser.add_argument(
        "--freshness-days",
        type=_non_negative_int,
        default=DEFAULT_FRESHNESS_DAYS,
        help=f"Freshness window in days for open/bounded millennium/landmark rows (default: {DEFAULT_FRESHNESS_DAYS}).",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        dest="as_json",
        help="Emit the agenda as indented JSON.",
    )
    return parser


def main(argv: Sequence[str] | None = None) -> int:
    args = _build_parser().parse_args(argv)
    agenda = build_cartographer_agenda(
        repo_root=args.repo_root,
        freshness_days=args.freshness_days,
    )
    effective_limit = None if args.limit == 0 else args.limit
    if args.as_json:
        payload = agenda_to_dict(
            agenda,
            limit=effective_limit,
            responsibilities=args.responsibility,
        )
        print(json.dumps(payload, indent=2))
    else:
        print(
            format_agenda_markdown(
                agenda,
                limit=effective_limit,
                responsibilities=args.responsibility,
            )
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
