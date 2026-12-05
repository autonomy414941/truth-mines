"""Read-only shortlister for curated frontier-map problems.

Usage from the repository root:

    python3 frontier-map/shortlist.py
    python3 frontier-map/shortlist.py --max-evidence-year 2022 --limit 10
    python3 frontier-map/shortlist.py --fields math.PR,math.FA --only-current --json
"""
from __future__ import annotations

import argparse
import csv
import json
import re
from collections.abc import Collection, Sequence
from dataclasses import asdict, dataclass
from pathlib import Path

HERE = Path(__file__).resolve().parent
DEFAULT_REPO_ROOT = HERE.parent
DEFAULT_CURATED = HERE / "curated.csv"
DEFAULT_PROBLEMS = HERE / "data" / "problems.csv"

DRIFT_RANK: dict[str, int] = {
    "current": 0,
    "unchecked": 1,
    "moved": 2,
}

TIER_RANK: dict[str, int] = {
    "millennium": 0,
    "landmark": 1,
    "frontier": 2,
    "watch": 3,
}

MARKDOWN_COLUMNS: tuple[str, ...] = (
    "id",
    "field",
    "tier",
    "status",
    "drift",
    "evidence_date",
    "title",
)

_LEADING_YEAR_RE = re.compile(r"^(\d{4})(?:\D|$)")


@dataclass(frozen=True)
class FrontierCandidate:
    id: str
    title: str
    field: str
    tier: str
    status: str
    attention: str
    drift: str
    drift_hits: int
    evidence_date: str
    verified_at: str
    source_url: str
    boundary: str
    has_local_experiment: bool
    has_prior_work_note: bool


def _parse_int(value: str | None) -> int:
    raw = (value or "").strip()
    if not raw:
        return 0
    try:
        return int(raw)
    except ValueError:
        return 0


def _parse_evidence_year(value: str) -> int | None:
    match = _LEADING_YEAR_RE.match(value.strip())
    return int(match.group(1)) if match else None


def _load_local_slugs(repo_root: Path | None) -> tuple[set[str], set[str]]:
    if repo_root is None:
        return set(), set()

    experiments_dir = repo_root / "experiments"
    experiment_slugs = (
        {entry.name.lower() for entry in experiments_dir.iterdir() if entry.is_dir()}
        if experiments_dir.is_dir()
        else set()
    )

    prior_work_dir = repo_root / "mining" / "prior-work"
    prior_work_slugs = (
        {entry.stem.lower() for entry in prior_work_dir.iterdir() if entry.is_file()}
        if prior_work_dir.is_dir()
        else set()
    )
    return experiment_slugs, prior_work_slugs


def _row_slugs(id_lower: str, aliases_raw: str | None) -> set[str]:
    slugs = {id_lower}
    for token in (aliases_raw or "").split(";"):
        cleaned = token.strip().lower()
        if cleaned:
            slugs.add(cleaned)
    return slugs


def load_candidates(
    curated_path: Path,
    problems_path: Path,
    *,
    repo_root: Path | None = None,
) -> list[FrontierCandidate]:
    problems_by_id: dict[str, tuple[str, int, str]] = {}
    with problems_path.open("r", encoding="utf-8", newline="") as handle:
        for row in csv.DictReader(handle):
            problem_id = (row.get("id") or "").strip().lower()
            if not problem_id:
                continue
            drift = (row.get("drift") or "").strip().lower() or "unchecked"
            drift_hits = _parse_int(row.get("drift_hits"))
            truth_mines_path = (row.get("truth_mines_path") or "").strip()
            problems_by_id[problem_id] = (drift, drift_hits, truth_mines_path)

    experiment_slugs, prior_work_slugs = _load_local_slugs(repo_root)

    candidates: list[FrontierCandidate] = []
    with curated_path.open("r", encoding="utf-8", newline="") as handle:
        for row in csv.DictReader(handle):
            raw_id = (row.get("id") or "").strip()
            if not raw_id:
                continue
            id_lower = raw_id.lower()
            drift, drift_hits, truth_mines_path = problems_by_id.get(
                id_lower, ("unchecked", 0, "")
            )
            slugs = _row_slugs(id_lower, row.get("aliases"))
            candidates.append(
                FrontierCandidate(
                    id=raw_id,
                    title=(row.get("title") or "").strip(),
                    field=(row.get("field") or "").strip(),
                    tier=(row.get("tier") or "").strip().lower(),
                    status=(row.get("status") or "").strip().lower(),
                    attention=(row.get("attention") or "").strip().lower(),
                    drift=drift,
                    drift_hits=drift_hits,
                    evidence_date=(row.get("evidence_date") or "").strip(),
                    verified_at=(row.get("verified_at") or "").strip(),
                    source_url=(row.get("source_url") or "").strip(),
                    boundary=(row.get("boundary") or "").strip(),
                    has_local_experiment=bool(truth_mines_path)
                    or not slugs.isdisjoint(experiment_slugs),
                    has_prior_work_note=not slugs.isdisjoint(prior_work_slugs),
                )
            )
    return candidates


def _rank_key(candidate: FrontierCandidate) -> tuple[int, int, tuple[int, str], str]:
    tier_rank = TIER_RANK.get(candidate.tier.lower(), len(TIER_RANK))
    drift_rank = DRIFT_RANK.get(candidate.drift.lower(), len(DRIFT_RANK))
    date_sort = (
        (0, candidate.evidence_date)
        if _parse_evidence_year(candidate.evidence_date) is not None
        else (1, candidate.evidence_date)
    )
    return (tier_rank, drift_rank, date_sort, candidate.id)


def filter_and_rank(
    candidates: Sequence[FrontierCandidate],
    *,
    tiers: Collection[str],
    statuses: Collection[str],
    attentions: Collection[str],
    fields: Collection[str] | None = None,
    max_evidence_year: int | None = None,
    exclude_moved: bool = False,
    exclude_local: bool = True,
    limit: int | None = 20,
) -> list[FrontierCandidate]:
    if limit is not None and limit < 0:
        raise ValueError("limit must be non-negative or None")

    tier_set = {item.strip().lower() for item in tiers if item.strip()}
    status_set = {item.strip().lower() for item in statuses if item.strip()}
    attention_set = {item.strip().lower() for item in attentions if item.strip()}
    field_set = (
        {item.strip().lower() for item in fields if item.strip()}
        if fields is not None
        else None
    )

    matched: list[FrontierCandidate] = []
    for candidate in candidates:
        if candidate.tier.lower() not in tier_set:
            continue
        if candidate.status.lower() not in status_set:
            continue
        if candidate.attention.lower() not in attention_set:
            continue
        if field_set is not None and candidate.field.lower() not in field_set:
            continue
        if exclude_moved and candidate.drift.lower() == "moved":
            continue
        if exclude_local and candidate.has_local_experiment:
            continue
        if max_evidence_year is not None:
            year = _parse_evidence_year(candidate.evidence_date)
            if year is None or year > max_evidence_year:
                continue
        matched.append(candidate)

    matched.sort(key=_rank_key)
    return matched if limit is None else matched[:limit]


def _escape_markdown_cell(value: str) -> str:
    return " ".join(value.splitlines()).replace("|", r"\|")


def format_markdown_table(candidates: Sequence[FrontierCandidate]) -> str:
    header = "| " + " | ".join(MARKDOWN_COLUMNS) + " |"
    divider = "| " + " | ".join("---" for _ in MARKDOWN_COLUMNS) + " |"
    rows = [
        "| "
        + " | ".join(
            _escape_markdown_cell(str(getattr(candidate, col)))
            for col in MARKDOWN_COLUMNS
        )
        + " |"
        for candidate in candidates
    ]
    return "\n".join([header, divider, *rows])


def _split_csv_tokens(value: str) -> list[str]:
    return [token.strip() for token in value.split(",") if token.strip()]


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
        description="Shortlist curated frontier-map problems by tier, status, attention, drift, and evidence year."
    )
    parser.add_argument("--curated", type=Path, default=DEFAULT_CURATED)
    parser.add_argument("--problems", type=Path, default=DEFAULT_PROBLEMS)
    parser.add_argument("--repo-root", type=Path, default=DEFAULT_REPO_ROOT)
    parser.add_argument("--tiers", type=str, default="landmark,frontier")
    parser.add_argument("--statuses", type=str, default="open,bounded")
    parser.add_argument("--attentions", type=str, default="quiet,active,crowded")
    parser.add_argument("--fields", type=str, default=None)
    parser.add_argument("--max-evidence-year", type=int, default=None)
    parser.add_argument("--only-current", action="store_true")
    parser.add_argument("--include-local", action="store_true")
    parser.add_argument("--limit", type=_non_negative_int, default=20)
    parser.add_argument("--json", action="store_true", dest="as_json")
    return parser


def main(argv: Sequence[str] | None = None) -> int:
    args = _build_parser().parse_args(argv)
    candidates = load_candidates(
        args.curated,
        args.problems,
        repo_root=args.repo_root,
    )
    selected = filter_and_rank(
        candidates,
        tiers=_split_csv_tokens(args.tiers),
        statuses=_split_csv_tokens(args.statuses),
        attentions=_split_csv_tokens(args.attentions),
        fields=_split_csv_tokens(args.fields) if args.fields is not None else None,
        max_evidence_year=args.max_evidence_year,
        exclude_moved=args.only_current,
        exclude_local=not args.include_local,
        limit=None if args.limit == 0 else args.limit,
    )
    if args.as_json:
        print(json.dumps([asdict(candidate) for candidate in selected], indent=2))
    else:
        print(format_markdown_table(selected))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
