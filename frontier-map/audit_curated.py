"""Deterministic quality audit for frontier-map/curated.csv and data/problems.csv.

Usage, from the repository root:

    python3 frontier-map/audit_curated.py
    python3 frontier-map/audit_curated.py --json
    python3 frontier-map/audit_curated.py --strict
"""
from __future__ import annotations

import argparse
import csv
import datetime
import json
import re
import sys
from collections import Counter
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

from frontiers import (
    ATTENTIONS,
    CURATED_FIELDS,
    CURATED_TIERS,
    STATUSES,
    VERIFICATIONS,
    parse_semicolon_tokens,
)
from venues import ALL_MATH_ARXIV_CATEGORIES

DEFAULT_CURATED = HERE / "curated.csv"
DEFAULT_PROBLEMS = HERE / "data" / "problems.csv"

_ISO_DATE_RE = re.compile(r"^\d{4}-\d{2}-\d{2}$")
_PRIVATE_PATH_RE = re.compile(r"(/home/[a-zA-Z0-9._-]+/|/Users/[a-zA-Z0-9._-]+/)")
_BUNDLE_ID_RE = re.compile(
    r"(?:^|-)(?:bundle|tables)(?:-|$)|-and-(?:zarankiewicz|symmetric-designs|smooth-4d|sic-povms|autocorrelation)|^rota-basis-alon-tarsi-ryser|^snarks-five-flow-cdc",
    re.I,
)
_HELD_BY_OURS_RE = re.compile(r"held by truth mines|truth-mines holds", re.I)


def _valid_iso_date(value: str) -> bool:
    if not _ISO_DATE_RE.match(value):
        return False
    try:
        datetime.date.fromisoformat(value)
    except ValueError:
        return False
    return True


def audit_curated(
    curated_path: Path = DEFAULT_CURATED,
    problems_path: Path | None = DEFAULT_PROBLEMS,
    *,
    stale_cutoff: str = "2025-01-01",
    recent_cutoff: str = "2026-09-01",
) -> dict[str, Any]:
    """Audit curated.csv schema hygiene, coverage balance, freshness, and consistency."""
    hard_errors: list[str] = []
    warnings: list[str] = []

    with curated_path.open(newline="", encoding="utf-8") as handle:
        reader = csv.DictReader(handle)
        if reader.fieldnames != list(CURATED_FIELDS):
            hard_errors.append(
                f"Header mismatch: got {reader.fieldnames!r}, expected {list(CURATED_FIELDS)!r}"
            )
            return {"hard_errors": hard_errors, "warnings": warnings, "metrics": {}}
        rows = list(reader)

    problems_by_id: dict[str, dict[str, str]] = {}
    if problems_path is not None and problems_path.is_file():
        with problems_path.open(newline="", encoding="utf-8") as handle:
            for prow in csv.DictReader(handle):
                problems_by_id[prow["id"]] = prow

    seen_ids: set[str] = set()
    alias_owners: dict[str, str] = {}
    tier_counts: Counter[str] = Counter()
    field_counts: Counter[str] = Counter()
    active_lf_stale_old: list[str] = []
    active_lf_stale_mid: list[str] = []
    active_lf_unchecked: list[str] = []
    active_lf_high_noise_moved: list[tuple[str, int]] = []
    bundle_rows: list[str] = []
    attention_mismatches: list[str] = []
    missing_famous_aliases: list[str] = []
    missing_source_url: list[str] = []
    missing_watch_query: list[str] = []

    for idx, row in enumerate(rows, start=2):
        if None in row or any(v is None for v in row.values()):
            hard_errors.append(f"Line {idx}: malformed column count")
            continue

        rid = row["id"].strip()
        title = row["title"].strip()
        field = row["field"].strip()
        tier = row["tier"].strip()
        status = row["status"].strip()
        verification = row["verification"].strip()
        attention = row["attention"].strip()
        boundary = row["boundary"].strip()
        evidence = row["evidence"].strip()
        evidence_date = row["evidence_date"].strip()
        source_url = row["source_url"].strip()
        watch_query = row["watch_query"].strip()
        aliases_raw = row["aliases"].strip()

        if not rid:
            hard_errors.append(f"Line {idx}: empty id")
            continue
        if rid in seen_ids:
            hard_errors.append(f"Line {idx}: duplicate id {rid!r}")
        seen_ids.add(rid)

        if not title:
            hard_errors.append(f"Line {idx} ({rid}): empty title")
        if field not in ALL_MATH_ARXIV_CATEGORIES:
            hard_errors.append(f"Line {idx} ({rid}): invalid field {field!r}")
        if tier not in CURATED_TIERS:
            hard_errors.append(f"Line {idx} ({rid}): invalid tier {tier!r}")
        if status not in STATUSES:
            hard_errors.append(f"Line {idx} ({rid}): invalid status {status!r}")
        if verification not in VERIFICATIONS:
            hard_errors.append(f"Line {idx} ({rid}): invalid verification {verification!r}")
        if attention not in ATTENTIONS:
            hard_errors.append(f"Line {idx} ({rid}): invalid attention {attention!r}")
        if not boundary:
            hard_errors.append(f"Line {idx} ({rid}): empty boundary")
        if not evidence:
            hard_errors.append(f"Line {idx} ({rid}): empty evidence")
        if not _valid_iso_date(evidence_date):
            hard_errors.append(f"Line {idx} ({rid}): invalid evidence_date {evidence_date!r}")
        if not source_url:
            missing_source_url.append(rid)
            hard_errors.append(f"Line {idx} ({rid}): empty source_url")
        elif not source_url.startswith(("http://", "https://")):
            hard_errors.append(f"Line {idx} ({rid}): non-http source_url {source_url!r}")
        if not watch_query and status != "settled":
            missing_watch_query.append(rid)
            hard_errors.append(f"Line {idx} ({rid}): empty watch_query on non-settled row")

        for col, val in row.items():
            if _PRIVATE_PATH_RE.search(val):
                hard_errors.append(f"Line {idx} ({rid}): private path in {col}")

        for alias in parse_semicolon_tokens(aliases_raw):
            norm = " ".join(alias.split()).lower()
            if not norm:
                continue
            prev = alias_owners.get(norm)
            if prev is not None and prev != rid:
                hard_errors.append(
                    f"Line {idx} ({rid}): alias {alias!r} collides with {prev!r}"
                )
            else:
                alias_owners[norm] = rid

        tier_counts[tier] += 1
        field_counts[field] += 1

        if tier in ("millennium", "landmark") and not aliases_raw:
            missing_famous_aliases.append(rid)

        if tier in ("landmark", "frontier") and _BUNDLE_ID_RE.search(rid):
            bundle_rows.append(rid)

        is_active_famous = tier in ("millennium", "landmark", "frontier") and status in (
            "open",
            "bounded",
        )
        if is_active_famous:
            if evidence_date < stale_cutoff:
                active_lf_stale_old.append(rid)
            if evidence_date < recent_cutoff:
                active_lf_stale_mid.append(rid)

        prow = problems_by_id.get(rid)
        if prow is not None:
            if is_active_famous:
                drift = prow.get("drift", "")
                hits = int(prow.get("drift_hits") or 0)
                if drift == "unchecked":
                    active_lf_unchecked.append(rid)
                elif drift == "moved" and hits >= 10:
                    active_lf_high_noise_moved.append((rid, hits))
            tm_path = (prow.get("truth_mines_path") or "").strip()
            if _HELD_BY_OURS_RE.search(boundary) and attention != "ours":
                attention_mismatches.append(f"{rid}: boundary claims Truth Mines record but attention={attention}")
            if attention == "ours" and not tm_path:
                attention_mismatches.append(f"{rid}: attention=ours but truth_mines_path is empty")

    zero_fields = sorted(c for c in ALL_MATH_ARXIV_CATEGORIES if field_counts[c] == 0)
    top_field, top_field_count = field_counts.most_common(1)[0] if field_counts else ("", 0)
    top_field_share = round(top_field_count / len(rows), 4) if rows else 0.0

    if missing_famous_aliases:
        warnings.append(f"{len(missing_famous_aliases)} millennium/landmark rows lack aliases")
    if attention_mismatches:
        warnings.append(f"{len(attention_mismatches)} attention/truth_mines_path mismatches")
    if bundle_rows:
        warnings.append(f"{len(bundle_rows)} multi-problem bundle rows remain")
    if zero_fields:
        warnings.append(f"{len(zero_fields)} arXiv math.* fields have 0 curated entries")
    if active_lf_stale_old:
        warnings.append(f"{len(active_lf_stale_old)} open/bounded famous rows have evidence_date < {stale_cutoff}")
    if active_lf_unchecked:
        warnings.append(f"{len(active_lf_unchecked)} open/bounded famous rows have drift=unchecked")

    metrics = {
        "total_rows": len(rows),
        "by_tier": dict(tier_counts),
        "covered_fields": len(ALL_MATH_ARXIV_CATEGORIES) - len(zero_fields),
        "total_fields": len(ALL_MATH_ARXIV_CATEGORIES),
        "zero_coverage_fields": zero_fields,
        "top_field": top_field,
        "top_field_count": top_field_count,
        "top_field_share": top_field_share,
        "missing_source_url": missing_source_url,
        "missing_watch_query": missing_watch_query,
        "missing_famous_aliases_count": len(missing_famous_aliases),
        "missing_famous_aliases": missing_famous_aliases,
        "bundle_rows_count": len(bundle_rows),
        "bundle_rows": bundle_rows,
        "attention_mismatches": attention_mismatches,
        "active_famous_stale_pre_2025_count": len(active_lf_stale_old),
        "active_famous_stale_pre_2025": active_lf_stale_old,
        "active_famous_stale_pre_2026_09_count": len(active_lf_stale_mid),
        "active_famous_unchecked_count": len(active_lf_unchecked),
        "active_famous_unchecked": active_lf_unchecked,
        "active_famous_high_noise_moved_count": len(active_lf_high_noise_moved),
        "active_famous_high_noise_moved": active_lf_high_noise_moved,
    }
    return {"hard_errors": hard_errors, "warnings": warnings, "metrics": metrics}


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--curated", type=Path, default=DEFAULT_CURATED)
    parser.add_argument("--problems", type=Path, default=DEFAULT_PROBLEMS)
    parser.add_argument("--json", action="store_true", dest="as_json")
    parser.add_argument("--strict", action="store_true", help="Exit 1 if hard_errors is non-empty")
    args = parser.parse_args(argv)

    result = audit_curated(args.curated, args.problems)
    if args.as_json:
        print(json.dumps(result, indent=2, sort_keys=False))
    else:
        m = result["metrics"]
        print(f"curated.csv rows: {m.get('total_rows', 0)} | tiers: {m.get('by_tier', {})}")
        print(
            f"field coverage: {m.get('covered_fields', 0)}/{m.get('total_fields', 30)} "
            f"(zero: {len(m.get('zero_coverage_fields', []))}, top: {m.get('top_field')} "
            f"{m.get('top_field_count')} = {m.get('top_field_share', 0)*100:.1f}%)"
        )
        print(
            f"freshness (open/bounded M+L+F): pre-2025={m.get('active_famous_stale_pre_2025_count', 0)}, "
            f"pre-2026-09={m.get('active_famous_stale_pre_2026_09_count', 0)}, "
            f"unchecked={m.get('active_famous_unchecked_count', 0)}, "
            f"high-noise moved(>=10)={m.get('active_famous_high_noise_moved_count', 0)}"
        )
        print(
            f"hygiene: hard_errors={len(result['hard_errors'])}, "
            f"bundles={m.get('bundle_rows_count', 0)}, "
            f"attention_mismatches={len(m.get('attention_mismatches', []))}, "
            f"missing_famous_aliases={m.get('missing_famous_aliases_count', 0)}"
        )
        if result["hard_errors"]:
            print("\nHARD ERRORS:")
            for err in result["hard_errors"]:
                print(f"  - {err}")
        if result["warnings"]:
            print("\nWARNINGS:")
            for w in result["warnings"]:
                print(f"  - {w}")

    if args.strict and result["hard_errors"]:
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
