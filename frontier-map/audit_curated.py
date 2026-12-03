"""Deterministic quality audit and Direction B 5-axis scorecard for frontier-map/curated.csv.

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
    evaluate_curated_drift_recall,
    parse_semicolon_tokens,
)
from venues import ALL_MATH_ARXIV_CATEGORIES

DEFAULT_CURATED = HERE / "curated.csv"
DEFAULT_PROBLEMS = HERE / "data" / "problems.csv"
DEFAULT_META = HERE / "data" / "meta.json"

DIRECTION_B_TARGETS: dict[str, Any] = {
    "recall_rate_min": 1.0,
    "high_noise_moved_max": 0,
    "curated_rows_min": 400,
    "wikipedia_coverage_min": 0.80,
    "fields_meeting_depth_min": len(ALL_MATH_ARXIV_CATEGORIES),
    "field_min_curated": 10,
    "field_min_landmarks": 3,
    "max_field_share_max": 0.25,
    "bundles_max": 0,
    "ml_fresh_30d_min": 1.0,
    "freshness_window_days": 30,
    "unchecked_famous_max": 0,
    "hard_errors_max": 0,
    "attention_mismatches_max": 0,
    "missing_famous_aliases_max": 0,
    "degraded_venues_max": 0,
}

_UNSET: Any = object()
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


def _load_meta_json(meta_path: Path | None) -> dict[str, Any]:
    if meta_path is None or not meta_path.is_file():
        return {}
    try:
        payload = json.loads(meta_path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        return {}
    return payload if isinstance(payload, dict) else {}


def has_hard_hygiene_failures(result: dict[str, Any]) -> bool:
    """Return True iff hard hygiene checks fail (the only --strict exit gate)."""
    metrics = result.get("metrics") or {}
    return bool(
        result.get("hard_errors")
        or metrics.get("attention_mismatches")
        or metrics.get("missing_famous_aliases")
    )


def _build_scorecard(
    *,
    today_date: datetime.date,
    freshness_window_days: int,
    freshness_cutoff: str,
    meta: dict[str, Any],
    curated_recall: dict[str, Any],
    total_rows: int,
    covered_fields: int,
    fields_meeting_depth: list[str],
    top_field: str,
    top_field_count: int,
    top_field_share: float,
    bundle_rows: list[str],
    wp_curated_count: int | None,
    wp_total_count: int | None,
    active_lf_moved_count: int,
    active_lf_high_noise_moved: list[tuple[str, int]],
    active_lf_unchecked: list[str],
    ml_active_total: int,
    ml_fresh_30d: list[str],
    ml_stale_30d: list[str],
    famous_active_total: int,
    famous_fresh_30d: list[str],
    hard_errors: list[str],
    attention_mismatches: list[str],
    missing_famous_aliases: list[str],
    last_drift_checked_at: str,
    curated_non_settled_total: int,
    curated_non_settled_unchecked: int,
) -> dict[str, Any]:
    targets = dict(DIRECTION_B_TARGETS)
    targets["freshness_window_days"] = freshness_window_days

    # 1. Recall
    raw_recall = meta.get("recall") if isinstance(meta.get("recall"), dict) else {}
    cat_caught = raw_recall.get("caught") if isinstance(raw_recall.get("caught"), int) else None
    cat_total = raw_recall.get("total") if isinstance(raw_recall.get("total"), int) else None
    cat_rate = round(cat_caught / cat_total, 4) if (cat_caught is not None and cat_total) else None

    cur_caught = int(curated_recall["caught"])
    cur_applicable = int(curated_recall["applicable"])
    cur_total = int(curated_recall["total"])
    cur_missed = list(curated_recall["missed"])

    catalog_recall_ok = (cat_total is not None and cat_total > 0 and cat_caught == cat_total)
    curated_recall_ok = (cur_applicable > 0 and len(cur_missed) == 0)
    recall_axis = {
        "catalog_caught": cat_caught,
        "catalog_total": cat_total,
        "catalog_rate": cat_rate,
        "curated_cases_caught": cur_caught,
        "curated_cases_applicable": cur_applicable,
        "curated_cases_total": cur_total,
        "curated_missed": cur_missed,
        "meets_target": catalog_recall_ok and curated_recall_ok,
    }

    # 2. Precision
    precision_axis = {
        "high_noise_moved_count": len(active_lf_high_noise_moved),
        "high_noise_moved": [{"id": rid, "hits": hits} for rid, hits in active_lf_high_noise_moved],
        "active_famous_moved_count": active_lf_moved_count,
        "target_max": targets["high_noise_moved_max"],
        "meets_target": len(active_lf_high_noise_moved) <= targets["high_noise_moved_max"],
    }

    # 3. Coverage & Volume
    wp_coverage = (
        round(wp_curated_count / wp_total_count, 4)
        if (wp_curated_count is not None and wp_total_count)
        else None
    )
    coverage_meets = (
        total_rows >= targets["curated_rows_min"]
        and wp_coverage is not None
        and wp_coverage >= targets["wikipedia_coverage_min"]
        and len(fields_meeting_depth) >= targets["fields_meeting_depth_min"]
        and top_field_share <= targets["max_field_share_max"]
        and len(bundle_rows) <= targets["bundles_max"]
    )
    coverage_axis = {
        "curated_rows": total_rows,
        "curated_rows_target_min": targets["curated_rows_min"],
        "wikipedia_curated": wp_curated_count,
        "wikipedia_total": wp_total_count,
        "wikipedia_coverage": wp_coverage,
        "wikipedia_coverage_target_min": targets["wikipedia_coverage_min"],
        "fields_meeting_depth": len(fields_meeting_depth),
        "fields_total": len(ALL_MATH_ARXIV_CATEGORIES),
        "fields_meeting_depth_codes": fields_meeting_depth,
        "covered_fields": covered_fields,
        "max_field": top_field,
        "max_field_count": top_field_count,
        "max_field_share": top_field_share,
        "max_field_share_target_max": targets["max_field_share_max"],
        "bundles_count": len(bundle_rows),
        "bundles_target_max": targets["bundles_max"],
        "meets_target": coverage_meets,
    }

    # 4. Freshness & Grounding
    ml_fresh_rate = round(len(ml_fresh_30d) / ml_active_total, 4) if ml_active_total else None
    famous_fresh_rate = round(len(famous_fresh_30d) / famous_active_total, 4) if famous_active_total else None
    hygiene_clean = (
        len(hard_errors) == 0
        and len(attention_mismatches) == 0
        and len(missing_famous_aliases) == 0
    )
    freshness_meets = (
        hygiene_clean
        and len(active_lf_unchecked) <= targets["unchecked_famous_max"]
        and (ml_fresh_rate is not None and ml_fresh_rate >= targets["ml_fresh_30d_min"])
    )
    freshness_axis = {
        "window_days": freshness_window_days,
        "cutoff_date": freshness_cutoff,
        "ml_active_total": ml_active_total,
        "ml_active_fresh_30d": len(ml_fresh_30d),
        "ml_active_fresh_30d_rate": ml_fresh_rate,
        "ml_active_stale_30d": ml_stale_30d,
        "ml_fresh_target_min": targets["ml_fresh_30d_min"],
        "famous_active_total": famous_active_total,
        "famous_active_fresh_30d": len(famous_fresh_30d),
        "famous_active_fresh_30d_rate": famous_fresh_rate,
        "unchecked_famous_count": len(active_lf_unchecked),
        "unchecked_famous_target_max": targets["unchecked_famous_max"],
        "hard_errors_count": len(hard_errors),
        "attention_mismatches_count": len(attention_mismatches),
        "missing_famous_aliases_count": len(missing_famous_aliases),
        "hygiene_clean": hygiene_clean,
        "meets_target": freshness_meets,
    }

    # 5. Scalability & Health
    sources = meta.get("sources") if isinstance(meta.get("sources"), dict) else {}
    raw_vh_summary = sources.get("venue_health_summary")
    venue_health_summary = dict(raw_vh_summary) if isinstance(raw_vh_summary, dict) else None
    raw_vh = sources.get("venue_health") if isinstance(sources.get("venue_health"), dict) else {}
    degraded_venues = sorted(
        name for name, info in raw_vh.items() if isinstance(info, dict) and info.get("status") == "degraded"
    )
    fallback_venues = sorted(
        name for name, info in raw_vh.items() if isinstance(info, dict) and info.get("status") == "fallback"
    )
    if venue_health_summary is None and raw_vh:
        counts = Counter(info.get("status", "degraded") for info in raw_vh.values() if isinstance(info, dict))
        venue_health_summary = {
            "ok": counts.get("ok", 0),
            "fallback": counts.get("fallback", 0),
            "degraded": counts.get("degraded", 0),
        }
    curated_unchecked_rate = (
        round(curated_non_settled_unchecked / curated_non_settled_total, 4)
        if curated_non_settled_total
        else None
    )
    meta_generated_at = str(meta.get("generated_at") or "").strip()
    degraded_count = (
        int(venue_health_summary.get("degraded", 0))
        if isinstance(venue_health_summary, dict)
        else None
    )
    health_meets = (
        degraded_count is not None
        and degraded_count <= targets["degraded_venues_max"]
        and curated_non_settled_unchecked == 0
    )
    health_axis = {
        "venue_health_summary": venue_health_summary,
        "degraded_venues": degraded_venues,
        "fallback_venues": fallback_venues,
        "last_drift_checked_at": last_drift_checked_at,
        "meta_generated_at": meta_generated_at,
        "curated_non_settled_total": curated_non_settled_total,
        "curated_non_settled_unchecked": curated_non_settled_unchecked,
        "curated_unchecked_rate": curated_unchecked_rate,
        "meets_target": health_meets,
    }

    return {
        "as_of": today_date.isoformat(),
        "targets": targets,
        "axes": {
            "recall": recall_axis,
            "precision": precision_axis,
            "coverage_and_volume": coverage_axis,
            "freshness_and_grounding": freshness_axis,
            "scalability_and_health": health_axis,
        },
    }


def audit_curated(
    curated_path: Path = DEFAULT_CURATED,
    problems_path: Path | None = DEFAULT_PROBLEMS,
    meta_path: Path | None = _UNSET,
    *,
    stale_cutoff: str = "2025-01-01",
    recent_cutoff: str = "2026-09-01",
    today: datetime.date | None = None,
    freshness_window_days: int = 30,
) -> dict[str, Any]:
    """Audit curated.csv schema hygiene, coverage balance, freshness, consistency, and Direction B scorecard."""
    hard_errors: list[str] = []
    warnings: list[str] = []

    today_date = today or datetime.datetime.now(datetime.timezone.utc).date()
    freshness_cutoff = (today_date - datetime.timedelta(days=freshness_window_days)).isoformat()

    if meta_path is _UNSET:
        resolved_meta_path: Path | None = (
            problems_path.parent / "meta.json" if problems_path is not None else None
        )
    else:
        resolved_meta_path = meta_path

    with curated_path.open(newline="", encoding="utf-8") as handle:
        reader = csv.DictReader(handle)
        if reader.fieldnames != list(CURATED_FIELDS):
            hard_errors.append(
                f"Header mismatch: got {reader.fieldnames!r}, expected {list(CURATED_FIELDS)!r}"
            )
            return {"hard_errors": hard_errors, "warnings": warnings, "metrics": {}, "scorecard": {}}
        rows = list(reader)

    problems_by_id: dict[str, dict[str, str]] = {}
    wp_total_count: int | None = None
    wp_curated_count: int | None = None
    if problems_path is not None and problems_path.is_file():
        wp_total = 0
        wp_curated = 0
        with problems_path.open(newline="", encoding="utf-8") as handle:
            for prow in csv.DictReader(handle):
                problems_by_id[prow["id"]] = prow
                origins = {tok.lower() for tok in parse_semicolon_tokens(prow.get("origin", ""))}
                if "wikipedia" in origins:
                    wp_total += 1
                    if "curated" in origins or (prow.get("tier") or "").strip() in CURATED_TIERS:
                        wp_curated += 1
        wp_total_count = wp_total
        wp_curated_count = wp_curated

    meta = _load_meta_json(resolved_meta_path)

    seen_ids: set[str] = set()
    alias_owners: dict[str, str] = {}
    watch_queries_by_id: dict[str, str] = {}
    tier_counts: Counter[str] = Counter()
    field_counts: Counter[str] = Counter()
    field_landmark_counts: Counter[str] = Counter()
    active_lf_stale_old: list[str] = []
    active_lf_stale_mid: list[str] = []
    active_lf_unchecked: list[str] = []
    active_lf_moved_count = 0
    active_lf_high_noise_moved: list[tuple[str, int]] = []
    ml_active_ids: list[str] = []
    ml_fresh_30d: list[str] = []
    ml_stale_30d: list[str] = []
    famous_active_ids: list[str] = []
    famous_fresh_30d: list[str] = []
    bundle_rows: list[str] = []
    attention_mismatches: list[str] = []
    missing_famous_aliases: list[str] = []
    missing_source_url: list[str] = []
    missing_watch_query: list[str] = []
    drift_checked_ats: list[str] = []
    curated_non_settled_total = 0
    curated_non_settled_unchecked = 0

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
        verified_at = row["verified_at"].strip()
        source_url = row["source_url"].strip()
        watch_query = row["watch_query"].strip()
        aliases_raw = row["aliases"].strip()

        if not rid:
            hard_errors.append(f"Line {idx}: empty id")
            continue
        if rid in seen_ids:
            hard_errors.append(f"Line {idx}: duplicate id {rid!r}")
        seen_ids.add(rid)
        watch_queries_by_id[rid] = watch_query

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
        ev_valid = _valid_iso_date(evidence_date)
        if not ev_valid:
            hard_errors.append(f"Line {idx} ({rid}): invalid evidence_date {evidence_date!r}")
        va_valid = _valid_iso_date(verified_at)
        if not va_valid:
            hard_errors.append(f"Line {idx} ({rid}): invalid verified_at {verified_at!r}")
        if ev_valid and va_valid and verified_at < evidence_date:
            hard_errors.append(
                f"Line {idx} ({rid}): verified_at {verified_at!r} precedes evidence_date {evidence_date!r}"
            )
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
        if tier in ("millennium", "landmark"):
            field_landmark_counts[field] += 1

        if tier in ("millennium", "landmark") and not aliases_raw:
            missing_famous_aliases.append(rid)

        if tier in ("landmark", "frontier") and _BUNDLE_ID_RE.search(rid):
            bundle_rows.append(rid)

        is_active_ml = tier in ("millennium", "landmark") and status in ("open", "bounded")
        if is_active_ml:
            ml_active_ids.append(rid)
            if va_valid and verified_at >= freshness_cutoff:
                ml_fresh_30d.append(rid)
            else:
                ml_stale_30d.append(rid)

        is_active_famous = tier in ("millennium", "landmark", "frontier") and status in (
            "open",
            "bounded",
        )
        if is_active_famous:
            famous_active_ids.append(rid)
            if va_valid and verified_at >= freshness_cutoff:
                famous_fresh_30d.append(rid)
            if evidence_date < stale_cutoff:
                active_lf_stale_old.append(rid)
            if evidence_date < recent_cutoff:
                active_lf_stale_mid.append(rid)

        prow = problems_by_id.get(rid)
        if prow is not None:
            drift = (prow.get("drift") or "").strip()
            hits = int(prow.get("drift_hits") or 0)
            checked_at = (prow.get("drift_checked_at") or "").strip()
            if checked_at:
                drift_checked_ats.append(checked_at)
            if status != "settled":
                curated_non_settled_total += 1
                if drift == "unchecked":
                    curated_non_settled_unchecked += 1
            if is_active_famous:
                if drift == "unchecked":
                    active_lf_unchecked.append(rid)
                elif drift == "moved":
                    active_lf_moved_count += 1
                    if hits >= 10:
                        active_lf_high_noise_moved.append((rid, hits))
            tm_path = (prow.get("truth_mines_path") or "").strip()
            if _HELD_BY_OURS_RE.search(boundary) and attention != "ours":
                attention_mismatches.append(f"{rid}: boundary claims Truth Mines record but attention={attention}")
            if attention == "ours" and not tm_path:
                attention_mismatches.append(f"{rid}: attention=ours but truth_mines_path is empty")

    zero_fields = sorted(c for c in ALL_MATH_ARXIV_CATEGORIES if field_counts[c] == 0)
    covered_fields = len(ALL_MATH_ARXIV_CATEGORIES) - len(zero_fields)
    fields_meeting_depth = sorted(
        c
        for c in ALL_MATH_ARXIV_CATEGORIES
        if field_counts[c] >= DIRECTION_B_TARGETS["field_min_curated"]
        and field_landmark_counts[c] >= DIRECTION_B_TARGETS["field_min_landmarks"]
    )
    top_field, top_field_count = field_counts.most_common(1)[0] if field_counts else ("", 0)
    top_field_share = round(top_field_count / len(rows), 4) if rows else 0.0
    last_drift_checked_at = max(drift_checked_ats, default="")
    curated_recall = evaluate_curated_drift_recall(watch_queries_by_id)

    scorecard = _build_scorecard(
        today_date=today_date,
        freshness_window_days=freshness_window_days,
        freshness_cutoff=freshness_cutoff,
        meta=meta,
        curated_recall=curated_recall,
        total_rows=len(rows),
        covered_fields=covered_fields,
        fields_meeting_depth=fields_meeting_depth,
        top_field=top_field,
        top_field_count=top_field_count,
        top_field_share=top_field_share,
        bundle_rows=bundle_rows,
        wp_curated_count=wp_curated_count,
        wp_total_count=wp_total_count,
        active_lf_moved_count=active_lf_moved_count,
        active_lf_high_noise_moved=active_lf_high_noise_moved,
        active_lf_unchecked=active_lf_unchecked,
        ml_active_total=len(ml_active_ids),
        ml_fresh_30d=ml_fresh_30d,
        ml_stale_30d=ml_stale_30d,
        famous_active_total=len(famous_active_ids),
        famous_fresh_30d=famous_fresh_30d,
        hard_errors=hard_errors,
        attention_mismatches=attention_mismatches,
        missing_famous_aliases=missing_famous_aliases,
        last_drift_checked_at=last_drift_checked_at,
        curated_non_settled_total=curated_non_settled_total,
        curated_non_settled_unchecked=curated_non_settled_unchecked,
    )

    if missing_famous_aliases:
        warnings.append(f"{len(missing_famous_aliases)} millennium/landmark rows lack aliases")
    if attention_mismatches:
        warnings.append(f"{len(attention_mismatches)} attention/truth_mines_path mismatches")
    if bundle_rows:
        warnings.append(f"{len(bundle_rows)} multi-problem bundle rows remain")
    if zero_fields:
        warnings.append(f"{len(zero_fields)} arXiv math.* fields have 0 curated entries")
    if ml_stale_30d:
        warnings.append(
            f"{len(ml_stale_30d)} open/bounded millennium/landmark rows have verified_at < {freshness_cutoff}"
        )
    if active_lf_stale_old:
        warnings.append(f"{len(active_lf_stale_old)} open/bounded famous rows have evidence_date < {stale_cutoff}")
    if active_lf_unchecked:
        warnings.append(f"{len(active_lf_unchecked)} open/bounded famous rows have drift=unchecked")

    metrics = {
        "total_rows": len(rows),
        "by_tier": dict(tier_counts),
        "covered_fields": covered_fields,
        "total_fields": len(ALL_MATH_ARXIV_CATEGORIES),
        "fields_meeting_depth_count": len(fields_meeting_depth),
        "fields_meeting_depth": fields_meeting_depth,
        "zero_coverage_fields": zero_fields,
        "top_field": top_field,
        "top_field_count": top_field_count,
        "top_field_share": top_field_share,
        "wikipedia_curated_count": wp_curated_count,
        "wikipedia_total_count": wp_total_count,
        "wikipedia_coverage": scorecard["axes"]["coverage_and_volume"]["wikipedia_coverage"],
        "missing_source_url": missing_source_url,
        "missing_watch_query": missing_watch_query,
        "missing_famous_aliases_count": len(missing_famous_aliases),
        "missing_famous_aliases": missing_famous_aliases,
        "bundle_rows_count": len(bundle_rows),
        "bundle_rows": bundle_rows,
        "attention_mismatches": attention_mismatches,
        "ml_active_total": len(ml_active_ids),
        "ml_active_fresh_30d_count": len(ml_fresh_30d),
        "ml_active_fresh_30d_rate": scorecard["axes"]["freshness_and_grounding"]["ml_active_fresh_30d_rate"],
        "ml_active_stale_30d": ml_stale_30d,
        "famous_active_total": len(famous_active_ids),
        "famous_active_fresh_30d_count": len(famous_fresh_30d),
        "active_famous_stale_pre_2025_count": len(active_lf_stale_old),
        "active_famous_stale_pre_2025": active_lf_stale_old,
        "active_famous_stale_pre_2026_09_count": len(active_lf_stale_mid),
        "active_famous_unchecked_count": len(active_lf_unchecked),
        "active_famous_unchecked": active_lf_unchecked,
        "active_famous_moved_count": active_lf_moved_count,
        "active_famous_high_noise_moved_count": len(active_lf_high_noise_moved),
        "active_famous_high_noise_moved": active_lf_high_noise_moved,
        "last_drift_checked_at": last_drift_checked_at,
    }
    return {
        "hard_errors": hard_errors,
        "warnings": warnings,
        "metrics": metrics,
        "scorecard": scorecard,
    }


def format_scorecard(scorecard: dict[str, Any]) -> str:
    """Format the 5-axis Direction B quality scorecard as readable plain text."""
    axes = scorecard.get("axes")
    if not isinstance(axes, dict):
        return ""

    def _badge(passed: bool) -> str:
        return "[PASS]" if passed else "[GAP]"

    r = axes["recall"]
    if r["catalog_caught"] is not None and r["catalog_total"] is not None:
        cat_pct = f"{r['catalog_rate'] * 100:.1f}%" if r["catalog_rate"] is not None else "n/a"
        cat_str = f"{r['catalog_caught']}/{r['catalog_total']} ({cat_pct}, target 100%)"
    else:
        cat_str = "n/a (meta.json missing)"
    cur_reg_str = (
        f"{r['curated_cases_caught']}/{r['curated_cases_applicable']} "
        f"(defined {r['curated_cases_total']}, missed {len(r['curated_missed'])})"
    )

    p = axes["precision"]
    c = axes["coverage_and_volume"]
    if c["wikipedia_curated"] is not None and c["wikipedia_total"] is not None:
        wp_pct = f"{c['wikipedia_coverage'] * 100:.1f}%" if c["wikipedia_coverage"] is not None else "n/a"
        wp_str = f"{c['wikipedia_curated']}/{c['wikipedia_total']} ({wp_pct}, target >=80%)"
    else:
        wp_str = "n/a (problems.csv missing)"

    f = axes["freshness_and_grounding"]
    if f["ml_active_fresh_30d_rate"] is not None:
        ml_str = f"{f['ml_active_fresh_30d']}/{f['ml_active_total']} ({f['ml_active_fresh_30d_rate'] * 100:.1f}%, target 100%)"
    else:
        ml_str = f"{f['ml_active_fresh_30d']}/{f['ml_active_total']} (n/a)"
    if f["famous_active_fresh_30d_rate"] is not None:
        fam_str = f"{f['famous_active_fresh_30d']}/{f['famous_active_total']} ({f['famous_active_fresh_30d_rate'] * 100:.1f}%)"
    else:
        fam_str = f"{f['famous_active_fresh_30d']}/{f['famous_active_total']}"

    h = axes["scalability_and_health"]
    vh = h["venue_health_summary"]
    if isinstance(vh, dict):
        vh_str = f"ok={vh.get('ok', 0)} fallback={vh.get('fallback', 0)} degraded={vh.get('degraded', 0)}"
        if h["degraded_venues"]:
            vh_str += f" (degraded: {', '.join(h['degraded_venues'])})"
    else:
        vh_str = "n/a (meta.json missing)"
    drift_ts = h["last_drift_checked_at"] or "n/a"
    if h["curated_unchecked_rate"] is not None:
        unch_str = (
            f"{h['curated_non_settled_unchecked']}/{h['curated_non_settled_total']} "
            f"({h['curated_unchecked_rate'] * 100:.1f}%)"
        )
    else:
        unch_str = "n/a"

    lines = [
        f"=== Direction B 5-Axis Quality Scorecard (as of {scorecard.get('as_of', '')}) ===",
        f"1. Recall:                catalog={cat_str} | curated_regression={cur_reg_str} {_badge(r['meets_target'])}",
        (
            f"2. Precision:             high-noise moved (>=10 hits)={p['high_noise_moved_count']} "
            f"(target <={p['target_max']}; active famous moved={p['active_famous_moved_count']}) {_badge(p['meets_target'])}"
        ),
        (
            f"3. Coverage & Volume:     curated={c['curated_rows']} (target >={c['curated_rows_target_min']}) | "
            f"wikipedia={wp_str} | fields(>=10 & >=3 M+L)={c['fields_meeting_depth']}/{c['fields_total']} (target 30/30) | "
            f"max_field={c['max_field']} {c['max_field_share'] * 100:.1f}% (target <={c['max_field_share_target_max'] * 100:.0f}%) | "
            f"bundles={c['bundles_count']} (target {c['bundles_target_max']}) {_badge(c['meets_target'])}"
        ),
        (
            f"4. Freshness & Grounding: M+L verified<={f['window_days']}d={ml_str} | "
            f"M+L+F verified<={f['window_days']}d={fam_str} | "
            f"unchecked_famous={f['unchecked_famous_count']} (target {f['unchecked_famous_target_max']}) | "
            f"hygiene: hard_errors={f['hard_errors_count']}, attention_mismatches={f['attention_mismatches_count']}, "
            f"missing_famous_aliases={f['missing_famous_aliases_count']} {_badge(f['meets_target'])}"
        ),
        (
            f"5. Scalability & Health:  venues: {vh_str} | last_drift_check={drift_ts} | "
            f"curated_unchecked={unch_str} {_badge(h['meets_target'])}"
        ),
    ]
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--curated", type=Path, default=DEFAULT_CURATED)
    parser.add_argument("--problems", type=Path, default=DEFAULT_PROBLEMS)
    parser.add_argument("--meta", type=Path, default=None)
    parser.add_argument("--today", type=str, default=None, help="Override UTC date (YYYY-MM-DD) for freshness window")
    parser.add_argument("--json", action="store_true", dest="as_json")
    parser.add_argument(
        "--strict",
        action="store_true",
        help="Exit 1 only on hard hygiene failures (hard_errors, attention_mismatches, or missing_famous_aliases)",
    )
    args = parser.parse_args(argv)

    today_override = datetime.date.fromisoformat(args.today) if args.today else None
    meta_arg: Path | None = args.meta if args.meta is not None else _UNSET
    result = audit_curated(args.curated, args.problems, meta_arg, today=today_override)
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
            f"freshness (open/bounded M+L+F): evidence pre-2025={m.get('active_famous_stale_pre_2025_count', 0)}, "
            f"evidence pre-2026-09={m.get('active_famous_stale_pre_2026_09_count', 0)}, "
            f"unchecked={m.get('active_famous_unchecked_count', 0)}, "
            f"high-noise moved(>=10)={m.get('active_famous_high_noise_moved_count', 0)}"
        )
        print(
            f"hygiene: hard_errors={len(result['hard_errors'])}, "
            f"bundles={m.get('bundle_rows_count', 0)}, "
            f"attention_mismatches={len(m.get('attention_mismatches', []))}, "
            f"missing_famous_aliases={m.get('missing_famous_aliases_count', 0)}"
        )
        sc_text = format_scorecard(result.get("scorecard") or {})
        if sc_text:
            print()
            print(sc_text)
        if result["hard_errors"]:
            print("\nHARD ERRORS:")
            for err in result["hard_errors"]:
                print(f"  - {err}")
        if result["warnings"]:
            print("\nWARNINGS:")
            for w in result["warnings"]:
                print(f"  - {w}")

    if args.strict and has_hard_hygiene_failures(result):
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
