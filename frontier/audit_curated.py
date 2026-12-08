"""Deterministic hygiene audit and factual metrics for frontier/curated.csv and frontier/notes/.

Usage, from the repository root:

    python3 frontier/audit_curated.py
    python3 frontier/audit_curated.py --json
    python3 frontier/audit_curated.py --strict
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
import notes_index

DEFAULT_CURATED = HERE / "curated.csv"
DEFAULT_PROBLEMS = HERE / "data" / "problems.csv"
DEFAULT_META = HERE / "data" / "meta.json"

_UNSET: Any = object()
_ISO_DATE_RE = re.compile(r"^\d{4}-\d{2}-\d{2}$")
_PRIVATE_PATH_RE = re.compile(r"(/home/[a-zA-Z0-9._-]+/|/Users/[a-zA-Z0-9._-]+/)")
_HELD_BY_OURS_RE = re.compile(r"held by truth mines|truth-mines holds", re.I)


def _valid_iso_date(value: str) -> bool:
    if not _ISO_DATE_RE.match(value):
        return False
    try:
        datetime.date.fromisoformat(value)
    except ValueError:
        return False
    return True


def _as_int(value: Any) -> int | None:
    if isinstance(value, int) and not isinstance(value, bool):
        return value
    return None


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
    """Audit curated.csv schema hygiene and compute factual descriptive metrics."""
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
            return {"hard_errors": hard_errors, "warnings": warnings, "metrics": {}}
        rows = list(reader)

    problems_by_id: dict[str, dict[str, str]] = {}
    if problems_path is not None and problems_path.is_file():
        with problems_path.open(newline="", encoding="utf-8") as handle:
            for prow in csv.DictReader(handle):
                pid = (prow.get("id") or "").strip()
                if pid:
                    problems_by_id[pid] = prow

    meta = _load_meta_json(resolved_meta_path)

    seen_ids: set[str] = set()
    alias_owners: dict[str, str] = {}
    watch_queries_by_id: dict[str, str] = {}
    tier_counts: Counter[str] = Counter()
    field_counts: Counter[str] = Counter()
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

        if tier in ("millennium", "landmark") and not aliases_raw:
            missing_famous_aliases.append(rid)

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
    top_field, top_field_count = field_counts.most_common(1)[0] if field_counts else ("", 0)
    top_field_share = round(top_field_count / len(rows), 4) if rows else 0.0
    last_drift_checked_at = max(drift_checked_ats, default="")
    ml_fresh_rate = round(len(ml_fresh_30d) / len(ml_active_ids), 4) if ml_active_ids else None
    famous_fresh_rate = (
        round(len(famous_fresh_30d) / len(famous_active_ids), 4) if famous_active_ids else None
    )

    raw_recall = meta.get("recall") if isinstance(meta.get("recall"), dict) else {}
    cat_caught = _as_int(raw_recall.get("caught"))
    cat_total = _as_int(raw_recall.get("total"))
    cat_rate = round(cat_caught / cat_total, 4) if (cat_caught is not None and cat_total) else None
    curated_recall = evaluate_curated_drift_recall(watch_queries_by_id)
    recall_metrics = {
        "catalog_caught": cat_caught,
        "catalog_total": cat_total,
        "catalog_rate": cat_rate,
        "curated_cases_caught": int(curated_recall["caught"]),
        "curated_cases_applicable": int(curated_recall["applicable"]),
        "curated_cases_total": int(curated_recall["total"]),
        "curated_missed": list(curated_recall["missed"]),
    }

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
    meta_generated_at = str(meta.get("generated_at") or "").strip()

    if missing_famous_aliases:
        warnings.append(f"{len(missing_famous_aliases)} millennium/landmark rows lack aliases")
    if attention_mismatches:
        warnings.append(f"{len(attention_mismatches)} attention/truth_mines_path mismatches")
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
        "as_of": today_date.isoformat(),
        "freshness_window_days": freshness_window_days,
        "freshness_cutoff": freshness_cutoff,
        "total_rows": len(rows),
        "by_tier": dict(tier_counts),
        "covered_fields": covered_fields,
        "total_fields": len(ALL_MATH_ARXIV_CATEGORIES),
        "zero_coverage_fields": zero_fields,
        "top_field": top_field,
        "top_field_count": top_field_count,
        "top_field_share": top_field_share,
        "missing_source_url": missing_source_url,
        "missing_watch_query": missing_watch_query,
        "missing_famous_aliases_count": len(missing_famous_aliases),
        "missing_famous_aliases": missing_famous_aliases,
        "attention_mismatches": attention_mismatches,
        "ml_active_total": len(ml_active_ids),
        "ml_active_fresh_30d_count": len(ml_fresh_30d),
        "ml_active_fresh_30d_rate": ml_fresh_rate,
        "ml_active_stale_30d": ml_stale_30d,
        "famous_active_total": len(famous_active_ids),
        "famous_active_fresh_30d_count": len(famous_fresh_30d),
        "famous_active_fresh_30d_rate": famous_fresh_rate,
        "active_famous_stale_pre_2025_count": len(active_lf_stale_old),
        "active_famous_stale_pre_2025": active_lf_stale_old,
        "active_famous_stale_pre_2026_09_count": len(active_lf_stale_mid),
        "active_famous_unchecked_count": len(active_lf_unchecked),
        "active_famous_unchecked": active_lf_unchecked,
        "active_famous_moved_count": active_lf_moved_count,
        "active_famous_high_noise_moved_count": len(active_lf_high_noise_moved),
        "active_famous_high_noise_moved": [
            {"id": rid, "hits": hits} for rid, hits in active_lf_high_noise_moved
        ],
        "curated_non_settled_total": curated_non_settled_total,
        "curated_non_settled_unchecked": curated_non_settled_unchecked,
        "last_drift_checked_at": last_drift_checked_at,
        "recall": recall_metrics,
        "venue_health_summary": venue_health_summary,
        "degraded_venues": degraded_venues,
        "fallback_venues": fallback_venues,
        "meta_generated_at": meta_generated_at,
    }
    notes_dir = curated_path.parent / "notes"
    if notes_dir.is_dir():
        hard_errors.extend(notes_index.validate_notes(notes_dir, repo_root=curated_path.parent.parent))
    return {
        "hard_errors": hard_errors,
        "warnings": warnings,
        "metrics": metrics,
    }


def _format_rate(count: int, total: int, rate: float | None) -> str:
    if rate is not None:
        return f"{count}/{total} ({rate * 100:.1f}%)"
    return f"{count}/{total}"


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
        if m:
            print(f"curated.csv rows: {m['total_rows']} | tiers: {m['by_tier']}")
            print(
                f"field coverage: {m['covered_fields']}/{m['total_fields']} "
                f"(zero: {len(m['zero_coverage_fields'])}, top: {m['top_field']} "
                f"{m['top_field_count']} = {m['top_field_share'] * 100:.1f}%)"
            )
            ml_str = _format_rate(
                m["ml_active_fresh_30d_count"], m["ml_active_total"], m["ml_active_fresh_30d_rate"]
            )
            fam_str = _format_rate(
                m["famous_active_fresh_30d_count"],
                m["famous_active_total"],
                m["famous_active_fresh_30d_rate"],
            )
            print(
                f"freshness (as of {m['as_of']}, <={m['freshness_window_days']}d): "
                f"M+L={ml_str}, M+L+F={fam_str} | "
                f"evidence pre-2025={m['active_famous_stale_pre_2025_count']}, "
                f"pre-2026-09={m['active_famous_stale_pre_2026_09_count']}"
            )
            print(
                f"drift: active famous moved={m['active_famous_moved_count']} "
                f"(high-noise >=10={m['active_famous_high_noise_moved_count']}), "
                f"unchecked={m['active_famous_unchecked_count']} | "
                f"non-settled unchecked={m['curated_non_settled_unchecked']}/{m['curated_non_settled_total']} | "
                f"last_check={m['last_drift_checked_at'] or 'n/a'}"
            )
            r = m["recall"]
            if r["catalog_caught"] is not None and r["catalog_total"] is not None:
                cat_str = _format_rate(r["catalog_caught"], r["catalog_total"], r["catalog_rate"])
            else:
                cat_str = "n/a (meta.json missing)"
            print(
                f"recall: catalog={cat_str} | curated_regression="
                f"{r['curated_cases_caught']}/{r['curated_cases_applicable']} "
                f"(defined {r['curated_cases_total']}, missed {len(r['curated_missed'])})"
            )
            vh = m["venue_health_summary"]
            if isinstance(vh, dict):
                vh_str = f"ok={vh.get('ok', 0)} fallback={vh.get('fallback', 0)} degraded={vh.get('degraded', 0)}"
                if m["degraded_venues"]:
                    vh_str += f" (degraded: {', '.join(m['degraded_venues'])})"
            else:
                vh_str = "n/a (meta.json missing)"
            print(f"venues: {vh_str}")
            print(
                f"hygiene: hard_errors={len(result['hard_errors'])}, "
                f"attention_mismatches={len(m['attention_mismatches'])}, "
                f"missing_famous_aliases={m['missing_famous_aliases_count']}"
            )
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
