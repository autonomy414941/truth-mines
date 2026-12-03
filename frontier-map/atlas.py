"""Deterministic generator for the self-contained editorial frontier-map/atlas.html."""
from __future__ import annotations

import argparse
import csv
import json
import os
import sys
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

from frontiers import CURATED_TIERS, load_curated_problems, parse_drift_note
from venues import ALL_MATH_ARXIV_CATEGORIES

DEFAULT_CURATED = HERE / "curated.csv"
DEFAULT_DATA_DIR = HERE / "data"
DEFAULT_ATLAS_OUT = HERE / "atlas.html"

# Five canonical mathematical regions covering all 30 arXiv math.* fields exactly once.
MATH_REGIONS: tuple[dict[str, Any], ...] = (
    {
        "id": "combinatorics-discrete",
        "name": "Combinatorics, Discrete & Optimization",
        "codes": ("math.CO", "math.MG", "math.OC", "math.IT"),
    },
    {
        "id": "number-theory-ag",
        "name": "Number Theory & Algebraic Geometry",
        "codes": ("math.NT", "math.AG"),
    },
    {
        "id": "algebra-foundations",
        "name": "Algebra & Foundations",
        "codes": ("math.LO", "math.CT", "math.GR", "math.RA", "math.RT", "math.AC", "math.KT"),
    },
    {
        "id": "geometry-topology",
        "name": "Geometry & Topology",
        "codes": ("math.DG", "math.GT", "math.AT", "math.GN", "math.SG"),
    },
    {
        "id": "analysis-physics",
        "name": "Analysis, Dynamics, Probability & Physics",
        "codes": (
            "math.CA",
            "math.CV",
            "math.FA",
            "math.OA",
            "math.AP",
            "math.DS",
            "math.SP",
            "math.PR",
            "math.ST",
            "math.MP",
            "math.QA",
            "math.NA",
        ),
    },
)


def _verify_region_partition() -> None:
    seen: list[str] = []
    for region in MATH_REGIONS:
        seen.extend(region["codes"])
    if len(seen) != len(set(seen)) or set(seen) != set(ALL_MATH_ARXIV_CATEGORIES):
        missing = sorted(set(ALL_MATH_ARXIV_CATEGORIES) - set(seen))
        extra = sorted(set(seen) - set(ALL_MATH_ARXIV_CATEGORIES))
        raise ValueError(f"MATH_REGIONS partition mismatch: missing={missing}, extra={extra}")


_verify_region_partition()


def _read_csv(path: Path) -> list[dict[str, str]]:
    if not path.is_file():
        return []
    with path.open(newline="", encoding="utf-8") as handle:
        return list(csv.DictReader(handle))


def _safe_json_for_script(payload: object) -> str:
    raw = json.dumps(payload, separators=(",", ":"), sort_keys=True, ensure_ascii=False)
    return raw.replace("</", "<\\/").replace("\u2028", "\\u2028").replace("\u2029", "\\u2029")


def build_atlas_payload(
    *,
    curated_path: Path = DEFAULT_CURATED,
    data_dir: Path = DEFAULT_DATA_DIR,
) -> dict[str, Any]:
    """Load unified frontier-map files into the compact deterministic JSON payload for atlas.html."""
    data_dir = Path(data_dir)
    curated_entries = load_curated_problems(Path(curated_path))
    curated_aliases = {entry.id: list(entry.aliases) for entry in curated_entries}
    curated_editorial_order = {entry.id: idx for idx, entry in enumerate(curated_entries)}

    problems_rows = _read_csv(data_dir / "problems.csv")
    landscape_rows = _read_csv(data_dir / "landscape.csv")
    meta_path = data_dir / "meta.json"
    meta = json.loads(meta_path.read_text(encoding="utf-8")) if meta_path.is_file() else {}

    curated_items: list[dict[str, Any]] = []
    catalog_items: list[list[str]] = []
    ours_curated_by_field: dict[str, int] = {}

    for row in problems_rows:
        tier = (row.get("tier") or "").strip()
        if tier in CURATED_TIERS:
            rid = (row.get("id") or "").strip()
            drift_note = (row.get("drift_note") or "").strip()
            d_date, d_title, d_url = parse_drift_note(drift_note)
            if (row.get("attention") or "").strip() == "ours":
                fld = (row.get("field") or "").strip()
                if fld:
                    ours_curated_by_field[fld] = ours_curated_by_field.get(fld, 0) + 1
            curated_items.append(
                {
                    "aliases": curated_aliases.get(rid, []),
                    "attention": (row.get("attention") or "").strip(),
                    "boundary": (row.get("boundary") or "").strip(),
                    "drift": (row.get("drift") or "unchecked").strip(),
                    "drift_checked_at": (row.get("drift_checked_at") or "").strip(),
                    "drift_date": d_date,
                    "drift_hits": int(row.get("drift_hits") or 0),
                    "drift_title": d_title,
                    "drift_url": d_url,
                    "evidence": (row.get("evidence") or "").strip(),
                    "evidence_date": (row.get("evidence_date") or "").strip(),
                    "field": (row.get("field") or "").strip(),
                    "id": rid,
                    "order": curated_editorial_order.get(rid, 999999),
                    "origin": [tok.strip() for tok in (row.get("origin") or "").split(";") if tok.strip()],
                    "source_url": (row.get("source_url") or "").strip(),
                    "status": (row.get("status") or "").strip(),
                    "tier": tier,
                    "title": (row.get("title") or "").strip(),
                    "truth_mines_path": (row.get("truth_mines_path") or "").strip(),
                    "verification": (row.get("verification") or "").strip(),
                    "verified_at": (row.get("verified_at") or "").strip(),
                }
            )
        else:
            # Compact tuple encoding for catalog rows:
            # [id, title, field, status, verification, attention, origin, boundary, evidence, source_url, truth_mines_path]
            catalog_items.append(
                [
                    (row.get("id") or "").strip(),
                    (row.get("title") or "").strip(),
                    (row.get("field") or "").strip(),
                    (row.get("status") or "").strip(),
                    (row.get("verification") or "").strip(),
                    (row.get("attention") or "").strip(),
                    (row.get("origin") or "").strip(),
                    (row.get("boundary") or "").strip(),
                    (row.get("evidence") or "").strip(),
                    (row.get("source_url") or "").strip(),
                    (row.get("truth_mines_path") or "").strip(),
                ]
            )

    curated_items.sort(key=lambda item: (item["order"], item["id"]))
    for item in curated_items:
        item.pop("order", None)

    fields_map: dict[str, dict[str, Any]] = {}
    for row in landscape_rows:
        code = (row.get("field_code") or "").strip()
        if code not in ALL_MATH_ARXIV_CATEGORIES:
            continue
        fields_map[code] = {
            "aimpl_lists": int(row.get("aimpl_lists") or 0),
            "arxiv_recent": int(row.get("arxiv_recent") or 0),
            "code": code,
            "coverage_tier": (row.get("coverage_tier") or "low").strip(),
            "curated_bounded": int(row.get("curated_bounded") or 0),
            "curated_claimed": int(row.get("curated_claimed") or 0),
            "curated_count": int(row.get("curated_count") or 0),
            "curated_open": int(row.get("curated_open") or 0),
            "curated_ours": ours_curated_by_field.get(code, 0),
            "curated_settled": int(row.get("curated_settled") or 0),
            "drift_moved": int(row.get("drift_moved") or 0),
            "external_open": int(row.get("external_open") or 0),
            "formal_conjectures_open": int(row.get("formal_conjectures_open") or 0),
            "hexagon_works": int(row.get("hexagon_works") or 0),
            "name": (row.get("field_name") or ALL_MATH_ARXIV_CATEGORIES[code]).strip(),
            "total_problems": int(row.get("total_problems") or 0),
            "truth_mines_count": int(row.get("truth_mines_count") or 0),
            "truth_mines_settled": int(row.get("truth_mines_settled") or 0),
        }

    # Ensure all 30 canonical fields always exist even on minimal fixtures
    for code, name in sorted(ALL_MATH_ARXIV_CATEGORIES.items()):
        fields_map.setdefault(
            code,
            {
                "aimpl_lists": 0,
                "arxiv_recent": 0,
                "code": code,
                "coverage_tier": "blind_spot",
                "curated_bounded": 0,
                "curated_claimed": 0,
                "curated_count": 0,
                "curated_open": 0,
                "curated_ours": 0,
                "curated_settled": 0,
                "drift_moved": 0,
                "external_open": 0,
                "formal_conjectures_open": 0,
                "hexagon_works": 0,
                "name": name,
                "total_problems": 0,
                "truth_mines_count": 0,
                "truth_mines_settled": 0,
            },
        )

    sources = meta.get("sources") or {}
    recall = meta.get("recall") or {"caught": 0, "total": 0}
    totals = meta.get("totals") or {}
    curated_moved_count = sum(1 for item in curated_items if item["drift"] == "moved")
    curated_ours_count = sum(1 for item in curated_items if item["attention"] == "ours")

    return {
        "catalog": catalog_items,
        "collections": meta.get("collections") or [],
        "curated": curated_items,
        "evidence": meta.get("evidence") or {},
        "fields": fields_map,
        "generated_at": str(meta.get("generated_at") or ""),
        "mode": str(meta.get("mode") or ""),
        "recall": {
            "caught": int(recall.get("caught") or 0),
            "total": int(recall.get("total") or 0),
        },
        "regions": [
            {"codes": list(region["codes"]), "id": region["id"], "name": region["name"]}
            for region in MATH_REGIONS
        ],
        "summary": {
            "curated_count": len(curated_items),
            "curated_moved": curated_moved_count,
            "curated_ours": curated_ours_count,
            "curated_status": totals.get("curated_status")
            or {
                "bounded": sum(1 for item in curated_items if item["status"] == "bounded"),
                "claimed": sum(1 for item in curated_items if item["status"] == "claimed"),
                "open": sum(1 for item in curated_items if item["status"] == "open"),
                "settled": sum(1 for item in curated_items if item["status"] == "settled"),
            },
            "fields_covered": int(totals.get("fields_covered") or sum(1 for f in fields_map.values() if f["coverage_tier"] != "blind_spot")),
            "fields_total": len(fields_map),
            "tier": totals.get("tier")
            or {
                "frontier": sum(1 for item in curated_items if item["tier"] == "frontier"),
                "landmark": sum(1 for item in curated_items if item["tier"] == "landmark"),
                "millennium": sum(1 for item in curated_items if item["tier"] == "millennium"),
                "watch": sum(1 for item in curated_items if item["tier"] == "watch"),
            },
            "total_problems": len(curated_items) + len(catalog_items),
            "truth_mines_open": int(totals.get("truth_mines_open") or 0),
            "truth_mines_questions": int(totals.get("truth_mines_questions") or 0),
            "truth_mines_settled": int(totals.get("truth_mines_settled") or 0),
        },
        "venue_health": sources.get("venue_health") or {},
        "venue_health_summary": sources.get("venue_health_summary") or {"degraded": 0, "fallback": 0, "ok": 0},
    }


_HTML_TEMPLATE = r"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Atlas of the Mathematical Frontier — Truth Mines</title>
<style>
:root {
  --bg: #FAF8F3;
  --surface: #FFFFFF;
  --surface-subtle: #F5F2EA;
  --surface-drawer: #FBF9F4;
  --border: #E5E0D5;
  --border-strong: #D2CBB9;
  --ink: #1A1917;
  --ink-secondary: #5C5850;
  --ink-muted: #847E73;

  --open: #1D4ED8;
  --open-ink: #1E40AF;
  --open-bg: #EFF6FF;
  --open-border: #BFDBFE;

  --bounded: #B45309;
  --bounded-ink: #92400E;
  --bounded-bg: #FFFBEB;
  --bounded-border: #FDE68A;

  --claimed: #C2410C;
  --claimed-ink: #9A3412;
  --claimed-bg: #FFF7ED;
  --claimed-border: #FED7AA;

  --settled: #15803D;
  --settled-ink: #166534;
  --settled-bg: #F0FDF4;
  --settled-border: #BBF7D0;

  --ours: #926C15;
  --ours-ink: #78550B;
  --ours-bg: #FEF9E7;
  --ours-border: #E8D49B;

  --lean-ink: #0F524C;
  --lean-bg: #F0FAF8;
  --lean-border: #B5E4DC;

  --cert-ink: #3730A3;
  --cert-bg: #F4F5FC;
  --cert-border: #D0D4F2;

  --font-serif: "Iowan Old Style", "Palatino Linotype", "Book Antiqua", Georgia, serif;
  --font-sans: -apple-system, BlinkMacSystemFont, "Segoe UI", system-ui, sans-serif;
  --font-mono: "SF Mono", ui-monospace, Menlo, Consolas, monospace;
}

*, *::before, *::after { box-sizing: border-box; }

html {
  background: var(--bg);
  color: var(--ink);
  font-family: var(--font-sans);
  font-size: 15px;
  line-height: 1.5;
  -webkit-font-smoothing: antialiased;
  scroll-behavior: smooth;
}

body {
  margin: 0;
  background: var(--bg);
  color: var(--ink);
}

a { color: var(--open-ink); text-decoration: none; }
a:hover { text-decoration: underline; }

button, input, select {
  font: inherit;
  color: inherit;
}

.page {
  max-width: 1320px;
  margin: 0 auto;
  padding: 28px 32px 64px;
}

/* --- Masthead --- */
.masthead {
  border-top: 2px solid var(--ink);
  border-bottom: 1px solid var(--border-strong);
  padding: 18px 0 24px;
}

.masthead-meta {
  display: flex;
  flex-wrap: wrap;
  justify-content: space-between;
  align-items: center;
  gap: 12px;
  font-size: 11.5px;
  letter-spacing: 0.08em;
  text-transform: uppercase;
  color: var(--ink-muted);
  margin-bottom: 14px;
}

.masthead-kicker {
  font-weight: 600;
  color: var(--ink-secondary);
}

.health-pill {
  display: inline-flex;
  align-items: center;
  gap: 7px;
  padding: 3px 10px;
  border-radius: 999px;
  border: 1px solid var(--border-strong);
  background: var(--surface);
  color: var(--ink-secondary);
  font-size: 11.5px;
  letter-spacing: 0.02em;
  text-transform: none;
  font-variant-numeric: tabular-nums;
  transition: border-color 0.15s ease, color 0.15s ease;
}
.health-pill:hover {
  border-color: var(--ink-secondary);
  color: var(--ink);
  text-decoration: none;
}

.dot {
  width: 7px;
  height: 7px;
  border-radius: 50%;
  display: inline-block;
  flex-shrink: 0;
}
.dot-ok { background: var(--settled); }
.dot-fallback { background: var(--bounded); }
.dot-degraded { background: var(--claimed); }

.masthead-title {
  font-family: var(--font-serif);
  font-size: clamp(30px, 3.6vw, 44px);
  font-weight: 400;
  letter-spacing: -0.015em;
  line-height: 1.12;
  margin: 0 0 8px;
  color: var(--ink);
}

.masthead-subtitle {
  margin: 0 0 22px;
  max-width: 780px;
  font-size: 15.5px;
  color: var(--ink-secondary);
  line-height: 1.5;
}

/* Proportion Ribbon */
.ribbon-block {
  margin-bottom: 20px;
}

.ribbon-header {
  display: flex;
  flex-wrap: wrap;
  justify-content: space-between;
  align-items: baseline;
  gap: 10px;
  margin-bottom: 8px;
}

.ribbon-label {
  font-size: 12px;
  font-weight: 600;
  letter-spacing: 0.05em;
  text-transform: uppercase;
  color: var(--ink-secondary);
}

.ribbon-legend {
  display: flex;
  flex-wrap: wrap;
  gap: 6px 14px;
  font-size: 12.5px;
  font-variant-numeric: tabular-nums;
}

.legend-btn {
  display: inline-flex;
  align-items: center;
  gap: 6px;
  padding: 2px 6px;
  margin: -2px -6px;
  border: none;
  background: transparent;
  cursor: pointer;
  color: var(--ink-secondary);
  border-radius: 4px;
  transition: background 0.12s ease, color 0.12s ease;
}
.legend-btn:hover {
  background: var(--surface-subtle);
  color: var(--ink);
}
.legend-btn strong {
  color: var(--ink);
  font-weight: 600;
}

.swatch {
  width: 9px;
  height: 9px;
  border-radius: 2px;
  display: inline-block;
}
.swatch-open { background: var(--open); }
.swatch-bounded { background: var(--bounded); }
.swatch-claimed { background: var(--claimed); }
.swatch-settled { background: var(--settled); }

.ribbon-bar {
  display: flex;
  height: 10px;
  border-radius: 3px;
  overflow: hidden;
  background: var(--border);
  gap: 1px;
}
.ribbon-seg {
  height: 100%;
  border: none;
  padding: 0;
  cursor: pointer;
  transition: opacity 0.15s ease;
}
.ribbon-seg:hover { opacity: 0.82; }
.ribbon-seg-open { background: var(--open); }
.ribbon-seg-bounded { background: var(--bounded); }
.ribbon-seg-claimed { background: var(--claimed); }
.ribbon-seg-settled { background: var(--settled); }

/* Vital Signs Grid */
.vitals {
  display: grid;
  grid-template-columns: repeat(4, minmax(0, 1fr));
  gap: 12px;
}

.vital-card {
  background: var(--surface);
  border: 1px solid var(--border);
  border-radius: 6px;
  padding: 13px 16px;
}
.vital-card-ours {
  border-color: var(--ours-border);
  background: linear-gradient(180deg, #FFFEFA 0%, var(--ours-bg) 100%);
}

.vital-label {
  font-size: 11.5px;
  font-weight: 600;
  letter-spacing: 0.05em;
  text-transform: uppercase;
  color: var(--ink-muted);
  margin-bottom: 4px;
}
.vital-card-ours .vital-label { color: var(--ours-ink); }

.vital-num {
  font-family: var(--font-serif);
  font-size: 28px;
  line-height: 1.1;
  font-variant-numeric: tabular-nums;
  color: var(--ink);
  margin-bottom: 4px;
}

.vital-sub {
  font-size: 11.5px;
  color: var(--ink-secondary);
  font-variant-numeric: tabular-nums;
}

/* --- Section Headings --- */
.section {
  margin-top: 34px;
}

.section-head {
  display: flex;
  flex-wrap: wrap;
  justify-content: space-between;
  align-items: flex-end;
  gap: 12px;
  margin-bottom: 14px;
  padding-bottom: 10px;
  border-bottom: 1px solid var(--border);
}

.section-title {
  font-family: var(--font-serif);
  font-size: 22px;
  font-weight: 400;
  margin: 0;
  color: var(--ink);
  line-height: 1.2;
}

.section-note {
  font-size: 12.5px;
  color: var(--ink-muted);
  display: flex;
  flex-wrap: wrap;
  align-items: center;
  gap: 12px;
}

.fog-key {
  display: inline-flex;
  align-items: center;
  gap: 5px;
}
.fog-swatch {
  width: 12px;
  height: 10px;
  border-radius: 2px;
  border: 1px solid var(--border-strong);
  background: repeating-linear-gradient(-45deg, #F4F0E6, #F4F0E6 3px, #E4DCCB 3px, #E4DCCB 4.5px);
  display: inline-block;
}

/* --- 30 Fields Cartographic Map --- */
.regions-wrap {
  display: flex;
  flex-direction: column;
  gap: 18px;
}

.region-pair {
  display: grid;
  grid-template-columns: 2fr 1fr;
  gap: 18px;
}

.region-block {
  min-width: 0;
}

.region-title {
  font-size: 11px;
  font-weight: 600;
  letter-spacing: 0.08em;
  text-transform: uppercase;
  color: var(--ink-muted);
  margin: 0 0 8px;
  display: flex;
  align-items: center;
  gap: 8px;
}
.region-title::after {
  content: "";
  flex: 1;
  height: 1px;
  background: var(--border);
}

.field-grid {
  display: grid;
  gap: 8px;
}
.field-grid-4 { grid-template-columns: repeat(4, minmax(0, 1fr)); }
.field-grid-2 { grid-template-columns: repeat(2, minmax(0, 1fr)); }
.field-grid-6 { grid-template-columns: repeat(6, minmax(0, 1fr)); }
.field-grid-7 { grid-template-columns: repeat(7, minmax(0, 1fr)); }
.field-grid-5 { grid-template-columns: repeat(5, minmax(0, 1fr)); }

.field-tile {
  display: flex;
  flex-direction: column;
  justify-content: space-between;
  text-align: left;
  background: var(--surface);
  border: 1px solid var(--border);
  border-radius: 6px;
  padding: 10px 11px 9px;
  cursor: pointer;
  min-height: 88px;
  transition: border-color 0.14s ease, box-shadow 0.14s ease, transform 0.1s ease;
}
.field-tile:hover {
  border-color: var(--ink-secondary);
  box-shadow: 0 2px 6px rgba(26, 25, 23, 0.06);
}
.field-tile:focus-visible {
  outline: 2px solid var(--open);
  outline-offset: 2px;
}
.field-tile.is-selected {
  border-color: var(--open);
  box-shadow: 0 0 0 2px rgba(29, 78, 216, 0.16);
  background: #FCFDFF;
}
.field-tile.is-fog {
  background: repeating-linear-gradient(-45deg, #F6F2E9, #F6F2E9 6px, #EFE9DC 6px, #EFE9DC 7px);
  border-style: dashed;
  border-color: var(--border-strong);
}
.field-tile.is-fog.is-selected {
  border-style: solid;
  border-color: var(--open);
}

.tile-top {
  display: flex;
  justify-content: space-between;
  align-items: center;
  gap: 6px;
  margin-bottom: 4px;
}

.tile-code {
  font-family: var(--font-mono);
  font-size: 11px;
  font-weight: 600;
  color: var(--ink-secondary);
  letter-spacing: -0.01em;
}

.tile-ours {
  font-family: var(--font-mono);
  font-size: 10.5px;
  font-weight: 600;
  color: var(--ours-ink);
  background: var(--ours-bg);
  border: 1px solid var(--ours-border);
  border-radius: 999px;
  padding: 0 5px;
  line-height: 1.5;
  white-space: nowrap;
}

.tile-fog-tag {
  font-size: 10px;
  color: var(--ink-muted);
  letter-spacing: 0.02em;
  white-space: nowrap;
}

.tile-name {
  font-size: 12.5px;
  font-weight: 600;
  color: var(--ink);
  line-height: 1.25;
  margin-bottom: 8px;
}

.tile-bar {
  display: flex;
  height: 4px;
  border-radius: 2px;
  overflow: hidden;
  background: #EAE5DA;
  margin-bottom: 6px;
  gap: 1px;
}
.tile-bar-seg { height: 100%; }

.tile-foot {
  display: flex;
  justify-content: space-between;
  align-items: center;
  gap: 4px;
  font-size: 11px;
  color: var(--ink-muted);
  font-variant-numeric: tabular-nums;
}
.tile-foot strong {
  color: var(--ink-secondary);
  font-weight: 600;
}
.tile-moved {
  color: var(--claimed-ink);
  font-weight: 500;
  white-space: nowrap;
}

/* --- Active Field Chip --- */
.active-field-banner {
  display: inline-flex;
  align-items: center;
  gap: 8px;
  padding: 4px 10px;
  background: var(--open-bg);
  border: 1px solid var(--open-border);
  color: var(--open-ink);
  border-radius: 999px;
  font-size: 12.5px;
  font-weight: 500;
}
.active-field-banner button {
  border: none;
  background: transparent;
  color: var(--open-ink);
  cursor: pointer;
  font-weight: 700;
  padding: 0 2px;
  line-height: 1;
}

/* --- Spotlight Strip --- */
.spotlight-strip {
  display: flex;
  flex-wrap: wrap;
  align-items: center;
  gap: 5px;
  margin-bottom: 14px;
}

.lens-btn {
  display: inline-flex;
  align-items: center;
  gap: 5px;
  padding: 6px 9px;
  background: var(--surface);
  border: 1px solid var(--border-strong);
  border-radius: 6px;
  font-size: 12px;
  font-weight: 500;
  color: var(--ink-secondary);
  cursor: pointer;
  white-space: nowrap;
  transition: background 0.12s ease, border-color 0.12s ease, color 0.12s ease;
}
.lens-btn:hover {
  border-color: var(--ink-secondary);
  color: var(--ink);
}
.lens-btn.is-active {
  background: var(--ink);
  border-color: var(--ink);
  color: #FAF8F3;
}
.lens-btn.is-active .lens-count {
  background: rgba(255, 255, 255, 0.18);
  color: #FAF8F3;
}
.lens-btn.is-ours-lens:not(.is-active) {
  border-color: var(--ours-border);
  background: var(--ours-bg);
  color: var(--ours-ink);
}
.lens-btn.is-catalog-lens {
  margin-left: auto;
}
.lens-count {
  font-family: var(--font-mono);
  font-size: 11px;
  font-variant-numeric: tabular-nums;
  padding: 1px 6px;
  border-radius: 999px;
  background: var(--surface-subtle);
  color: var(--ink-secondary);
}

/* --- Filter Toolbar --- */
.toolbar {
  position: sticky;
  top: 0;
  z-index: 20;
  background: rgba(250, 248, 243, 0.96);
  backdrop-filter: blur(6px);
  border-top: 1px solid var(--border);
  border-bottom: 1px solid var(--border-strong);
  padding: 11px 0;
  margin-bottom: 0;
  display: flex;
  flex-wrap: wrap;
  align-items: center;
  gap: 8px 10px;
}

.search-wrap {
  position: relative;
  flex: 1 1 250px;
  min-width: 210px;
}
.search-input {
  width: 100%;
  padding: 7px 30px 7px 11px;
  background: var(--surface);
  border: 1px solid var(--border-strong);
  border-radius: 5px;
  font-size: 13.5px;
  outline: none;
  transition: border-color 0.14s ease;
}
.search-input:focus { border-color: var(--ink); }
.search-clear {
  position: absolute;
  right: 7px;
  top: 50%;
  transform: translateY(-50%);
  border: none;
  background: transparent;
  color: var(--ink-muted);
  cursor: pointer;
  font-size: 15px;
  line-height: 1;
  padding: 2px 4px;
}
.search-clear:hover { color: var(--ink); }

.pill-group {
  display: inline-flex;
  border: 1px solid var(--border-strong);
  border-radius: 5px;
  overflow: hidden;
  background: var(--surface);
}
.pill-btn {
  border: none;
  border-right: 1px solid var(--border);
  background: transparent;
  padding: 6px 10px;
  font-size: 12.5px;
  color: var(--ink-secondary);
  cursor: pointer;
  white-space: nowrap;
}
.pill-btn:last-child { border-right: none; }
.pill-btn:hover { background: var(--surface-subtle); color: var(--ink); }
.pill-btn.is-active {
  background: var(--ink);
  color: #FAF8F3;
  font-weight: 500;
}

.filter-select {
  padding: 6px 10px;
  background: var(--surface);
  border: 1px solid var(--border-strong);
  border-radius: 5px;
  font-size: 12.5px;
  color: var(--ink-secondary);
  cursor: pointer;
}
.filter-select:focus { outline: 2px solid var(--open); outline-offset: 1px; }

.toolbar-right {
  margin-left: auto;
  display: flex;
  align-items: center;
  gap: 10px;
  font-size: 12.5px;
  color: var(--ink-muted);
  font-variant-numeric: tabular-nums;
}

.reset-btn {
  border: 1px solid var(--border-strong);
  background: var(--surface);
  color: var(--ink-secondary);
  padding: 4px 9px;
  border-radius: 4px;
  font-size: 12px;
  cursor: pointer;
}
.reset-btn:hover { border-color: var(--ink); color: var(--ink); }

/* --- Frontier Index Table --- */
.table-wrap {
  background: var(--surface);
  border: 1px solid var(--border);
  border-top: none;
  border-radius: 0 0 6px 6px;
  overflow: hidden;
}

.index-table {
  width: 100%;
  border-collapse: collapse;
  table-layout: fixed;
}

.index-table col.col-problem { width: 32%; }
.index-table col.col-state { width: 17%; }
.index-table col.col-boundary { width: 37%; }
.index-table col.col-activity { width: 14%; }

.index-table thead th {
  text-align: left;
  font-size: 11px;
  font-weight: 600;
  letter-spacing: 0.06em;
  text-transform: uppercase;
  color: var(--ink-muted);
  background: var(--surface-subtle);
  padding: 9px 14px;
  border-bottom: 1px solid var(--border-strong);
}
.index-table thead th.col-num { text-align: right; }

.problem-row {
  border-bottom: 1px solid var(--border);
  cursor: pointer;
  transition: background 0.1s ease;
}
.problem-row:hover { background: #FAF7F0; }
.problem-row.is-expanded { background: var(--surface-drawer); border-bottom-color: transparent; }

.problem-row td {
  padding: 12px 14px;
  vertical-align: top;
}

.row-title-line {
  display: flex;
  align-items: baseline;
  gap: 6px;
  margin-bottom: 5px;
}

.row-chevron {
  font-size: 10px;
  color: var(--ink-muted);
  flex-shrink: 0;
  transition: transform 0.15s ease;
  display: inline-block;
  width: 12px;
}
.problem-row.is-expanded .row-chevron {
  transform: rotate(90deg);
  color: var(--ink);
}

.row-title {
  font-weight: 600;
  font-size: 14px;
  color: var(--ink);
  line-height: 1.32;
  overflow-wrap: anywhere;
}

.ext-link-icon {
  color: var(--ink-muted);
  font-size: 12px;
  font-weight: 400;
  margin-left: 5px;
  display: inline;
  white-space: nowrap;
}
.ext-link-icon:hover { color: var(--open-ink); text-decoration: none; }

.row-meta {
  display: flex;
  flex-wrap: wrap;
  align-items: center;
  gap: 5px;
  padding-left: 18px;
}

.field-tag {
  font-family: var(--font-mono);
  font-size: 11px;
  color: var(--ink-secondary);
  background: var(--surface-subtle);
  border: 1px solid var(--border);
  border-radius: 3px;
  padding: 0 5px;
  line-height: 1.55;
}

/* Badges */
.badge {
  display: inline-flex;
  align-items: center;
  gap: 4px;
  font-size: 11px;
  font-weight: 600;
  line-height: 1.5;
  padding: 1px 7px;
  border-radius: 999px;
  border: 1px solid transparent;
  white-space: nowrap;
}

.badge-open { background: var(--open-bg); color: var(--open-ink); border-color: var(--open-border); }
.badge-bounded { background: var(--bounded-bg); color: var(--bounded-ink); border-color: var(--bounded-border); }
.badge-claimed { background: var(--claimed-bg); color: var(--claimed-ink); border-color: var(--claimed-border); }
.badge-settled { background: var(--settled-bg); color: var(--settled-ink); border-color: var(--settled-border); }

.badge-millennium {
  background: #1A1917;
  color: #FAF8F3;
  border-color: #1A1917;
  letter-spacing: 0.03em;
  font-size: 10.5px;
}
.badge-landmark {
  background: #F4EFE4;
  color: #5C4722;
  border-color: #DCD0B8;
  font-size: 10.5px;
}
.badge-watch {
  background: var(--surface-subtle);
  color: var(--ink-muted);
  border-color: var(--border);
  font-size: 10.5px;
  font-weight: 500;
}

.badge-ours {
  background: var(--ours-bg);
  color: var(--ours-ink);
  border-color: var(--ours-border);
  font-size: 10.5px;
}
.badge-crowded {
  background: #FAF2EE;
  color: #7C3D28;
  border-color: #E8CFC4;
  font-size: 10.5px;
  font-weight: 500;
}
.badge-dead {
  background: #F2F0EB;
  color: var(--ink-muted);
  border-color: var(--border-strong);
  font-size: 10.5px;
  font-weight: 500;
}

.state-stack {
  display: flex;
  flex-wrap: wrap;
  gap: 5px;
  align-items: center;
}

.verif-chip {
  display: inline-flex;
  align-items: center;
  font-size: 11px;
  font-weight: 500;
  line-height: 1.5;
  padding: 1px 7px;
  border-radius: 4px;
  border: 1px solid var(--border);
  background: var(--surface-subtle);
  color: var(--ink-secondary);
  white-space: nowrap;
}
.verif-lean { background: var(--lean-bg); color: var(--lean-ink); border-color: var(--lean-border); font-weight: 600; }
.verif-certificate { background: var(--cert-bg); color: var(--cert-ink); border-color: var(--cert-border); }
.verif-unverified { background: #FDF5F0; color: var(--claimed-ink); border-color: #F3D1BE; }

.boundary-text {
  font-size: 13.5px;
  color: var(--ink-secondary);
  line-height: 1.46;
  display: -webkit-box;
  -webkit-line-clamp: 3;
  -webkit-box-orient: vertical;
  overflow: hidden;
  overflow-wrap: anywhere;
}

.activity-cell {
  text-align: right;
  font-variant-numeric: tabular-nums;
}

.date-text {
  font-family: var(--font-mono);
  font-size: 12px;
  color: var(--ink-secondary);
  display: block;
}

.drift-tag {
  display: inline-flex;
  align-items: center;
  gap: 4px;
  margin-top: 5px;
  font-size: 11px;
  font-weight: 600;
  color: var(--claimed-ink);
  background: var(--claimed-bg);
  border: 1px solid var(--claimed-border);
  border-radius: 999px;
  padding: 0 7px;
  line-height: 1.55;
  white-space: nowrap;
}
.drift-current {
  display: inline-block;
  margin-top: 5px;
  font-size: 11px;
  color: var(--ink-muted);
}

/* Inline Detail Drawer */
.drawer-row td {
  padding: 0 14px 16px 32px;
  background: var(--surface-drawer);
  border-bottom: 1px solid var(--border-strong);
}

.drawer-card {
  border-left: 3px solid var(--border-strong);
  padding: 12px 18px 14px;
  background: var(--surface);
  border-top: 1px solid var(--border);
  border-right: 1px solid var(--border);
  border-bottom: 1px solid var(--border);
  border-radius: 0 6px 6px 0;
}
.drawer-card.accent-open { border-left-color: var(--open); }
.drawer-card.accent-bounded { border-left-color: var(--bounded); }
.drawer-card.accent-claimed { border-left-color: var(--claimed); }
.drawer-card.accent-settled { border-left-color: var(--settled); }

.drawer-grid {
  display: grid;
  grid-template-columns: 1.35fr 1fr;
  gap: 16px 24px;
}

.drawer-label {
  font-size: 10.5px;
  font-weight: 600;
  letter-spacing: 0.06em;
  text-transform: uppercase;
  color: var(--ink-muted);
  margin: 0 0 4px;
}

.drawer-prose {
  font-size: 13.5px;
  color: var(--ink);
  line-height: 1.55;
  margin: 0 0 12px;
  overflow-wrap: anywhere;
}
.drawer-prose:last-child { margin-bottom: 0; }

.drawer-meta-list {
  display: flex;
  flex-direction: column;
  gap: 10px;
}

.chip-row {
  display: flex;
  flex-wrap: wrap;
  gap: 5px;
}

.mono-chip {
  font-family: var(--font-mono);
  font-size: 11.5px;
  color: var(--ink-secondary);
  background: var(--surface-subtle);
  border: 1px solid var(--border);
  border-radius: 4px;
  padding: 1px 7px;
  overflow-wrap: anywhere;
}

.tm-path-chip {
  font-family: var(--font-mono);
  font-size: 12px;
  color: var(--ours-ink);
  background: var(--ours-bg);
  border: 1px solid var(--ours-border);
  border-radius: 4px;
  padding: 2px 8px;
  display: inline-block;
}

.drift-callout {
  margin-top: 10px;
  padding: 9px 12px;
  background: var(--claimed-bg);
  border: 1px solid var(--claimed-border);
  border-radius: 5px;
  font-size: 12.5px;
  color: var(--ink);
}
.drift-callout-head {
  font-weight: 600;
  color: var(--claimed-ink);
  margin-bottom: 3px;
}

/* Pagination */
.pager {
  display: flex;
  flex-wrap: wrap;
  justify-content: space-between;
  align-items: center;
  gap: 12px;
  padding: 11px 14px;
  background: var(--surface-subtle);
  border-top: 1px solid var(--border);
  font-size: 12.5px;
  color: var(--ink-secondary);
  font-variant-numeric: tabular-nums;
}

.pager-controls {
  display: flex;
  align-items: center;
  gap: 6px;
}

.pager-btn {
  padding: 4px 10px;
  background: var(--surface);
  border: 1px solid var(--border-strong);
  border-radius: 4px;
  font-size: 12.5px;
  cursor: pointer;
}
.pager-btn:disabled { opacity: 0.4; cursor: default; }
.pager-btn:not(:disabled):hover { border-color: var(--ink); color: var(--ink); }

.empty-state {
  padding: 44px 20px;
  text-align: center;
  color: var(--ink-muted);
  font-size: 14px;
}

/* --- Colophon --- */
.colophon {
  margin-top: 44px;
  padding-top: 22px;
  border-top: 2px double var(--border-strong);
}

.colophon-grid {
  display: grid;
  grid-template-columns: 1.75fr 1fr;
  gap: 28px;
  margin-top: 14px;
}

.collections-grid {
  display: grid;
  grid-template-columns: repeat(2, minmax(0, 1fr));
  gap: 6px 18px;
}

.collection-item {
  display: flex;
  justify-content: space-between;
  align-items: baseline;
  gap: 10px;
  padding: 5px 0;
  border-bottom: 1px dotted var(--border);
  font-size: 12.5px;
}
.collection-name {
  color: var(--ink);
  overflow: hidden;
  text-overflow: ellipsis;
  white-space: nowrap;
}
.collection-count {
  font-family: var(--font-mono);
  font-size: 11.5px;
  color: var(--ink-muted);
  font-variant-numeric: tabular-nums;
  flex-shrink: 0;
}

.venue-list {
  display: flex;
  flex-wrap: wrap;
  gap: 6px;
  margin: 8px 0 16px;
}

.venue-chip {
  display: inline-flex;
  align-items: center;
  gap: 6px;
  padding: 3px 9px;
  border-radius: 999px;
  background: var(--surface);
  border: 1px solid var(--border);
  font-size: 11.5px;
  color: var(--ink-secondary);
}

.cmd-box {
  font-family: var(--font-mono);
  font-size: 12px;
  background: var(--surface-subtle);
  border: 1px solid var(--border-strong);
  border-radius: 5px;
  padding: 8px 11px;
  color: var(--ink);
  overflow-x: auto;
  margin-top: 6px;
}

.colophon-note {
  margin-top: 12px;
  font-size: 12px;
  color: var(--ink-muted);
  line-height: 1.5;
}

/* --- Responsive --- */
@media (max-width: 1160px) {
  .region-pair { grid-template-columns: 1fr; }
  .field-grid-7 { grid-template-columns: repeat(4, minmax(0, 1fr)); }
  .field-grid-6 { grid-template-columns: repeat(4, minmax(0, 1fr)); }
  .field-grid-5 { grid-template-columns: repeat(3, minmax(0, 1fr)); }
  .colophon-grid { grid-template-columns: 1fr; }
  .lens-btn.is-catalog-lens { margin-left: 0; }
}

@media (max-width: 860px) {
  .page { padding: 18px 16px 48px; }
  .vitals { grid-template-columns: repeat(2, minmax(0, 1fr)); }
  .field-grid-4, .field-grid-7, .field-grid-6, .field-grid-5 {
    grid-template-columns: repeat(2, minmax(0, 1fr));
  }
  .drawer-grid { grid-template-columns: 1fr; }
  .collections-grid { grid-template-columns: 1fr; }
}

@media (max-width: 680px) {
  .vitals { grid-template-columns: 1fr; }
  .field-grid-2 { grid-template-columns: repeat(2, minmax(0, 1fr)); }
  .index-table thead { display: none; }
  .index-table, .index-table tbody, .index-table tr, .index-table td {
    display: block;
    width: 100%;
  }
  .problem-row { padding: 10px 12px; }
  .problem-row td { padding: 3px 0; }
  .activity-cell { text-align: left; }
  .drawer-row td { padding: 0 10px 14px; }
  .pill-group { flex-wrap: wrap; }
}
</style>
</head>
<body>
<div class="page">
  <header class="masthead">
    <div class="masthead-meta">
      <span class="masthead-kicker">Truth Mines &middot; Cartographic Index</span>
      <a href="#colophon" class="health-pill" id="health-pill"></a>
    </div>
    <h1 class="masthead-title">Atlas of the Mathematical Frontier</h1>
    <p class="masthead-subtitle">
      Open conjectures, certified quantitative bounds, formal proofs, and active mathematical territory across all thirty arXiv subjects.
    </p>

    <div class="ribbon-block">
      <div class="ribbon-header">
        <span class="ribbon-label">Curated Frontier Composition</span>
        <div class="ribbon-legend" id="ribbon-legend"></div>
      </div>
      <div class="ribbon-bar" id="ribbon-bar" role="group" aria-label="Curated problem status distribution"></div>
    </div>

    <div class="vitals" id="vitals-grid"></div>
  </header>

  <section class="section" aria-labelledby="fields-heading">
    <div class="section-head">
      <h2 class="section-title" id="fields-heading">The Thirty Fields of Mathematics</h2>
      <div class="section-note">
        <span>Click any field to filter the index</span>
        <span><strong style="color: var(--ours-ink);">&#9670;</strong> Truth Mines coverage</span>
        <span class="fog-key"><span class="fog-swatch"></span> Low resolution</span>
        <span id="active-field-slot"></span>
      </div>
    </div>
    <div class="regions-wrap" id="regions-wrap"></div>
  </section>

  <section class="section" id="frontier-index" aria-labelledby="index-heading">
    <div class="section-head">
      <div style="display: flex; flex-wrap: wrap; align-items: center; gap: 10px;">
        <h2 class="section-title" id="index-heading">Frontier Index</h2>
        <span id="index-field-slot"></span>
      </div>
      <div class="section-note" id="index-subtitle">Select any row to inspect full evidence, provenance, and drift notes.</div>
    </div>

    <div class="spotlight-strip" id="spotlight-strip" role="tablist" aria-label="Editorial lenses"></div>

    <div class="toolbar">
      <div class="search-wrap">
        <input type="search" id="search-input" class="search-input" placeholder="Search problems, bounds, fields…" aria-label="Search problems">
        <button type="button" id="search-clear" class="search-clear" hidden aria-label="Clear search">&times;</button>
      </div>

      <div class="pill-group" id="status-pills" role="group" aria-label="Filter by status"></div>

      <select id="verif-select" class="filter-select" aria-label="Filter by verification">
        <option value="">All verification</option>
        <option value="lean">Lean 4</option>
        <option value="certificate">Certificate</option>
        <option value="paper">Paper</option>
        <option value="unverified">Unverified</option>
        <option value="none">None</option>
      </select>

      <select id="attention-select" class="filter-select" aria-label="Filter by attention">
        <option value="">All attention</option>
        <option value="ours">&#9670; Truth Mines</option>
        <option value="active">Active</option>
        <option value="quiet">Quiet</option>
        <option value="crowded">Crowded</option>
        <option value="dead_end">Dead end</option>
      </select>

      <select id="sort-select" class="filter-select" aria-label="Sort problems">
        <option value="editorial">Sort: Editorial order</option>
        <option value="latest">Sort: Latest activity</option>
        <option value="field">Sort: Field</option>
        <option value="title">Sort: Title A–Z</option>
      </select>

      <div class="toolbar-right">
        <span id="match-count"></span>
        <button type="button" id="reset-btn" class="reset-btn" hidden>Reset</button>
      </div>
    </div>

    <div class="table-wrap">
      <table class="index-table">
        <colgroup>
          <col class="col-problem">
          <col class="col-state">
          <col class="col-boundary">
          <col class="col-activity">
        </colgroup>
        <thead>
          <tr>
            <th>Problem</th>
            <th>State</th>
            <th>Current Boundary</th>
            <th class="col-num">Activity</th>
          </tr>
        </thead>
        <tbody id="index-body"></tbody>
      </table>
      <div class="pager" id="pager" hidden>
        <span id="pager-info"></span>
        <div class="pager-controls">
          <label for="page-size" style="font-size: 12px; color: var(--ink-muted);">Per page</label>
          <select id="page-size" class="filter-select" style="padding: 3px 7px;">
            <option value="50">50</option>
            <option value="100">100</option>
          </select>
          <button type="button" class="pager-btn" id="prev-page">Previous</button>
          <span id="page-num" style="min-width: 72px; text-align: center;"></span>
          <button type="button" class="pager-btn" id="next-page">Next</button>
        </div>
      </div>
    </div>
  </section>

  <footer class="colophon" id="colophon">
    <div class="section-head" style="margin-bottom: 10px;">
      <h2 class="section-title" style="font-size: 19px;">Colophon &amp; Indexed Registries</h2>
      <div class="section-note" id="colophon-meta"></div>
    </div>
    <div class="colophon-grid">
      <div>
        <div class="drawer-label">Indexed Problem Collections</div>
        <div class="collections-grid" id="collections-grid"></div>
      </div>
      <div>
        <div class="drawer-label">Live Venue Health</div>
        <div class="venue-list" id="venue-list"></div>
        <div class="drawer-label">Recall Benchmark</div>
        <div id="recall-summary" style="font-size: 13px; color: var(--ink-secondary); margin-bottom: 14px;"></div>
        <div class="drawer-label">Reproduce Locally</div>
        <div class="cmd-box">python3 frontier-map/refresh.py --mode ours-only</div>
        <p class="colophon-note">
          The map records known boundaries and public signals from queried registries. Always verify prior art before starting or announcing a proof.
        </p>
      </div>
    </div>
  </footer>
</div>

<script id="atlas-data" type="application/json">__ATLAS_DATA__</script>
<script>
(function () {
  "use strict";

  const DATA = JSON.parse(document.getElementById("atlas-data").textContent);

  const STATUS_LABELS = { open: "Open", bounded: "Bounded", claimed: "Claimed", settled: "Settled" };
  const VERIF_LABELS = { lean: "Lean 4", certificate: "Certificate", paper: "Paper", unverified: "Unverified", none: "None" };
  const ATTN_LABELS = { ours: "Truth Mines", active: "Active", quiet: "Quiet", crowded: "Crowded", dead_end: "Dead end" };
  const TIER_LABELS = { millennium: "Millennium", landmark: "Landmark", frontier: "Frontier", watch: "Watch", catalog: "Catalog" };
  const STATUS_ORDER = ["open", "bounded", "claimed", "settled"];
  const REPO_BLOB_BASE = "https://github.com/tomato414941/truth-mines/tree/main/";

  const curatedRecords = DATA.curated.map((item, idx) => ({
    ...item,
    _idx: idx,
    _isCurated: true,
    _search: [
      item.id,
      item.title,
      item.field,
      (DATA.fields[item.field] && DATA.fields[item.field].name) || "",
      item.boundary,
      item.evidence,
      item.origin.join(" "),
      item.aliases.join(" "),
      item.truth_mines_path,
    ].join(" ").toLowerCase(),
  }));

  let catalogCache = null;
  function getCatalogRecords() {
    if (catalogCache !== null) return catalogCache;
    catalogCache = DATA.catalog.map((row, idx) => {
      const origins = row[6] ? row[6].split(";").map((s) => s.trim()).filter(Boolean) : [];
      const fieldCode = row[2];
      const fieldName = (DATA.fields[fieldCode] && DATA.fields[fieldCode].name) || "";
      return {
        id: row[0],
        title: row[1],
        field: fieldCode,
        tier: "catalog",
        status: row[3],
        verification: row[4],
        attention: row[5],
        origin: origins,
        boundary: row[7],
        evidence: row[8],
        evidence_date: "",
        verified_at: "",
        source_url: row[9],
        drift: "unchecked",
        drift_hits: 0,
        drift_date: "",
        drift_title: "",
        drift_url: "",
        drift_checked_at: "",
        aliases: [],
        truth_mines_path: row[10],
        _idx: curatedRecords.length + idx,
        _isCurated: false,
        _search: [row[0], row[1], fieldCode, fieldName, row[6], row[7], row[8], row[10]].join(" ").toLowerCase(),
      };
    });
    return catalogCache;
  }

  const state = {
    lens: "curated",
    field: "",
    status: "",
    verification: "",
    attention: "",
    query: "",
    sort: "editorial",
    page: 1,
    pageSize: 50,
    expandedId: null,
  };

  function el(tag, attrs, ...children) {
    const node = document.createElement(tag);
    if (attrs) {
      for (const [k, v] of Object.entries(attrs)) {
        if (v === null || v === undefined || v === false) continue;
        if (k === "class") node.className = v;
        else if (k === "text") node.textContent = String(v);
        else if (k.startsWith("on") && typeof v === "function") node.addEventListener(k.slice(2), v);
        else if (v === true) node.setAttribute(k, "");
        else node.setAttribute(k, String(v));
      }
    }
    for (const child of children) {
      if (child === null || child === undefined || child === false) continue;
      if (typeof child === "string" || typeof child === "number") {
        node.appendChild(document.createTextNode(String(child)));
      } else {
        node.appendChild(child);
      }
    }
    return node;
  }

  function fmtInt(n) {
    return Number(n || 0).toLocaleString("en-US");
  }

  function shortHost(url) {
    try {
      const u = new URL(url);
      const path = u.pathname.length > 42 ? u.pathname.slice(0, 40) + "…" : u.pathname;
      return u.hostname.replace(/^www\./, "") + (path === "/" ? "" : path);
    } catch {
      return url;
    }
  }

  function renderMasthead() {
    const s = DATA.summary;
    const vh = DATA.venue_health_summary || { ok: 0, fallback: 0, degraded: 0 };
    const snapDate = DATA.generated_at ? DATA.generated_at.slice(0, 10) : "Current snapshot";

    const pill = document.getElementById("health-pill");
    const dotCls = vh.degraded > 0 ? "dot-degraded" : (vh.fallback > 0 ? "dot-fallback" : "dot-ok");
    let healthText = `${s.fields_covered}/${s.fields_total} fields · `;
    if (vh.degraded > 0) healthText += `${vh.degraded} degraded`;
    else if (vh.fallback > 0) healthText += `${vh.ok} ok · ${vh.fallback} fallback`;
    else healthText += "all venues healthy";
    pill.replaceChildren(
      el("span", { class: `dot ${dotCls}` }),
      el("span", { text: `${snapDate} · ${healthText}` })
    );

    // Proportion Ribbon
    const cs = s.curated_status || {};
    const totalCurated = Math.max(1, s.curated_count);
    const bar = document.getElementById("ribbon-bar");
    const legend = document.getElementById("ribbon-legend");
    bar.replaceChildren();
    legend.replaceChildren();

    for (const st of STATUS_ORDER) {
      const count = cs[st] || 0;
      const pct = ((count / totalCurated) * 100).toFixed(2);
      if (count > 0) {
        bar.appendChild(
          el("button", {
            type: "button",
            class: `ribbon-seg ribbon-seg-${st}`,
            style: `width:${pct}%`,
            title: `${STATUS_LABELS[st]}: ${count} (${Math.round((count / totalCurated) * 100)}%) — click to filter`,
            onclick: () => applyStatusShortcut(st),
          })
        );
      }
      legend.appendChild(
        el(
          "button",
          {
            type: "button",
            class: "legend-btn",
            onclick: () => applyStatusShortcut(st),
          },
          el("span", { class: `swatch swatch-${st}` }),
          el("strong", { text: fmtInt(count) }),
          el("span", { text: STATUS_LABELS[st] })
        )
      );
    }

    // Vital Signs
    const tiers = s.tier || {};
    const vitals = document.getElementById("vitals-grid");
    vitals.replaceChildren(
      el(
        "div",
        { class: "vital-card" },
        el("div", { class: "vital-label", text: "Total Indexed" }),
        el("div", { class: "vital-num", text: fmtInt(s.total_problems) }),
        el("div", { class: "vital-sub", text: `${DATA.collections.length} registries · ${s.fields_covered}/${s.fields_total} fields` })
      ),
      el(
        "div",
        { class: "vital-card" },
        el("div", { class: "vital-label", text: "Curated Frontiers" }),
        el("div", { class: "vital-num", text: fmtInt(s.curated_count) }),
        el("div", {
          class: "vital-sub",
          text: `${tiers.millennium || 0} Millennium · ${tiers.landmark || 0} Landmarks · ${tiers.frontier || 0} Frontiers · ${tiers.watch || 0} Watch`,
        })
      ),
      el(
        "div",
        { class: "vital-card vital-card-ours" },
        el("div", { class: "vital-label", text: "◆ Truth Mines Results" }),
        el("div", { class: "vital-num", text: fmtInt(s.curated_ours) }),
        el("div", {
          class: "vital-sub",
          text: `${fmtInt(s.truth_mines_settled)} Lean theorems settled · ${fmtInt(s.truth_mines_open)} open`,
        })
      ),
      el(
        "div",
        { class: "vital-card" },
        el("div", { class: "vital-label", text: "Recently Moved" }),
        el("div", { class: "vital-num", text: fmtInt(s.curated_moved) }),
        el("div", { class: "vital-sub", text: "Curated frontiers with newer external hits" })
      )
    );
  }

  function applyStatusShortcut(st) {
    state.lens = "curated";
    state.status = state.status === st ? "" : st;
    state.verification = "";
    state.attention = "";
    state.page = 1;
    renderAllInteractive();
    document.getElementById("frontier-index").scrollIntoView({ behavior: "smooth", block: "start" });
  }

  function makeFieldTile(code) {
    const f = DATA.fields[code];
    const isSelected = state.field === code;
    const isFog = f.coverage_tier === "low" || f.coverage_tier === "blind_spot";
    const curTotal = f.curated_count;

    const topRight =
      f.truth_mines_count > 0
        ? el("span", {
            class: "tile-ours",
            title: `${f.truth_mines_count} Truth Mines records (${f.curated_ours} curated frontiers · ${f.truth_mines_settled} settled)`,
            text: `◆ ${f.truth_mines_count}`,
          })
        : isFog
          ? el("span", { class: "tile-fog-tag", text: "Low resolution" })
          : null;

    const bar = el("div", { class: "tile-bar" });
    if (curTotal > 0) {
      for (const st of STATUS_ORDER) {
        const val = f[`curated_${st}`] || 0;
        if (val > 0) {
          bar.appendChild(
            el("span", {
              class: `tile-bar-seg ribbon-seg-${st}`,
              style: `width:${(val / curTotal) * 100}%`,
            })
          );
        }
      }
    }

    const leftFoot = el("span", null, el("strong", { text: fmtInt(curTotal) }), ` curated · ${fmtInt(f.total_problems)}`);
    const rightFoot = f.drift_moved > 0 ? el("span", { class: "tile-moved", text: `${f.drift_moved} moved` }) : null;

    return el(
      "button",
      {
        type: "button",
        class: `field-tile${isSelected ? " is-selected" : ""}${isFog ? " is-fog" : ""}`,
        "aria-pressed": isSelected ? "true" : "false",
        "data-field": code,
        onclick: () => {
          state.field = state.field === code ? "" : code;
          state.page = 1;
          state.expandedId = null;
          renderAllInteractive();
          if (state.field) {
            document.getElementById("frontier-index").scrollIntoView({ behavior: "smooth", block: "start" });
          }
        },
      },
      el("div", { class: "tile-top" }, el("span", { class: "tile-code", text: code }), topRight),
      el("div", { class: "tile-name", text: f.name }),
      bar,
      el("div", { class: "tile-foot" }, leftFoot, rightFoot)
    );
  }

  function renderRegions() {
    const wrap = document.getElementById("regions-wrap");
    wrap.replaceChildren();

    // Pair the first two regions (4 + 2 = 6 tiles across on desktop) cleanly
    const r0 = DATA.regions[0];
    const r1 = DATA.regions[1];
    const pair = el(
      "div",
      { class: "region-pair" },
      el(
        "div",
        { class: "region-block" },
        el("h3", { class: "region-title", text: r0.name }),
        el("div", { class: "field-grid field-grid-4" }, ...r0.codes.map(makeFieldTile))
      ),
      el(
        "div",
        { class: "region-block" },
        el("h3", { class: "region-title", text: r1.name }),
        el("div", { class: "field-grid field-grid-2" }, ...r1.codes.map(makeFieldTile))
      )
    );
    wrap.appendChild(pair);

    const gridClassByCount = { 7: "field-grid-7", 5: "field-grid-5", 12: "field-grid-6" };
    for (let i = 2; i < DATA.regions.length; i++) {
      const region = DATA.regions[i];
      const gridCls = gridClassByCount[region.codes.length] || "field-grid-6";
      wrap.appendChild(
        el(
          "div",
          { class: "region-block" },
          el("h3", { class: "region-title", text: region.name }),
          el("div", { class: `field-grid ${gridCls}` }, ...region.codes.map(makeFieldTile))
        )
      );
    }

    const makeActiveFieldChip = () => {
      const f = DATA.fields[state.field];
      return el(
        "span",
        { class: "active-field-banner" },
        el("span", { text: `${f.code} · ${f.name}` }),
        el("button", {
          type: "button",
          "aria-label": "Clear field filter",
          text: "×",
          onclick: () => {
            state.field = "";
            state.page = 1;
            renderAllInteractive();
          },
        })
      );
    };

    const slot = document.getElementById("active-field-slot");
    const indexSlot = document.getElementById("index-field-slot");
    if (state.field && DATA.fields[state.field]) {
      slot.replaceChildren(makeActiveFieldChip());
      indexSlot.replaceChildren(makeActiveFieldChip());
    } else {
      slot.replaceChildren();
      indexSlot.replaceChildren();
    }
  }

  function lensMatches(item, lensId) {
    if (lensId === "curated") return item._isCurated;
    if (lensId === "landmarks") return item._isCurated && (item.tier === "millennium" || item.tier === "landmark");
    if (lensId === "ours") return item._isCurated && item.attention === "ours";
    if (lensId === "lean") return item._isCurated && item.verification === "lean";
    if (lensId === "recent_resolved") {
      return (
        item._isCurated &&
        (item.status === "settled" || item.status === "claimed") &&
        item.evidence_date >= "2025-01-01"
      );
    }
    if (lensId === "quiet_open") {
      return item._isCurated && (item.status === "open" || item.status === "bounded") && item.attention === "quiet";
    }
    if (lensId === "catalog") return true;
    return true;
  }

  const LENSES = [
    { id: "curated", label: "All Curated" },
    { id: "landmarks", label: "Millennium & Landmarks" },
    { id: "ours", label: "◆ Truth Mines Results", ours: true },
    { id: "lean", label: "Lean 4 Verified" },
    { id: "recent_resolved", label: "2025–26 Settled & Claimed" },
    { id: "quiet_open", label: "Quiet Open Territory" },
    { id: "catalog", label: "Full Catalog", catalog: true },
  ];

  function renderSpotlights() {
    const strip = document.getElementById("spotlight-strip");
    strip.replaceChildren();
    const counts = {
      curated: curatedRecords.length,
      landmarks: curatedRecords.filter((r) => lensMatches(r, "landmarks")).length,
      ours: curatedRecords.filter((r) => lensMatches(r, "ours")).length,
      lean: curatedRecords.filter((r) => lensMatches(r, "lean")).length,
      recent_resolved: curatedRecords.filter((r) => lensMatches(r, "recent_resolved")).length,
      quiet_open: curatedRecords.filter((r) => lensMatches(r, "quiet_open")).length,
      catalog: DATA.summary.total_problems,
    };

    for (const lens of LENSES) {
      const active = state.lens === lens.id;
      strip.appendChild(
        el(
          "button",
          {
            type: "button",
            role: "tab",
            "aria-selected": active ? "true" : "false",
            "data-lens": lens.id,
            class: `lens-btn${active ? " is-active" : ""}${lens.ours ? " is-ours-lens" : ""}${lens.catalog ? " is-catalog-lens" : ""}`,
            onclick: () => {
              state.lens = lens.id;
              state.status = "";
              state.verification = "";
              state.attention = "";
              state.page = 1;
              state.expandedId = null;
              renderAllInteractive();
            },
          },
          el("span", { text: lens.label }),
          el("span", { class: "lens-count", text: fmtInt(counts[lens.id]) })
        )
      );
    }
  }

  function renderStatusPills() {
    const group = document.getElementById("status-pills");
    group.replaceChildren();
    const opts = [["", "All"], ...STATUS_ORDER.map((st) => [st, STATUS_LABELS[st]])];
    for (const [val, label] of opts) {
      const active = state.status === val;
      group.appendChild(
        el("button", {
          type: "button",
          class: `pill-btn${active ? " is-active" : ""}`,
          "aria-pressed": active ? "true" : "false",
          text: label,
          onclick: () => {
            state.status = val;
            state.page = 1;
            renderAllInteractive();
          },
        })
      );
    }
  }

  function getFilteredRecords() {
    const pool = state.lens === "catalog" ? curatedRecords.concat(getCatalogRecords()) : curatedRecords;
    const q = state.query.trim().toLowerCase();
    const terms = q ? q.split(/\s+/).filter(Boolean) : [];

    const filtered = pool.filter((item) => {
      if (!lensMatches(item, state.lens)) return false;
      if (state.field && item.field !== state.field) return false;
      if (state.status && item.status !== state.status) return false;
      if (state.verification && item.verification !== state.verification) return false;
      if (state.attention && item.attention !== state.attention) return false;
      if (terms.length) {
        for (const t of terms) {
          if (!item._search.includes(t)) return false;
        }
      }
      return true;
    });

    if (state.sort === "latest") {
      filtered.sort((a, b) => {
        const da = a.drift_date || a.evidence_date || "";
        const db = b.drift_date || b.evidence_date || "";
        if (db !== da) return db.localeCompare(da);
        return a._idx - b._idx;
      });
    } else if (state.sort === "field") {
      filtered.sort((a, b) => {
        const fa = a.field || "zzz";
        const fb = b.field || "zzz";
        if (fa !== fb) return fa.localeCompare(fb);
        return a._idx - b._idx;
      });
    } else if (state.sort === "title") {
      filtered.sort((a, b) => a.title.localeCompare(b.title));
    } else {
      filtered.sort((a, b) => a._idx - b._idx);
    }

    return filtered;
  }

  function makeDrawerRow(item) {
    const evidence = DATA.evidence || {};
    const underProblem = (caseId) => caseId === item.id || caseId.startsWith(`${item.id}:`);
    const evidenceCases = Object.entries(evidence.cases || {}).filter(([caseId]) => underProblem(caseId));
    const caseLabel = (caseId) => caseId.split(":").at(-1).replaceAll("-", " ").replaceAll("=", " ");
    const describeCase = (caseId) => {
      const [problemId, ...scope] = caseId.split(":");
      const title = curatedRecords.find((row) => row.id === problemId)?.title || caseLabel(problemId);
      return scope.length ? `${title} (${caseLabel(caseId)})` : title;
    };
    const evidenceParts = [];
    const implicationIds = new Set();
    for (const [caseId, evidenceCase] of evidenceCases) {
      for (const result of (evidenceCase.checked_results || [])) {
        if (!result.checked) continue;
        const comparison = { "<=": "≤", ">=": "≥", "=": "=" }[result.direction] || "";
        const subcase = caseId.slice(item.id.length + 1);
        const scope = subcase && !/^dimensions=[^:]+$/.test(subcase) ? `${caseLabel(caseId)} · ` : "";
        const statement = result.value === undefined
          ? result.claim
          : `${result.quantity} ${comparison} ${result.value}`;
        const source = result.source.startsWith("10.")
          ? `https://doi.org/${result.source}`
          : result.source.startsWith("arXiv:")
            ? `https://arxiv.org/abs/${result.source.slice(6)}`
            : result.source;
        evidenceParts.push(el("p", { class: "drawer-prose" },
          el("span", { text: `${scope}${statement}` }),
          source.startsWith("https://")
            ? el("a", {
                href: source, target: "_blank", rel: "noopener noreferrer",
                "aria-label": `Source for ${scope}${statement}`, text: " · Source ↗"
              })
            : null
        ));
      }
      for (const id of [...(evidenceCase.incoming_implications || []), ...(evidenceCase.outgoing_implications || [])]) {
        implicationIds.add(id);
      }
    }
    const implications = (evidence.implications || []).filter((edge) => implicationIds.has(edge.id));
    if (implications.length) {
      evidenceParts.push(el("ul", { class: "drawer-prose" }, ...implications.map((edge) =>
        el("li", { text: `${edge.premises.map(describeCase).join(" and ")} → ${describeCase(edge.conclusion)}` })
      )));
    }
    if ((evidence.contradictions || []).some((row) => underProblem(row.case))) {
      evidenceParts.push(el("p", { class: "drawer-prose", text: "Recorded results disagree for this case." }));
    }
    if ((evidence.boundary_mismatches || []).some((row) => underProblem(row.case))) {
      evidenceParts.push(el("p", { class: "drawer-prose", text: "The checked evidence and the listed boundary differ." }));
    }
    const leftCol = el(
      "div",
      null,
      el("div", { class: "drawer-label", text: "Current Boundary" }),
      el("p", { class: "drawer-prose", text: item.boundary || "No boundary note recorded." }),
      item.evidence
        ? el("div", null, el("div", { class: "drawer-label", text: "Evidence & Status Notes" }), el("p", { class: "drawer-prose", text: item.evidence }))
        : null,
      evidenceParts.length
        ? el("div", null, el("div", { class: "drawer-label", text: "Checked Evidence & Implications" }), ...evidenceParts)
        : null,
      item.drift === "moved" && item.drift_title
        ? el(
            "div",
            { class: "drift-callout" },
            el("div", {
              class: "drift-callout-head",
              text: `Drift Watch: ${item.drift_hits} newer hit${item.drift_hits === 1 ? "" : "s"} (latest ${item.drift_date || "recent"})`,
            }),
            item.drift_url
              ? el("a", { href: item.drift_url, target: "_blank", rel: "noopener noreferrer", text: item.drift_title })
              : el("span", { text: item.drift_title }),
            item.drift_checked_at
              ? el("div", {
                  style: "font-size: 11px; color: var(--ink-muted); margin-top: 3px;",
                  text: `Checked ${item.drift_checked_at.slice(0, 10)}`,
                })
              : null
          )
        : null
    );

    const metaList = el("div", { class: "drawer-meta-list" });
    if (item.source_url) {
      metaList.appendChild(
        el(
          "div",
          null,
          el("div", { class: "drawer-label", text: "Primary Source" }),
          el("a", {
            href: item.source_url,
            target: "_blank",
            rel: "noopener noreferrer",
            style: "font-size: 13px; overflow-wrap: anywhere;",
            text: shortHost(item.source_url) + " ↗",
          })
        )
      );
    }

    if (item.truth_mines_path) {
      metaList.appendChild(
        el(
          "div",
          null,
          el("div", { class: "drawer-label", text: "Truth Mines Repository Path" }),
          el("a", {
            href: REPO_BLOB_BASE + item.truth_mines_path,
            target: "_blank",
            rel: "noopener noreferrer",
            class: "tm-path-chip",
            text: `◆ ${item.truth_mines_path} ↗`,
          })
        )
      );
    }

    metaList.appendChild(
      el(
        "div",
        null,
        el("div", { class: "drawer-label", text: "Provenance & Classification" }),
        el(
          "div",
          { class: "chip-row" },
          el("span", { class: "mono-chip", text: `tier: ${TIER_LABELS[item.tier] || item.tier}` }),
          el("span", { class: "mono-chip", text: `attention: ${ATTN_LABELS[item.attention] || item.attention}` }),
          ...(item.verified_at ? [el("span", { class: "mono-chip", text: `verified: ${item.verified_at}` })] : []),
          ...item.origin.map((o) => el("span", { class: "mono-chip", text: o }))
        )
      )
    );

    if (item.aliases && item.aliases.length) {
      metaList.appendChild(
        el(
          "div",
          null,
          el("div", { class: "drawer-label", text: "Cross-Registry Aliases" }),
          el("div", { class: "chip-row" }, ...item.aliases.map((a) => el("span", { class: "mono-chip", text: a })))
        )
      );
    }

    return el(
      "tr",
      { class: "drawer-row" },
      el(
        "td",
        { colspan: "4" },
        el("div", { class: `drawer-card accent-${item.status}` }, el("div", { class: "drawer-grid" }, leftCol, metaList))
      )
    );
  }

  function renderTable() {
    const filtered = getFilteredRecords();
    const total = filtered.length;
    const totalPages = Math.max(1, Math.ceil(total / state.pageSize));
    if (state.page > totalPages) state.page = totalPages;

    const start = (state.page - 1) * state.pageSize;
    const pageItems = filtered.slice(start, start + state.pageSize);

    const tbody = document.getElementById("index-body");
    tbody.replaceChildren();

    if (pageItems.length === 0) {
      tbody.appendChild(
        el(
          "tr",
          null,
          el(
            "td",
            { colspan: "4", class: "empty-state" },
            "No problems match the current filter combination. ",
            el("button", {
              type: "button",
              class: "reset-btn",
              style: "margin-left: 6px;",
              text: "Reset filters",
              onclick: resetFilters,
            })
          )
        )
      );
    } else {
      for (const item of pageItems) {
        const expanded = state.expandedId === item.id;
        const metaChips = [];
        if (item.field) {
          const fname = (DATA.fields[item.field] && DATA.fields[item.field].name) || "";
          metaChips.push(el("span", { class: "field-tag", title: fname, text: item.field }));
        }
        if (item.tier === "millennium") metaChips.push(el("span", { class: "badge badge-millennium", text: "Millennium" }));
        else if (item.tier === "landmark") metaChips.push(el("span", { class: "badge badge-landmark", text: "Landmark" }));
        else if (item.tier === "watch") metaChips.push(el("span", { class: "badge badge-watch", text: "Watch" }));

        if (item.attention === "ours") {
          metaChips.push(el("span", { class: "badge badge-ours", text: "◆ Truth Mines" }));
        } else if (item.attention === "crowded") {
          metaChips.push(el("span", { class: "badge badge-crowded", text: "Crowded" }));
        } else if (item.attention === "dead_end") {
          metaChips.push(el("span", { class: "badge badge-dead", text: "Dead end" }));
        }

        const extLink = item.source_url
          ? el("a", {
              href: item.source_url,
              target: "_blank",
              rel: "noopener noreferrer",
              class: "ext-link-icon",
              title: `Open primary source (${shortHost(item.source_url)})`,
              text: "↗",
              onclick: (ev) => ev.stopPropagation(),
            })
          : null;

        const verifCls =
          item.verification === "lean"
            ? "verif-chip verif-lean"
            : item.verification === "certificate"
              ? "verif-chip verif-certificate"
              : item.verification === "unverified"
                ? "verif-chip verif-unverified"
                : "verif-chip";

        const stateNodes = [el("span", { class: `badge badge-${item.status}`, text: STATUS_LABELS[item.status] || item.status })];
        if (item.verification && item.verification !== "none") {
          stateNodes.push(el("span", { class: verifCls, text: VERIF_LABELS[item.verification] || item.verification }));
        }

        const activityNodes = [el("span", { class: "date-text", text: item.evidence_date || "—" })];
        if (item.drift === "moved") {
          activityNodes.push(el("span", { class: "drift-tag", text: `● Moved (${item.drift_hits})` }));
        } else if (item._isCurated && item.drift === "current") {
          activityNodes.push(el("span", { class: "drift-current", text: "Current" }));
        }

        const rowEl = el(
          "tr",
          {
            class: `problem-row${expanded ? " is-expanded" : ""}`,
            "data-id": item.id,
            tabindex: "0",
            "aria-expanded": expanded ? "true" : "false",
            onclick: () => toggleExpand(item.id),
            onkeydown: (ev) => {
              if (ev.key === "Enter" || ev.key === " ") {
                ev.preventDefault();
                toggleExpand(item.id);
              }
            },
          },
          el(
            "td",
            null,
            el(
              "div",
              { class: "row-title-line" },
              el("span", { class: "row-chevron", "aria-hidden": "true", text: "▸" }),
              el("span", { class: "row-title" }, item.title, extLink)
            ),
            el("div", { class: "row-meta" }, ...metaChips)
          ),
          el("td", null, el("div", { class: "state-stack" }, ...stateNodes)),
          el("td", null, el("div", { class: "boundary-text", text: item.boundary || item.evidence || "—" })),
          el("td", { class: "activity-cell" }, ...activityNodes)
        );
        tbody.appendChild(rowEl);
        if (expanded) {
          tbody.appendChild(makeDrawerRow(item));
        }
      }
    }

    // Match count & reset button
    const poolTotal = state.lens === "catalog" ? DATA.summary.total_problems : curatedRecords.length;
    const matchText =
      total > state.pageSize
        ? `Showing ${fmtInt(start + 1)}–${fmtInt(Math.min(start + state.pageSize, total))} of ${fmtInt(total)}`
        : `${fmtInt(total)} of ${fmtInt(poolTotal)} ${state.lens === "catalog" ? "problems" : "curated"}`;
    document.getElementById("match-count").textContent = matchText;

    const hasFilters = Boolean(
      state.field || state.status || state.verification || state.attention || state.query.trim() || state.lens !== "curated"
    );
    document.getElementById("reset-btn").hidden = !hasFilters;
    document.getElementById("search-clear").hidden = !state.query;

    // Pager
    const pager = document.getElementById("pager");
    if (total > state.pageSize) {
      pager.hidden = false;
      document.getElementById("pager-info").textContent = `Showing ${fmtInt(start + 1)}–${fmtInt(Math.min(start + state.pageSize, total))} of ${fmtInt(total)} matching problems`;
      document.getElementById("page-num").textContent = `Page ${state.page} / ${totalPages}`;
      document.getElementById("prev-page").disabled = state.page <= 1;
      document.getElementById("next-page").disabled = state.page >= totalPages;
    } else {
      pager.hidden = true;
    }
  }

  function toggleExpand(id) {
    state.expandedId = state.expandedId === id ? null : id;
    renderTable();
  }

  function resetFilters() {
    state.lens = "curated";
    state.field = "";
    state.status = "";
    state.verification = "";
    state.attention = "";
    state.query = "";
    state.sort = "editorial";
    state.page = 1;
    state.expandedId = null;
    document.getElementById("search-input").value = "";
    document.getElementById("verif-select").value = "";
    document.getElementById("attention-select").value = "";
    document.getElementById("sort-select").value = "editorial";
    renderAllInteractive();
  }

  function renderColophon() {
    const metaNote = document.getElementById("colophon-meta");
    metaNote.textContent = `Snapshot ${DATA.generated_at || "current"} · ${DATA.collections.length} collections · ${fmtInt(DATA.summary.total_problems)} deduplicated problems`;

    const cGrid = document.getElementById("collections-grid");
    cGrid.replaceChildren();
    for (const col of DATA.collections) {
      cGrid.appendChild(
        el(
          "div",
          { class: "collection-item", title: col.description || col.name },
          col.url
            ? el("a", {
                href: col.url,
                target: "_blank",
                rel: "noopener noreferrer",
                class: "collection-name",
                text: col.name,
              })
            : el("span", { class: "collection-name", text: col.name }),
          el("span", { class: "collection-count", text: fmtInt(col.open_count) })
        )
      );
    }

    const vList = document.getElementById("venue-list");
    vList.replaceChildren();
    const vEntries = Object.entries(DATA.venue_health || {}).sort((a, b) => a[0].localeCompare(b[0]));
    for (const [name, info] of vEntries) {
      const st = info.status || "degraded";
      const dotCls = st === "ok" ? "dot-ok" : (st === "fallback" ? "dot-fallback" : "dot-degraded");
      const label = name.replace(/_/g, " ");
      vList.appendChild(
        el(
          "span",
          { class: "venue-chip", title: `${name}: ${st} (${info.backend || "n/a"})${info.detail ? " — " + info.detail : ""}` },
          el("span", { class: `dot ${dotCls}` }),
          el("span", { text: label })
        )
      );
    }

    const r = DATA.recall || { caught: 0, total: 0 };
    document.getElementById("recall-summary").textContent =
      `${r.caught} / ${r.total} historical benchmark events caught across flips, new repositories, and mentions.`;
  }

  function renderAllInteractive() {
    document.getElementById("verif-select").value = state.verification;
    document.getElementById("attention-select").value = state.attention;
    document.getElementById("sort-select").value = state.sort;
    renderRegions();
    renderSpotlights();
    renderStatusPills();
    renderTable();
  }

  // Wire controls
  document.getElementById("search-input").addEventListener("input", (ev) => {
    state.query = ev.target.value;
    state.page = 1;
    renderTable();
  });
  document.getElementById("search-clear").addEventListener("click", () => {
    state.query = "";
    document.getElementById("search-input").value = "";
    state.page = 1;
    renderTable();
    document.getElementById("search-input").focus();
  });
  document.getElementById("verif-select").addEventListener("change", (ev) => {
    state.verification = ev.target.value;
    state.page = 1;
    renderTable();
  });
  document.getElementById("attention-select").addEventListener("change", (ev) => {
    state.attention = ev.target.value;
    state.page = 1;
    renderTable();
  });
  document.getElementById("sort-select").addEventListener("change", (ev) => {
    state.sort = ev.target.value;
    state.page = 1;
    renderTable();
  });
  document.getElementById("reset-btn").addEventListener("click", resetFilters);
  document.getElementById("page-size").addEventListener("change", (ev) => {
    state.pageSize = Number(ev.target.value) || 50;
    state.page = 1;
    renderTable();
  });
  document.getElementById("prev-page").addEventListener("click", () => {
    if (state.page > 1) {
      state.page -= 1;
      renderTable();
    }
  });
  document.getElementById("next-page").addEventListener("click", () => {
    state.page += 1;
    renderTable();
  });

  // Keyboard shortcut: "/" focuses search
  document.addEventListener("keydown", (ev) => {
    if (ev.key === "/" && document.activeElement.tagName !== "INPUT" && document.activeElement.tagName !== "TEXTAREA") {
      ev.preventDefault();
      document.getElementById("search-input").focus();
    }
  });

  renderMasthead();
  renderAllInteractive();
  renderColophon();
})();
</script>
</body>
</html>
"""


def render_atlas_html(payload: dict[str, Any]) -> str:
    """Render the complete self-contained HTML string deterministically from payload."""
    return _HTML_TEMPLATE.replace("__ATLAS_DATA__", _safe_json_for_script(payload))


def build_atlas(
    *,
    curated_path: Path = DEFAULT_CURATED,
    data_dir: Path = DEFAULT_DATA_DIR,
    out_path: Path = DEFAULT_ATLAS_OUT,
) -> Path:
    """Atomically build frontier-map/atlas.html from curated.csv and data/."""
    payload = build_atlas_payload(curated_path=curated_path, data_dir=data_dir)
    html_text = render_atlas_html(payload)
    out_path = Path(out_path)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    tmp = out_path.parent / f".{out_path.name}.tmp.{os.getpid()}"
    try:
        tmp.write_text(html_text, encoding="utf-8")
        os.replace(tmp, out_path)
    finally:
        if tmp.exists():
            tmp.unlink()
    return out_path


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Build the self-contained frontier-map/atlas.html.")
    parser.add_argument("--curated", type=Path, default=DEFAULT_CURATED)
    parser.add_argument("--data-dir", type=Path, default=DEFAULT_DATA_DIR)
    parser.add_argument("--out", type=Path, default=DEFAULT_ATLAS_OUT)
    args = parser.parse_args(argv)
    written = build_atlas(curated_path=args.curated, data_dir=args.data_dir, out_path=args.out)
    print(json.dumps({"atlas": str(written), "bytes": written.stat().st_size}))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
