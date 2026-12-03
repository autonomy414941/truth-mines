"""Unit tests for frontier-map/audit_curated.py."""
from __future__ import annotations

import csv
import datetime
import io
import json
import sys
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

from audit_curated import audit_curated, main as audit_main
from frontiers import CURATED_FIELDS, PROBLEM_FIELDS


def _write_csv(path: Path, fields: tuple[str, ...], rows: list[dict[str, str]]) -> None:
    with path.open("w", newline="", encoding="utf-8") as handle:
        writer = csv.DictWriter(handle, fieldnames=list(fields))
        writer.writeheader()
        for row in rows:
            writer.writerow({k: row.get(k, "") for k in fields})


def _valid_row(**overrides: str) -> dict[str, str]:
    evidence_date = overrides.get("evidence_date", "2026-10-01")
    base = {
        "id": "mahler-volume-conjecture",
        "title": "Mahler Conjecture on Volume Product",
        "field": "math.MG",
        "tier": "landmark",
        "status": "open",
        "verification": "paper",
        "attention": "active",
        "boundary": "Centrally symmetric convex bodies in d >= 4",
        "evidence": "Proved in d = 3 by Iriyeh-Shibata (2020); open for d >= 4.",
        "evidence_date": evidence_date,
        "verified_at": evidence_date,
        "source_url": "https://arxiv.org/abs/1706.01749",
        "watch_query": '"Mahler conjecture" "volume product"',
        "aliases": "Mahler's conjecture; Mahler volume conjecture",
    }
    base.update(overrides)
    return base


class TestAuditCurated(unittest.TestCase):
    def test_valid_curated_passes_with_zero_hard_errors(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            curated_p = Path(tmp) / "curated.csv"
            _write_csv(curated_p, CURATED_FIELDS, [_valid_row(verified_at="2026-12-03")])
            res = audit_curated(curated_p, problems_path=None, today=datetime.date(2026, 12, 3))
            self.assertEqual(res["hard_errors"], [])
            self.assertEqual(res["metrics"]["total_rows"], 1)
            self.assertEqual(res["metrics"]["covered_fields"], 1)
            self.assertEqual(res["scorecard"]["axes"]["freshness_and_grounding"]["ml_active_fresh_30d"], 1)

    def test_detects_invalid_and_preceding_verified_at(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            curated_p = Path(tmp) / "curated.csv"
            rows = [
                _valid_row(id="bad-order", aliases="Alias A", evidence_date="2026-10-05", verified_at="2026-10-04"),
                _valid_row(id="bad-date", aliases="Alias B", evidence_date="2026-10-05", verified_at="2026-02-30"),
            ]
            _write_csv(curated_p, CURATED_FIELDS, rows)
            res = audit_curated(curated_p, problems_path=None, today=datetime.date(2026, 12, 3))
            joined = "\n".join(res["hard_errors"])
            self.assertIn("precedes evidence_date", joined)
            self.assertIn("invalid verified_at", joined)

    def test_detects_missing_source_url_alias_collision_and_private_path(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            curated_p = Path(tmp) / "curated.csv"
            rows = [
                _valid_row(id="prob-a", aliases="Shared Alias", source_url=""),
                _valid_row(
                    id="prob-b",
                    aliases="shared alias",
                    evidence="Saved at /home/alice/secret/file.txt",
                    watch_query="",
                ),
            ]
            _write_csv(curated_p, CURATED_FIELDS, rows)
            res = audit_curated(curated_p, problems_path=None)
            joined = "\n".join(res["hard_errors"])
            self.assertIn("empty source_url", joined)
            self.assertIn("collides with 'prob-a'", joined)
            self.assertIn("private path", joined)
            self.assertIn("empty watch_query", joined)

    def test_detects_attention_mismatch_and_drift_metrics(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            curated_p = Path(tmp) / "curated.csv"
            problems_p = Path(tmp) / "problems.csv"
            _write_csv(
                curated_p,
                CURATED_FIELDS,
                [
                    _valid_row(
                        id="ours-mismatch",
                        boundary="All endpoints held by Truth Mines",
                        attention="active",
                        evidence_date="2022-01-01",
                        verified_at="2022-01-01",
                    )
                ],
            )
            _write_csv(
                problems_p,
                PROBLEM_FIELDS,
                [
                    {
                        "id": "ours-mismatch",
                        "drift": "unchecked",
                        "drift_hits": "0",
                        "truth_mines_path": "experiments/sample",
                    }
                ],
            )
            res = audit_curated(curated_p, problems_path=problems_p, today=datetime.date(2026, 12, 3))
            m = res["metrics"]
            self.assertEqual(len(m["attention_mismatches"]), 1)
            self.assertEqual(m["active_famous_stale_pre_2025_count"], 1)
            self.assertEqual(m["active_famous_unchecked_count"], 1)
            self.assertEqual(m["ml_active_fresh_30d_count"], 0)
            self.assertEqual(m["ml_active_stale_30d"], ["ours-mismatch"])

    def test_five_axis_scorecard_metrics_and_json_cli(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            curated_p = root / "curated.csv"
            problems_p = root / "problems.csv"
            meta_p = root / "meta.json"

            # 10 rows in math.CO (3 landmarks + 7 frontiers, including 1 bundle and 1 recall case)
            curated_rows: list[dict[str, str]] = [
                _valid_row(
                    id="cerny-conjecture",
                    title="Cerny Conjecture",
                    field="math.CO",
                    tier="landmark",
                    status="bounded",
                    evidence_date="2026-11-01",
                    verified_at="2026-12-03",
                    watch_query='"Cerny" conjecture automata',
                    aliases="Cerny conjecture",
                ),
                _valid_row(
                    id="stale-landmark",
                    title="Stale Landmark",
                    field="math.CO",
                    tier="landmark",
                    status="open",
                    evidence_date="2024-01-01",
                    verified_at="2024-01-01",
                    aliases="Stale Landmark",
                ),
                _valid_row(
                    id="fresh-millennium",
                    title="Fresh Millennium",
                    field="math.CO",
                    tier="millennium",
                    status="open",
                    evidence_date="2020-05-01",
                    verified_at="2026-11-20",
                    aliases="Fresh Millennium",
                ),
                _valid_row(
                    id="demo-bundle",
                    title="Demo Bundle",
                    field="math.CO",
                    tier="frontier",
                    status="open",
                    evidence_date="2026-11-10",
                    verified_at="2026-12-01",
                    aliases="Demo Bundle",
                ),
            ]
            for i in range(6):
                curated_rows.append(
                    _valid_row(
                        id=f"co-frontier-{i}",
                        title=f"CO Frontier {i}",
                        field="math.CO",
                        tier="frontier",
                        status="open",
                        evidence_date="2026-11-15",
                        verified_at="2026-12-01",
                        aliases=f"CO Frontier {i}",
                    )
                )
            _write_csv(curated_p, CURATED_FIELDS, curated_rows)

            problems_rows = [
                {
                    "id": "cerny-conjecture",
                    "tier": "landmark",
                    "origin": "curated; wikipedia",
                    "drift": "moved",
                    "drift_hits": "12",
                    "drift_checked_at": "2026-12-03T08:00:00Z",
                    "truth_mines_path": "",
                },
                {
                    "id": "stale-landmark",
                    "tier": "landmark",
                    "origin": "curated",
                    "drift": "current",
                    "drift_hits": "0",
                    "drift_checked_at": "2026-12-03T09:00:00Z",
                    "truth_mines_path": "",
                },
                {
                    "id": "fresh-millennium",
                    "tier": "millennium",
                    "origin": "curated; wikipedia",
                    "drift": "current",
                    "drift_hits": "0",
                    "drift_checked_at": "2026-12-03T09:00:00Z",
                    "truth_mines_path": "",
                },
                {
                    "id": "wp-only-1",
                    "tier": "catalog",
                    "origin": "wikipedia",
                    "drift": "unchecked",
                    "drift_hits": "0",
                    "drift_checked_at": "",
                    "truth_mines_path": "",
                },
                {
                    "id": "wp-only-2",
                    "tier": "catalog",
                    "origin": "wikipedia",
                    "drift": "unchecked",
                    "drift_hits": "0",
                    "drift_checked_at": "",
                    "truth_mines_path": "",
                },
            ]
            for row in curated_rows[3:]:
                problems_rows.append(
                    {
                        "id": row["id"],
                        "tier": row["tier"],
                        "origin": "curated",
                        "drift": "current",
                        "drift_hits": "0",
                        "drift_checked_at": "2026-12-03T08:30:00Z",
                        "truth_mines_path": "",
                    }
                )
            _write_csv(problems_p, PROBLEM_FIELDS, problems_rows)

            meta_p.write_text(
                json.dumps(
                    {
                        "generated_at": "2026-12-03T09:10:00Z",
                        "recall": {"caught": 7, "total": 7},
                        "sources": {
                            "venue_health": {
                                "drift_arxiv": {"status": "ok"},
                                "drift_openalex": {"status": "fallback"},
                                "drift_hexagon": {"status": "degraded"},
                            },
                            "venue_health_summary": {"ok": 1, "fallback": 1, "degraded": 1},
                        },
                    }
                ),
                encoding="utf-8",
            )

            buf = io.StringIO()
            with redirect_stdout(buf):
                rc = audit_main(
                    [
                        "--curated",
                        str(curated_p),
                        "--problems",
                        str(problems_p),
                        "--meta",
                        str(meta_p),
                        "--today",
                        "2026-12-03",
                        "--json",
                        "--strict",
                    ]
                )
            # Aspirational Direction B targets are unmet, but hard hygiene is clean -> --strict exits 0
            self.assertEqual(rc, 0)
            payload = json.loads(buf.getvalue())
            axes = payload["scorecard"]["axes"]

            # 1. Recall
            self.assertEqual(axes["recall"]["catalog_caught"], 7)
            self.assertEqual(axes["recall"]["catalog_total"], 7)
            self.assertEqual(axes["recall"]["curated_cases_applicable"], 1)
            self.assertEqual(axes["recall"]["curated_cases_caught"], 1)
            self.assertTrue(axes["recall"]["meets_target"])

            # 2. Precision
            self.assertEqual(axes["precision"]["high_noise_moved_count"], 1)
            self.assertFalse(axes["precision"]["meets_target"])

            # 3. Coverage & Volume
            self.assertEqual(axes["coverage_and_volume"]["curated_rows"], 10)
            self.assertEqual(axes["coverage_and_volume"]["wikipedia_curated"], 2)
            self.assertEqual(axes["coverage_and_volume"]["wikipedia_total"], 4)
            self.assertAlmostEqual(axes["coverage_and_volume"]["wikipedia_coverage"], 0.5)
            self.assertEqual(axes["coverage_and_volume"]["fields_meeting_depth"], 1)
            self.assertEqual(axes["coverage_and_volume"]["fields_meeting_depth_codes"], ["math.CO"])
            self.assertEqual(axes["coverage_and_volume"]["bundles_count"], 1)
            self.assertFalse(axes["coverage_and_volume"]["meets_target"])

            # 4. Freshness & Grounding
            self.assertEqual(axes["freshness_and_grounding"]["ml_active_total"], 3)
            self.assertEqual(axes["freshness_and_grounding"]["ml_active_fresh_30d"], 2)
            self.assertEqual(axes["freshness_and_grounding"]["ml_active_stale_30d"], ["stale-landmark"])
            self.assertEqual(axes["freshness_and_grounding"]["unchecked_famous_count"], 0)
            self.assertTrue(axes["freshness_and_grounding"]["hygiene_clean"])
            self.assertFalse(axes["freshness_and_grounding"]["meets_target"])

            # 5. Scalability & Health
            self.assertEqual(axes["scalability_and_health"]["venue_health_summary"], {"ok": 1, "fallback": 1, "degraded": 1})
            self.assertEqual(axes["scalability_and_health"]["degraded_venues"], ["drift_hexagon"])
            self.assertEqual(axes["scalability_and_health"]["last_drift_checked_at"], "2026-12-03T09:00:00Z")
            self.assertEqual(axes["scalability_and_health"]["curated_non_settled_unchecked"], 0)
            self.assertFalse(axes["scalability_and_health"]["meets_target"])

    def test_strict_exits_nonzero_on_hard_hygiene_failures_only(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            curated_p = root / "curated.csv"
            problems_p = root / "problems.csv"

            # Missing alias on a landmark triggers strict failure
            _write_csv(curated_p, CURATED_FIELDS, [_valid_row(aliases="", verified_at="2026-12-03")])
            _write_csv(problems_p, PROBLEM_FIELDS, [])
            with redirect_stdout(io.StringIO()):
                rc_alias = audit_main(["--curated", str(curated_p), "--problems", str(problems_p), "--strict"])
            self.assertEqual(rc_alias, 1)

            # Attention mismatch triggers strict failure
            _write_csv(
                curated_p,
                CURATED_FIELDS,
                [_valid_row(attention="ours", verified_at="2026-12-03")],
            )
            _write_csv(
                problems_p,
                PROBLEM_FIELDS,
                [{"id": "mahler-volume-conjecture", "drift": "current", "drift_hits": "0", "truth_mines_path": ""}],
            )
            with redirect_stdout(io.StringIO()):
                rc_attn = audit_main(["--curated", str(curated_p), "--problems", str(problems_p), "--strict"])
            self.assertEqual(rc_attn, 1)

            # verified_at < evidence_date triggers strict failure
            _write_csv(
                curated_p,
                CURATED_FIELDS,
                [_valid_row(evidence_date="2026-12-02", verified_at="2026-12-01")],
            )
            with redirect_stdout(io.StringIO()):
                rc_date = audit_main(["--curated", str(curated_p), "--problems", str(problems_p), "--strict"])
            self.assertEqual(rc_date, 1)


if __name__ == "__main__":
    unittest.main()
