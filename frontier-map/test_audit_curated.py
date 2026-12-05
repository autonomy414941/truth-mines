from __future__ import annotations

import ast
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

from audit_curated import audit_curated, has_hard_hygiene_failures, main as audit_main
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
            self.assertEqual(set(res.keys()), {"hard_errors", "warnings", "metrics"})
            self.assertEqual(res["hard_errors"], [])
            self.assertFalse(has_hard_hygiene_failures(res))
            self.assertEqual(res["metrics"]["total_rows"], 1)
            self.assertEqual(res["metrics"]["covered_fields"], 1)
            self.assertEqual(res["metrics"]["total_fields"], 30)
            self.assertEqual(res["metrics"]["ml_active_fresh_30d_count"], 1)
            self.assertAlmostEqual(res["metrics"]["ml_active_fresh_30d_rate"], 1.0)

    def test_detects_header_mismatch_and_malformed_rows(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            bad_header = root / "bad_header.csv"
            bad_header.write_text("id,title\np1,Demo\n", encoding="utf-8")
            res = audit_curated(bad_header, problems_path=None)
            self.assertEqual(set(res.keys()), {"hard_errors", "warnings", "metrics"})
            self.assertTrue(has_hard_hygiene_failures(res))
            self.assertIn("Header mismatch", "\n".join(res["hard_errors"]))

            malformed = root / "malformed.csv"
            malformed.write_text(
                ",".join(CURATED_FIELDS) + "\nonly-one-column\n",
                encoding="utf-8",
            )
            res_malformed = audit_curated(malformed, problems_path=None)
            self.assertTrue(has_hard_hygiene_failures(res_malformed))
            self.assertIn("malformed column count", "\n".join(res_malformed["hard_errors"]))

    def test_detects_invalid_enums_dates_empty_fields_and_duplicates(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            curated_p = Path(tmp) / "curated.csv"
            rows = [
                _valid_row(
                    id="bad-order",
                    aliases="Alias A",
                    evidence_date="2026-10-05",
                    verified_at="2026-10-04",
                    source_url="ftp://example.org/paper.pdf",
                ),
                _valid_row(
                    id="bad-order",
                    title="",
                    field="math.INVALID",
                    tier="unknown",
                    status="unknown",
                    verification="unknown",
                    attention="unknown",
                    boundary="",
                    evidence="",
                    evidence_date="2026-02-30",
                    verified_at="2026-02-30",
                    aliases="Alias B",
                ),
                _valid_row(id="", aliases="Alias C"),
            ]
            _write_csv(curated_p, CURATED_FIELDS, rows)
            res = audit_curated(curated_p, problems_path=None, today=datetime.date(2026, 12, 3))
            joined = "\n".join(res["hard_errors"])
            self.assertIn("precedes evidence_date", joined)
            self.assertIn("non-http source_url", joined)
            self.assertIn("duplicate id 'bad-order'", joined)
            self.assertIn("empty title", joined)
            self.assertIn("invalid field", joined)
            self.assertIn("invalid tier", joined)
            self.assertIn("invalid status", joined)
            self.assertIn("invalid verification", joined)
            self.assertIn("invalid attention", joined)
            self.assertIn("empty boundary", joined)
            self.assertIn("empty evidence", joined)
            self.assertIn("invalid evidence_date", joined)
            self.assertIn("invalid verified_at", joined)
            self.assertIn("empty id", joined)

    def test_detects_missing_source_url_alias_collision_private_path_and_watch_query(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            curated_p = Path(tmp) / "curated.csv"
            private_sample = "Saved at " + "/" + "home" + "/alice/secret/file.txt"
            rows = [
                _valid_row(id="prob-a", aliases="Shared Alias", source_url=""),
                _valid_row(
                    id="prob-b",
                    aliases="shared alias",
                    evidence=private_sample,
                    watch_query="",
                ),
                _valid_row(
                    id="prob-settled",
                    status="settled",
                    watch_query="",
                    aliases="Settled Alias",
                ),
            ]
            _write_csv(curated_p, CURATED_FIELDS, rows)
            res = audit_curated(curated_p, problems_path=None)
            joined = "\n".join(res["hard_errors"])
            self.assertIn("empty source_url", joined)
            self.assertIn("collides with 'prob-a'", joined)
            self.assertIn("private path", joined)
            self.assertIn("prob-b): empty watch_query", joined)
            self.assertNotIn("prob-settled", joined)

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
            self.assertTrue(has_hard_hygiene_failures(res))

    def test_descriptive_metrics_recall_venue_health_and_cli_outputs(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            curated_p = root / "curated.csv"
            problems_p = root / "problems.csv"
            meta_p = root / "meta.json"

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
                    id="co-frontier",
                    title="CO Frontier",
                    field="math.CO",
                    tier="frontier",
                    status="open",
                    evidence_date="2026-11-15",
                    verified_at="2026-12-01",
                    aliases="CO Frontier",
                ),
            ]
            _write_csv(curated_p, CURATED_FIELDS, curated_rows)

            problems_rows = [
                {
                    "id": "cerny-conjecture",
                    "tier": "landmark",
                    "origin": "curated",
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
                    "origin": "curated",
                    "drift": "current",
                    "drift_hits": "0",
                    "drift_checked_at": "2026-12-03T09:00:00Z",
                    "truth_mines_path": "",
                },
                {
                    "id": "co-frontier",
                    "tier": "frontier",
                    "origin": "curated",
                    "drift": "current",
                    "drift_hits": "0",
                    "drift_checked_at": "2026-12-03T08:30:00Z",
                    "truth_mines_path": "",
                },
            ]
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

            common_args = [
                "--curated",
                str(curated_p),
                "--problems",
                str(problems_p),
                "--meta",
                str(meta_p),
                "--today",
                "2026-12-03",
            ]

            json_buf = io.StringIO()
            with redirect_stdout(json_buf):
                rc_json = audit_main([*common_args, "--json", "--strict"])
            self.assertEqual(rc_json, 0)
            payload = json.loads(json_buf.getvalue())
            self.assertEqual(set(payload.keys()), {"hard_errors", "warnings", "metrics"})
            self.assertEqual(payload["hard_errors"], [])

            m = payload["metrics"]
            self.assertEqual(m["total_rows"], 4)
            self.assertEqual(m["by_tier"], {"landmark": 2, "millennium": 1, "frontier": 1})
            self.assertEqual(m["covered_fields"], 1)
            self.assertEqual(m["total_fields"], 30)
            self.assertEqual(len(m["zero_coverage_fields"]), 29)
            self.assertEqual(m["top_field"], "math.CO")
            self.assertEqual(m["top_field_count"], 4)
            self.assertAlmostEqual(m["top_field_share"], 1.0)

            self.assertEqual(m["recall"]["catalog_caught"], 7)
            self.assertEqual(m["recall"]["catalog_total"], 7)
            self.assertAlmostEqual(m["recall"]["catalog_rate"], 1.0)
            self.assertEqual(m["recall"]["curated_cases_applicable"], 1)
            self.assertEqual(m["recall"]["curated_cases_caught"], 1)
            self.assertEqual(m["recall"]["curated_missed"], [])

            self.assertEqual(m["ml_active_total"], 3)
            self.assertEqual(m["ml_active_fresh_30d_count"], 2)
            self.assertEqual(m["ml_active_stale_30d"], ["stale-landmark"])
            self.assertEqual(m["famous_active_total"], 4)
            self.assertEqual(m["famous_active_fresh_30d_count"], 3)
            self.assertEqual(m["active_famous_unchecked_count"], 0)
            self.assertEqual(m["active_famous_moved_count"], 1)
            self.assertEqual(m["active_famous_high_noise_moved_count"], 1)
            self.assertEqual(
                m["active_famous_high_noise_moved"],
                [{"id": "cerny-conjecture", "hits": 12}],
            )
            self.assertEqual(m["curated_non_settled_total"], 4)
            self.assertEqual(m["curated_non_settled_unchecked"], 0)
            self.assertEqual(m["last_drift_checked_at"], "2026-12-03T09:00:00Z")

            self.assertEqual(m["venue_health_summary"], {"ok": 1, "fallback": 1, "degraded": 1})
            self.assertEqual(m["degraded_venues"], ["drift_hexagon"])
            self.assertEqual(m["fallback_venues"], ["drift_openalex"])
            self.assertEqual(m["meta_generated_at"], "2026-12-03T09:10:00Z")

            text_buf = io.StringIO()
            with redirect_stdout(text_buf):
                rc_text = audit_main([*common_args, "--strict"])
            self.assertEqual(rc_text, 0)
            rendered = text_buf.getvalue()
            self.assertIn("curated.csv rows: 4", rendered)
            self.assertIn("field coverage: 1/30", rendered)
            self.assertIn("recall: catalog=7/7 (100.0%)", rendered)
            self.assertIn("venues: ok=1 fallback=1 degraded=1 (degraded: drift_hexagon)", rendered)
            self.assertIn("hygiene: hard_errors=0, attention_mismatches=0, missing_famous_aliases=0", rendered)
            self.assertNotIn("[PASS]", rendered)
            self.assertNotIn("[GAP]", rendered)
            self.assertNotIn("Direction B", rendered)

    def test_strict_exits_nonzero_on_hard_hygiene_failures_only(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            curated_p = root / "curated.csv"
            problems_p = root / "problems.csv"

            _write_csv(curated_p, CURATED_FIELDS, [_valid_row(aliases="", verified_at="2026-12-03")])
            _write_csv(problems_p, PROBLEM_FIELDS, [])
            with redirect_stdout(io.StringIO()):
                rc_alias = audit_main(["--curated", str(curated_p), "--problems", str(problems_p), "--strict"])
            self.assertEqual(rc_alias, 1)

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

            _write_csv(
                curated_p,
                CURATED_FIELDS,
                [_valid_row(evidence_date="2026-12-02", verified_at="2026-12-01")],
            )
            with redirect_stdout(io.StringIO()):
                rc_date = audit_main(["--curated", str(curated_p), "--problems", str(problems_p), "--strict"])
            self.assertEqual(rc_date, 1)

            curated_p.write_text("id,title\np1,Bad header\n", encoding="utf-8")
            with redirect_stdout(io.StringIO()):
                rc_hdr = audit_main(["--curated", str(curated_p), "--problems", str(problems_p), "--strict"])
            self.assertEqual(rc_hdr, 1)

    def test_audit_curated_module_has_no_bare_asserts(self) -> None:
        source = (HERE / "audit_curated.py").read_text(encoding="utf-8")
        tree = ast.parse(source, filename="audit_curated.py")
        assert_lines = [node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert)]
        self.assertEqual(assert_lines, [])


if __name__ == "__main__":
    unittest.main()
