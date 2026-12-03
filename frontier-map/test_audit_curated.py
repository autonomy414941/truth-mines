"""Unit tests for frontier-map/audit_curated.py."""
from __future__ import annotations

import csv
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

from audit_curated import audit_curated
from frontiers import CURATED_FIELDS, PROBLEM_FIELDS


def _write_csv(path: Path, fields: tuple[str, ...], rows: list[dict[str, str]]) -> None:
    with path.open("w", newline="", encoding="utf-8") as handle:
        writer = csv.DictWriter(handle, fieldnames=list(fields))
        writer.writeheader()
        for row in rows:
            writer.writerow({k: row.get(k, "") for k in fields})


def _valid_row(**overrides: str) -> dict[str, str]:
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
        "evidence_date": "2026-10-01",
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
            _write_csv(curated_p, CURATED_FIELDS, [_valid_row()])
            res = audit_curated(curated_p, problems_path=None)
            self.assertEqual(res["hard_errors"], [])
            self.assertEqual(res["metrics"]["total_rows"], 1)
            self.assertEqual(res["metrics"]["covered_fields"], 1)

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
            res = audit_curated(curated_p, problems_path=problems_p)
            m = res["metrics"]
            self.assertEqual(len(m["attention_mismatches"]), 1)
            self.assertEqual(m["active_famous_stale_pre_2025_count"], 1)
            self.assertEqual(m["active_famous_unchecked_count"], 1)


if __name__ == "__main__":
    unittest.main()
