"""Behavior tests for frontier-map/shortlist.py."""
from __future__ import annotations

import csv
import dataclasses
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

from shortlist import (
    FrontierCandidate,
    filter_and_rank,
    load_candidates,
    main,
)

CURATED_HEADER = (
    "id",
    "title",
    "field",
    "tier",
    "status",
    "verification",
    "attention",
    "boundary",
    "evidence",
    "evidence_date",
    "verified_at",
    "source_url",
    "watch_query",
    "aliases",
)

PROBLEMS_HEADER = (
    "id",
    "drift",
    "drift_hits",
    "truth_mines_path",
)


def _write_csv(path: Path, fieldnames: tuple[str, ...], rows: list[dict[str, str]]) -> None:
    with path.open("w", encoding="utf-8", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=list(fieldnames), lineterminator="\n")
        writer.writeheader()
        for row in rows:
            writer.writerow({key: row.get(key, "") for key in fieldnames})


def _curated_row(**overrides: str) -> dict[str, str]:
    base = {
        "id": "alpha-problem",
        "title": "Alpha Problem",
        "field": "math.CO",
        "tier": "frontier",
        "status": "open",
        "verification": "paper",
        "attention": "quiet",
        "boundary": "Open for all n >= 5",
        "evidence": "Baseline paper.",
        "evidence_date": "2020-06-15",
        "verified_at": "2026-12-03",
        "source_url": "https://arxiv.org/abs/2006.00001",
        "watch_query": '"alpha problem"',
        "aliases": "",
    }
    base.update(overrides)
    return base


def _candidate(**overrides: object) -> FrontierCandidate:
    base: dict[str, object] = {
        "id": "alpha-problem",
        "title": "Alpha Problem",
        "field": "math.CO",
        "tier": "frontier",
        "status": "open",
        "attention": "quiet",
        "drift": "current",
        "drift_hits": 0,
        "evidence_date": "2020-06-15",
        "verified_at": "2026-12-03",
        "source_url": "https://arxiv.org/abs/2006.00001",
        "boundary": "Open for all n >= 5",
        "has_local_experiment": False,
        "has_prior_work_note": False,
    }
    base.update(overrides)
    return FrontierCandidate(**base)


class LoadCandidatesTests(unittest.TestCase):
    def test_joins_problems_case_insensitively_and_defaults_missing_drift(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            curated = root / "curated.csv"
            problems = root / "problems.csv"
            _write_csv(
                curated,
                CURATED_HEADER,
                [
                    _curated_row(id="Case-Id", title="Case Matched"),
                    _curated_row(id="missing-in-problems", title="Missing Drift"),
                    _curated_row(id="bad-hits", title="Malformed Hits"),
                ],
            )
            _write_csv(
                problems,
                PROBLEMS_HEADER,
                [
                    {"id": "case-id", "drift": "MOVED", "drift_hits": "7"},
                    {"id": "bad-hits", "drift": "", "drift_hits": "n/a"},
                ],
            )

            loaded = load_candidates(curated, problems)
            by_id = {c.id: c for c in loaded}

            self.assertEqual(len(loaded), 3)
            self.assertEqual(by_id["Case-Id"].drift, "moved")
            self.assertEqual(by_id["Case-Id"].drift_hits, 7)
            self.assertEqual(by_id["missing-in-problems"].drift, "unchecked")
            self.assertEqual(by_id["missing-in-problems"].drift_hits, 0)
            self.assertEqual(by_id["bad-hits"].drift, "unchecked")
            self.assertEqual(by_id["bad-hits"].drift_hits, 0)
            with self.assertRaises(dataclasses.FrozenInstanceError):
                by_id["Case-Id"].drift = "current"  # type: ignore[misc]

    def test_detects_exact_local_experiments_and_prior_work_without_fuzzy_matching(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            curated = root / "curated.csv"
            problems = root / "problems.csv"
            (root / "experiments" / "direct-exp").mkdir(parents=True)
            (root / "experiments" / "aliased-exp").mkdir(parents=True)
            (root / "experiments" / "near-match-extra").mkdir(parents=True)
            (root / "experiments" / "file-not-dir").write_text("x", encoding="utf-8")
            (root / "mining" / "prior-work").mkdir(parents=True)
            (root / "mining" / "prior-work" / "direct-note.md").write_text("# note", encoding="utf-8")
            (root / "mining" / "prior-work" / "alias-note.md").write_text("# note", encoding="utf-8")
            (root / "mining" / "prior-work" / "dir-not-file").mkdir()

            _write_csv(
                curated,
                CURATED_HEADER,
                [
                    _curated_row(id="direct-exp"),
                    _curated_row(id="canonical-id", aliases="other; aliased-exp"),
                    _curated_row(id="near-match"),
                    _curated_row(id="file-not-dir"),
                    _curated_row(id="direct-note"),
                    _curated_row(id="note-via-alias", aliases="alias-note"),
                    _curated_row(id="dir-not-file"),
                ],
            )
            _write_csv(problems, PROBLEMS_HEADER, [])

            loaded = load_candidates(curated, problems, repo_root=root)
            by_id = {c.id: c for c in loaded}

            self.assertTrue(by_id["direct-exp"].has_local_experiment)
            self.assertTrue(by_id["canonical-id"].has_local_experiment)
            self.assertFalse(by_id["near-match"].has_local_experiment)
            self.assertFalse(by_id["file-not-dir"].has_local_experiment)

            self.assertTrue(by_id["direct-note"].has_prior_work_note)
            self.assertTrue(by_id["note-via-alias"].has_prior_work_note)
            self.assertFalse(by_id["dir-not-file"].has_prior_work_note)

            no_repo = load_candidates(curated, problems, repo_root=None)
            self.assertTrue(all(not c.has_local_experiment and not c.has_prior_work_note for c in no_repo))

    def test_marks_local_experiment_from_truth_mines_path_and_filters_it(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            curated = root / "curated.csv"
            problems = root / "problems.csv"
            (root / "experiments" / "unrelated-folder-name").mkdir(parents=True)

            _write_csv(
                curated,
                CURATED_HEADER,
                [
                    _curated_row(id="lean-backed-problem", evidence_date="2020-01-01"),
                    _curated_row(id="open-target", evidence_date="2021-01-01"),
                ],
            )
            _write_csv(
                problems,
                PROBLEMS_HEADER,
                [
                    {
                        "id": "lean-backed-problem",
                        "drift": "current",
                        "drift_hits": "0",
                        "truth_mines_path": "TruthMines/LeanBackedProblem",
                    },
                    {
                        "id": "open-target",
                        "drift": "current",
                        "drift_hits": "0",
                        "truth_mines_path": "   ",
                    },
                ],
            )

            for repo_arg in (None, root):
                loaded = load_candidates(curated, problems, repo_root=repo_arg)
                by_id = {c.id: c for c in loaded}
                self.assertTrue(by_id["lean-backed-problem"].has_local_experiment)
                self.assertFalse(by_id["open-target"].has_local_experiment)

                excluded = filter_and_rank(
                    loaded,
                    tiers=["frontier"],
                    statuses=["open"],
                    attentions=["quiet"],
                    exclude_local=True,
                )
                self.assertEqual([c.id for c in excluded], ["open-target"])

                included = filter_and_rank(
                    loaded,
                    tiers=["frontier"],
                    statuses=["open"],
                    attentions=["quiet"],
                    exclude_local=False,
                )
                self.assertEqual([c.id for c in included], ["lean-backed-problem", "open-target"])

            base_args = [
                "--curated",
                str(curated),
                "--problems",
                str(problems),
                "--repo-root",
                str(root),
                "--json",
            ]
            buf_default = io.StringIO()
            with redirect_stdout(buf_default):
                self.assertEqual(main(base_args), 0)
            self.assertEqual([item["id"] for item in json.loads(buf_default.getvalue())], ["open-target"])

            buf_included = io.StringIO()
            with redirect_stdout(buf_included):
                self.assertEqual(main([*base_args, "--include-local"]), 0)
            self.assertEqual(
                [item["id"] for item in json.loads(buf_included.getvalue())],
                ["lean-backed-problem", "open-target"],
            )


class FilterAndRankTests(unittest.TestCase):
    def test_filters_by_tier_status_attention_field_moved_local_and_year(self) -> None:
        candidates = [
            _candidate(id="keep-old", field="math.PR", evidence_date="2020-05-01"),
            _candidate(id="keep-exact-year", field="math.FA", evidence_date="2022"),
            _candidate(id="drop-tier", tier="landmark", field="math.PR"),
            _candidate(id="drop-status", status="settled", field="math.PR"),
            _candidate(id="drop-attention", attention="active", field="math.PR"),
            _candidate(id="drop-field", field="math.CO"),
            _candidate(id="drop-moved", field="math.PR", drift="moved"),
            _candidate(id="drop-local", field="math.PR", has_local_experiment=True),
            _candidate(id="keep-prior-work-only", field="math.PR", has_prior_work_note=True, evidence_date="2021-01-01"),
            _candidate(id="drop-too-new", field="math.PR", evidence_date="2023-01-01"),
            _candidate(id="drop-empty-date", field="math.PR", evidence_date=""),
            _candidate(id="drop-bad-date", field="math.PR", evidence_date="approx-2020"),
            _candidate(id="drop-five-digit-year", field="math.PR", evidence_date="20201-01-01"),
        ]

        filtered = filter_and_rank(
            candidates,
            tiers=["frontier"],
            statuses=["open", "bounded"],
            attentions=["quiet"],
            fields=["math.PR", "math.fa"],
            max_evidence_year=2022,
            exclude_moved=True,
            exclude_local=True,
            limit=20,
        )
        self.assertEqual([c.id for c in filtered], ["keep-old", "keep-prior-work-only", "keep-exact-year"])

        with_default_moved = filter_and_rank(
            candidates,
            tiers=["frontier"],
            statuses=["open", "bounded"],
            attentions=["quiet"],
            fields=["math.PR"],
            max_evidence_year=2022,
            limit=None,
        )
        self.assertEqual(
            [c.id for c in with_default_moved],
            ["keep-old", "keep-prior-work-only", "drop-moved"],
        )

        with_moved_and_local = filter_and_rank(
            candidates,
            tiers=["frontier"],
            statuses=["open", "bounded"],
            attentions=["quiet"],
            fields=["math.PR"],
            max_evidence_year=2022,
            exclude_moved=False,
            exclude_local=False,
            limit=None,
        )
        self.assertEqual(
            [c.id for c in with_moved_and_local],
            ["keep-old", "drop-local", "keep-prior-work-only", "drop-moved"],
        )

    def test_deterministic_ranking_across_tier_drift_date_and_id(self) -> None:
        pool = [
            _candidate(id="m-frontier-moved", drift="moved", tier="frontier", evidence_date="1990-01-01"),
            _candidate(id="c-watch", drift="current", tier="watch", evidence_date="1990-01-01"),
            _candidate(id="c-frontier", drift="current", tier="frontier", evidence_date="1990-01-01"),
            _candidate(id="m-landmark-moved", drift="moved", tier="landmark", evidence_date="1990-01-01"),
            _candidate(id="u-landmark-unchecked", drift="unchecked", tier="landmark", evidence_date="1990-01-01"),
            _candidate(id="c-landmark-new", drift="current", tier="landmark", evidence_date="2024-03-01"),
            _candidate(id="c-landmark-nodate", drift="current", tier="landmark", evidence_date=""),
            _candidate(id="c-landmark-old-b", drift="current", tier="landmark", evidence_date="2018-01-01"),
            _candidate(id="c-landmark-old-a", drift="current", tier="landmark", evidence_date="2018-01-01"),
            _candidate(id="m-millennium-moved", drift="moved", tier="millennium", evidence_date="2024-01-01"),
            _candidate(id="c-millennium", drift="current", tier="millennium", evidence_date="2020-01-01"),
        ]

        expected_ids = [
            "c-millennium",
            "m-millennium-moved",
            "c-landmark-old-a",
            "c-landmark-old-b",
            "c-landmark-new",
            "c-landmark-nodate",
            "u-landmark-unchecked",
            "m-landmark-moved",
            "c-frontier",
            "m-frontier-moved",
            "c-watch",
        ]

        forward = filter_and_rank(
            pool,
            tiers=["frontier", "landmark", "watch", "millennium"],
            statuses=["open"],
            attentions=["quiet"],
            exclude_local=False,
            limit=None,
        )
        reversed_input = filter_and_rank(
            list(reversed(pool)),
            tiers=["frontier", "landmark", "watch", "millennium"],
            statuses=["open"],
            attentions=["quiet"],
            exclude_local=False,
            limit=None,
        )
        self.assertEqual([c.id for c in forward], expected_ids)
        self.assertEqual([c.id for c in reversed_input], expected_ids)

        limited = filter_and_rank(
            pool,
            tiers=["frontier", "landmark", "watch", "millennium"],
            statuses=["open"],
            attentions=["quiet"],
            exclude_local=False,
            limit=3,
        )
        self.assertEqual([c.id for c in limited], expected_ids[:3])
        self.assertEqual(
            filter_and_rank(pool, tiers=["frontier"], statuses=["open"], attentions=["quiet"], limit=0),
            [],
        )
        with self.assertRaises(ValueError):
            filter_and_rank(pool, tiers=["frontier"], statuses=["open"], attentions=["quiet"], limit=-1)


class CliTests(unittest.TestCase):
    def _run_cli(self, argv: list[str]) -> tuple[int, str]:
        buf = io.StringIO()
        with redirect_stdout(buf):
            code = main(argv)
        return code, buf.getvalue()

    def test_markdown_and_json_cli_output(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            curated = root / "curated.csv"
            problems = root / "problems.csv"
            (root / "experiments" / "local-prob").mkdir(parents=True)
            _write_csv(
                curated,
                CURATED_HEADER,
                [
                    _curated_row(
                        id="pipe-prob",
                        title="Norm |x| <= 1\nSecond line",
                        field="math.FA",
                        tier="frontier",
                        attention="quiet",
                        evidence_date="2021-04-01",
                    ),
                    _curated_row(
                        id="older-prob",
                        title="Older Problem",
                        field="math.PR",
                        tier="frontier",
                        attention="quiet",
                        evidence_date="2019-02-01",
                    ),
                    _curated_row(
                        id="moved-frontier-prob",
                        title="Moved Frontier Problem",
                        field="math.PR",
                        tier="frontier",
                        attention="quiet",
                        evidence_date="2010-01-01",
                    ),
                    _curated_row(
                        id="landmark-active",
                        title="Famous Active Landmark",
                        field="math.NT",
                        tier="landmark",
                        attention="active",
                        evidence_date="2022-05-01",
                    ),
                    _curated_row(
                        id="landmark-crowded-moved",
                        title="Famous Crowded Moved Landmark",
                        field="math.CO",
                        tier="landmark",
                        attention="crowded",
                        evidence_date="2018-07-01",
                    ),
                    _curated_row(
                        id="local-prob",
                        title="Already Explored",
                        field="math.PR",
                        tier="landmark",
                        attention="active",
                        evidence_date="2015-01-01",
                    ),
                    _curated_row(
                        id="dead-end-landmark",
                        title="Dead End Landmark",
                        field="math.CO",
                        tier="landmark",
                        attention="dead_end",
                        evidence_date="2012-01-01",
                    ),
                ],
            )
            _write_csv(
                problems,
                PROBLEMS_HEADER,
                [
                    {"id": "pipe-prob", "drift": "current", "drift_hits": "0"},
                    {"id": "older-prob", "drift": "current", "drift_hits": "0"},
                    {"id": "moved-frontier-prob", "drift": "moved", "drift_hits": "4"},
                    {"id": "landmark-active", "drift": "current", "drift_hits": "0"},
                    {"id": "landmark-crowded-moved", "drift": "moved", "drift_hits": "3"},
                    {"id": "local-prob", "drift": "current", "drift_hits": "0"},
                    {"id": "dead-end-landmark", "drift": "current", "drift_hits": "0"},
                ],
            )

            base_args = [
                "--curated",
                str(curated),
                "--problems",
                str(problems),
                "--repo-root",
                str(root),
            ]

            code, md_out = self._run_cli(base_args)
            self.assertEqual(code, 0)
            lines = md_out.strip().splitlines()
            self.assertEqual(lines[0], "| id | field | tier | status | drift | evidence_date | title |")
            self.assertEqual(lines[1], "| --- | --- | --- | --- | --- | --- | --- |")
            self.assertEqual(len(lines), 7)
            self.assertIn(
                "| landmark-active | math.NT | landmark | open | current | 2022-05-01 | Famous Active Landmark |",
                lines[2],
            )
            self.assertIn(
                "| landmark-crowded-moved | math.CO | landmark | open | moved | 2018-07-01 | Famous Crowded Moved Landmark |",
                lines[3],
            )
            self.assertIn(
                "| older-prob | math.PR | frontier | open | current | 2019-02-01 | Older Problem |",
                lines[4],
            )
            self.assertIn(r"Norm \|x\| <= 1 Second line", lines[5])
            self.assertIn(
                "| moved-frontier-prob | math.PR | frontier | open | moved | 2010-01-01 | Moved Frontier Problem |",
                lines[6],
            )

            code, only_current_json = self._run_cli([*base_args, "--only-current", "--json"])
            self.assertEqual(code, 0)
            self.assertEqual(
                [item["id"] for item in json.loads(only_current_json)],
                ["landmark-active", "older-prob", "pipe-prob"],
            )

            code, json_out = self._run_cli([*base_args, "--include-local", "--limit", "0", "--json"])
            self.assertEqual(code, 0)
            payload = json.loads(json_out)
            self.assertEqual(
                [item["id"] for item in payload],
                [
                    "local-prob",
                    "landmark-active",
                    "landmark-crowded-moved",
                    "older-prob",
                    "pipe-prob",
                    "moved-frontier-prob",
                ],
            )
            self.assertIs(payload[0]["has_local_experiment"], True)
            self.assertEqual(payload[2]["drift_hits"], 3)
            self.assertEqual(payload[5]["drift_hits"], 4)

            code, empty_json = self._run_cli([*base_args, "--fields", "math.AG", "--json"])
            self.assertEqual(code, 0)
            self.assertEqual(json.loads(empty_json), [])

    def test_live_repo_smoke(self) -> None:
        candidates = load_candidates(HERE / "curated.csv", HERE / "data" / "problems.csv", repo_root=HERE.parent)
        self.assertGreater(len(candidates), 100)
        self.assertTrue(any(c.has_local_experiment for c in candidates))
        self.assertTrue(any(c.has_prior_work_note for c in candidates))

        expected_tier_order = {"millennium": 0, "landmark": 1, "frontier": 2, "watch": 3}
        expected_drift_order = {"current": 0, "unchecked": 1, "moved": 2}

        code, out_default = self._run_cli(["--limit", "10", "--json"])
        self.assertEqual(code, 0)
        default_items = json.loads(out_default)
        self.assertIsInstance(default_items, list)
        self.assertGreater(len(default_items), 0)
        self.assertLessEqual(len(default_items), 10)
        self.assertEqual(default_items[0]["tier"], "landmark")
        for item in default_items:
            self.assertIn(item["tier"], {"landmark", "frontier"})
            self.assertIn(item["status"], {"open", "bounded"})
            self.assertIn(item["attention"], {"quiet", "active", "crowded"})
            self.assertFalse(item["has_local_experiment"])

        code, out_only_current = self._run_cli(["--only-current", "--limit", "10", "--json"])
        self.assertEqual(code, 0)
        current_items = json.loads(out_only_current)
        self.assertGreater(len(current_items), 0)
        self.assertLessEqual(len(current_items), 10)
        for item in current_items:
            self.assertNotEqual(item["drift"], "moved")
            self.assertFalse(item["has_local_experiment"])

        code, out_2022 = self._run_cli(["--max-evidence-year", "2022", "--limit", "10", "--json"])
        self.assertEqual(code, 0)
        items_2022 = json.loads(out_2022)
        self.assertGreater(len(items_2022), 0)
        self.assertLessEqual(len(items_2022), 10)
        keys = [
            (
                expected_tier_order.get(item["tier"], len(expected_tier_order)),
                expected_drift_order.get(item["drift"], len(expected_drift_order)),
                item["evidence_date"],
                item["id"],
            )
            for item in items_2022
        ]
        self.assertEqual(keys, sorted(keys))
        for item in items_2022:
            self.assertLessEqual(int(item["evidence_date"][:4]), 2022)
            self.assertFalse(item["has_local_experiment"])

        code, md_smoke = self._run_cli(["--max-evidence-year", "2022", "--limit", "10"])
        self.assertEqual(code, 0)
        self.assertTrue(md_smoke.startswith("| id | field | tier | status | drift | evidence_date | title |"))


if __name__ == "__main__":
    unittest.main()
