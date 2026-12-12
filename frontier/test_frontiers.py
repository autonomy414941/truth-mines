"""Behavioral tests for curated.csv, unified problems.csv, drift detection, meta.json, atlas.py, and live dataset invariants."""
from __future__ import annotations

import csv
import dataclasses
import datetime
import json
import re
import shutil
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest import mock

import atlas
import build
import frontiers
import landscape
import refresh
import venues

HERE = Path(__file__).resolve().parent


def _write_curated(path: Path, rows: list[dict[str, str]]) -> None:
    with path.open("w", newline="", encoding="utf-8") as handle:
        writer = csv.DictWriter(handle, list(frontiers.CURATED_FIELDS), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def _sample_curated_row(**overrides: str) -> dict[str, str]:
    evidence_date = overrides.get("evidence_date", "2025-01-15")
    base = {
        "id": "demo-conjecture",
        "title": "Demo Open Conjecture",
        "field": "math.CO",
        "tier": "frontier",
        "status": "open",
        "verification": "paper",
        "attention": "active",
        "boundary": "Open for n >= 12",
        "evidence": "Verified for all n <= 11 in arXiv:2501.00001.",
        "evidence_date": evidence_date,
        "verified_at": evidence_date,
        "source_url": "https://arxiv.org/abs/2501.00001",
        "watch_query": '"Demo Open Conjecture"',
        "aliases": "Demo.conjecture; opg-demo-conjecture",
    }
    base.update(overrides)
    return base


class FrontierMapStructureTests(unittest.TestCase):
    def test_internal_names_describe_content_without_serial_versions(self):
        serial = re.compile(r"[:_-]v\d+\b", re.I)
        external = re.compile(
            r"https?://[^\s\"'<>\[\]{}]+"
            r"|\b(?:arxiv:|hexagon:)?\d{4}\.\d{4,5}[:_-]?v\d+\b"
            r"|\bPALOMAR-\d{4}-\d{2}-\d{2}-\d+[:_-]?v\d+\b",
            re.I,
        )
        violations = [
            f"{path.name}:{line_number}: {line.strip()}"
            for path in sorted(HERE.glob("*.py"))
            for line_number, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1)
            if serial.search(external.sub("", line))
        ]
        self.assertEqual(violations, [], "Use content-based names for internal versions:\n" + "\n".join(violations))


class CuratedSchemaTests(unittest.TestCase):
    def test_watch_queries_keep_semicolons_inside_quotes(self):
        self.assertEqual(
            frontiers.parse_semicolon_tokens('"Zarankiewicz" "K_{3,3}" exact; "z(23, 24; 3, 3)"'),
            ('"Zarankiewicz" "K_{3,3}" exact', '"z(23, 24; 3, 3)"'),
        )

    def test_load_curated_problems_validates_strict_schema_and_enums(self):
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "curated.csv"
            _write_curated(
                path,
                [
                    _sample_curated_row(),
                    _sample_curated_row(
                        id="deadend-demo",
                        title="Dead-End Demo",
                        field="math.LO",
                        tier="watch",
                        status="open",
                        verification="none",
                        attention="dead_end",
                        source_url="",
                        watch_query="",
                        aliases="",
                    ),
                ],
            )
            entries = frontiers.load_curated_problems(path)
            self.assertEqual(len(entries), 2)
            self.assertEqual(entries[0].aliases, ("Demo.conjecture", "opg-demo-conjecture"))
            self.assertEqual(entries[0].verified_at, "2025-01-15")
            self.assertEqual(entries[0].to_curated_dict()["verified_at"], "2025-01-15")
            self.assertEqual(entries[1].source_url, "")

    def test_load_curated_problems_validates_verified_at_invariant(self):
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "curated.csv"
            _write_curated(
                path,
                [
                    _sample_curated_row(id="same-day", evidence_date="2025-01-15", verified_at="2025-01-15"),
                    _sample_curated_row(id="later-verified", evidence_date="2021-04-08", verified_at="2026-12-03"),
                ],
            )
            entries = frontiers.load_curated_problems(path)
            self.assertEqual(entries[0].verified_at, "2025-01-15")
            self.assertEqual(entries[1].evidence_date, "2021-04-08")
            self.assertEqual(entries[1].verified_at, "2026-12-03")
            self.assertEqual(entries[1].to_curated_dict()["verified_at"], "2026-12-03")

        invalid_cases = [
            ("verified_at before evidence_date", [_sample_curated_row(evidence_date="2026-10-20", verified_at="2026-10-19")]),
            ("malformed verified_at", [_sample_curated_row(evidence_date="2026-01-01", verified_at="2026-02-30")]),
            ("non-iso verified_at", [_sample_curated_row(evidence_date="2026-01-01", verified_at="2026/12/03")]),
            ("empty verified_at", [_sample_curated_row(evidence_date="2026-01-01", verified_at="")]),
        ]
        with TemporaryDirectory() as tmp:
            for label, rows in invalid_cases:
                with self.subTest(case=label):
                    path = Path(tmp) / "curated.csv"
                    _write_curated(path, rows)
                    with self.assertRaises(ValueError):
                        frontiers.load_curated_problems(path)

    def test_validate_problem_row_enforces_verified_at_rules(self):
        base_curated = {
            "id": "demo-curated",
            "title": "Demo Curated",
            "field": "math.CO",
            "tier": "landmark",
            "status": "open",
            "verification": "paper",
            "attention": "active",
            "origin": "curated",
            "boundary": "Open",
            "evidence": "Known bound",
            "evidence_date": "2025-05-01",
            "verified_at": "2026-12-03",
            "source_url": "https://arxiv.org/abs/2505.00001",
            "drift": "current",
            "drift_hits": "0",
            "drift_checked_at": "2026-12-03T00:00:00Z",
            "drift_note": "",
            "truth_mines_path": "",
        }
        self.assertEqual(frontiers.validate_problem_row(base_curated), [])
        self.assertTrue(frontiers.validate_problem_row({**base_curated, "verified_at": ""}))
        self.assertTrue(frontiers.validate_problem_row({**base_curated, "verified_at": "2025-04-30"}))
        self.assertTrue(frontiers.validate_problem_row({**base_curated, "verified_at": "not-a-date"}))

        base_catalog = {**base_curated, "id": "cat-1", "tier": "catalog", "evidence_date": "", "verified_at": ""}
        self.assertEqual(frontiers.validate_problem_row(base_catalog), [])
        self.assertTrue(frontiers.validate_problem_row({**base_catalog, "verified_at": "2026-02-30"}))
        self.assertTrue(
            frontiers.validate_problem_row({**base_catalog, "evidence_date": "2026-05-01", "verified_at": "2026-04-01"})
        )

    def test_load_curated_problems_rejects_duplicates_bad_enums_and_missing_url(self):
        cases = [
            ("duplicate id", [_sample_curated_row(id="dup"), _sample_curated_row(id="DUP")]),
            ("invalid field", [_sample_curated_row(field="math.GM")]),
            ("invalid tier", [_sample_curated_row(tier="catalog")]),
            ("invalid status", [_sample_curated_row(status="partially_settled")]),
            ("invalid verification", [_sample_curated_row(verification="sat_lrat")]),
            ("invalid attention", [_sample_curated_row(attention="crowded_swarm")]),
            ("invalid date", [_sample_curated_row(evidence_date="2026-02-30", verified_at="2026-12-03")]),
            ("missing url for non-dead_end", [_sample_curated_row(source_url="")]),
            ("non-https url", [_sample_curated_row(source_url="http://example.org/x")]),
        ]
        with TemporaryDirectory() as tmp:
            for label, rows in cases:
                with self.subTest(case=label):
                    path = Path(tmp) / "curated.csv"
                    _write_curated(path, rows)
                    with self.assertRaises(ValueError):
                        frontiers.load_curated_problems(path)

    def test_live_curated_csv_invariants_and_key_records(self):
        entries = frontiers.load_curated_problems(HERE / "curated.csv")
        self.assertGreaterEqual(len(entries), 195)
        by_id = {entry.id: entry for entry in entries}

        # All 6 Clay Millennium Problems tracked in curated.csv
        millennium_ids = {e.id for e in entries if e.tier == "millennium"}
        self.assertEqual(
            millennium_ids,
            {
                "riemann-hypothesis-grh",
                "p-vs-np",
                "yang-mills-mass-gap",
                "navier-stokes-3d",
                "birch-swinnerton-dyer",
                "hodge-conjecture",
            },
        )

        # Fresh hypercube C_6 Turan density reconciliation
        c6 = by_id["hypercube-c6-turan-density"]
        self.assertEqual(c6.field, "math.CO")
        self.assertEqual(c6.status, "bounded")
        self.assertEqual(c6.verification, "lean")
        self.assertEqual(c6.attention, "active")
        self.assertIn("36037459/100663296", c6.boundary)
        self.assertIn("179/500", c6.boundary)
        self.assertIn("nil-commits/hypercube-c6-turan-lean4", c6.source_url)

        # Key Truth Mines results are marked attention=ours
        for tm_id in (
            "krzyz-conjecture",
            "rado-unit-disk-covering",
            "alpern-rendezvous-line",
            "kuperberg-quadrilateral-conjecture",
            "opaque-forest-problem",
            "green-21-rado-three-variable",
            "fejes-toth-sausage",
            "pemantle-kahn-winkler-forests",
            "neighbourly-four-simplices-s4",
            "lefschetz-matrix-determinant-degree",
            "stochastic-voting-acyclicity",
            "transfer-krull-semirings",
        ):
            self.assertEqual(by_id[tm_id].attention, "ours", msg=f"{tm_id} should have attention=ours")

        # Every live entry carries verified_at >= evidence_date, distinct from publication dates where live-audited
        for entry in entries:
            self.assertGreaterEqual(entry.verified_at, entry.evidence_date)
        self.assertTrue(any(entry.verified_at > entry.evidence_date for entry in entries))

    def test_datacite_feed_checkpoints_a_completed_chunk_before_a_later_failure(self):
        target = dataclasses.replace(
            next(entry for entry in frontiers.load_curated_problems(HERE / "curated.csv")
                 if entry.id == "hadamard-conjecture"),
            evidence_date="2026-10-27",
            verified_at="2026-12-01",
            source_url="https://arxiv.org/abs/2610.27175",
        )
        now = datetime.datetime(2026, 12, 5, 2, tzinfo=datetime.timezone.utc)
        checkpoint = {}
        calls = []
        doi = "10.5281/zenodo.24761030"

        def request(url, _headers, _timeout):
            calls.append(url)
            if len(calls) == 9:
                return json.dumps({"data": [{"id": doi, "attributes": {
                    "titles": [{"title": "A Hadamard Matrix of Order 2396"}],
                    "registered": "2026-12-03T01:00:00Z",
                    "publicationYear": 2020,
                    "relatedIdentifiers": [{
                        "relationType": "IsVersionOf", "relatedIdentifier": "10.5281/zenodo.24761029",
                    }],
                }}]})
            if len(calls) >= 10:
                return venues.HttpResponse(503, "")
            return json.dumps({"data": []})

        def feed(queries, start, end):
            self.assertEqual(start, "2026-12-01T00:00:00Z")
            return venues.fetch_datacite_registered_window(queries, start, end, http_get=request)

        drift = frontiers.check_curated_drift(
            [target], run_live=True, openalex_fetcher=lambda *_: [],
            datacite_feed_fetcher=feed, datacite_feed_out=checkpoint, now=now,
        )
        self.assertEqual(checkpoint["status"], "error")
        self.assertEqual(checkpoint["covered_until"], "2026-12-03T06:00:00Z")
        self.assertEqual(drift[target.id]["drift"], "moved")
        self.assertIn(doi, drift[target.id]["drift_note"])
        self.assertTrue(drift[target.id]["drift_note"].startswith("2026-12-03"))
        recall = build.check_missed_cases(drift_rows=drift.values())
        self.assertTrue(next(case["shown"] for case in recall["cases"] if case["key"] == doi))

        def failed_feed(_queries, start, end):
            self.assertEqual(start, "2026-12-01T06:00:00Z")
            return venues.VenueFetchResult("error", "datacite", [], "page failed", complete=False)

        frontiers.check_curated_drift(
            [target], run_live=True, openalex_fetcher=lambda *_: [],
            datacite_feed_fetcher=failed_feed, datacite_covered_until=checkpoint["covered_until"],
            datacite_feed_out=checkpoint, now=now,
        )
        self.assertEqual(checkpoint["covered_until"], "2026-12-03T06:00:00Z")

    def test_drift_uses_the_oldest_venue_timestamp_and_replay_is_idempotent(self):
        target = dataclasses.replace(
            next(entry for entry in frontiers.load_curated_problems(HERE / "curated.csv")
                 if entry.id == "hadamard-conjecture"),
            evidence_date="2026-10-27",
            verified_at="2026-12-01",
            source_url="https://arxiv.org/abs/2610.27175",
        )
        now = datetime.datetime(2026, 12, 3, 16, tzinfo=datetime.timezone.utc)

        def empty_at(hour):
            return lambda *_: venues.VenueFetchResult("ok", "fixture", [],
                                                      fetched_at=f"2026-12-03T{hour}:00:00Z")

        concept_doi = "10.5281/zenodo.24761029"
        concept_url = f"https://doi.org/{concept_doi}"
        hit = {"problem_id": target.id, "venue": "zenodo_datacite", "title": "A Hadamard Matrix of Order 2396",
               "url": "https://doi.org/10.5281/zenodo.24761030", "date": "2026-12-02",
               "concept_doi": concept_doi, "extra_urls": [concept_url]}

        def openalex(*_):
            return venues.VenueFetchResult(
                "ok", "openalex", [{"title": hit["title"], "url": concept_url, "date": "2026-12-03"}],
                fetched_at="2026-12-03T12:00:00Z",
            )

        def feed(_queries, _start, end):
            return venues.VenueFetchResult(
                "ok", "datacite", [hit], fetched_at="2026-12-03T15:00:00Z", covered_until=end,
            )

        def run():
            return frontiers.check_curated_drift(
                [target], run_live=True, openalex_fetcher=openalex, arxiv_fetcher=empty_at("09"),
                hexagon_fetcher=empty_at("08"), palomar_fetcher=empty_at("11"),
                datacite_feed_fetcher=feed, datacite_covered_until="2026-12-03T00:00:00Z", now=now,
            )

        first, second = run(), run()
        self.assertEqual(first, second)
        self.assertEqual(first[target.id]["drift"], "moved")
        self.assertEqual(first[target.id]["drift_hits"], "1")
        self.assertEqual(first[target.id]["drift_checked_at"], "2026-12-03T08:00:00Z")
        self.assertIn("10.5281/zenodo.24761030", first[target.id]["drift_note"])

    def test_datacite_feed_suppresses_fanout_by_concept_even_with_different_versions(self):
        with TemporaryDirectory() as tmp:
            curated = Path(tmp) / "curated.csv"
            _write_curated(curated, [_sample_curated_row(id=key) for key in ("a", "b", "c", "d")])
            entries = frontiers.load_curated_problems(curated)

        def hit(key, version, root):
            return {"problem_id": key, "title": f"Update about {key}", "date": "2026-12-02",
                    "url": f"https://doi.org/10.5281/zenodo.{version}", "concept_doi": f"10.5281/zenodo.{root}"}

        def feed(_queries, _start, end):
            items = [hit(key, 91001 + i, 91000) for i, key in enumerate(("a", "b", "c"))]
            items.append(hit("d", 92001, 92000))
            return venues.VenueFetchResult("ok", "datacite", items, covered_until=end)

        drift = frontiers.check_curated_drift(
            entries, run_live=True, openalex_fetcher=lambda *_: [],
            datacite_feed_fetcher=feed, now=datetime.datetime(2026, 12, 3, tzinfo=datetime.timezone.utc),
        )
        self.assertEqual({key: row["drift"] for key, row in drift.items()},
                         {"a": "current", "b": "current", "c": "current", "d": "moved"})
        self.assertIn("10.5281/zenodo.92001", drift["d"]["drift_note"])

    def test_rolling_datacite_feed_keeps_a_confirmed_hit_before_the_overlap(self):
        target = dataclasses.replace(
            next(entry for entry in frontiers.load_curated_problems(HERE / "curated.csv")
                 if entry.id == "hadamard-conjecture"),
            evidence_date="2026-10-27",
            verified_at="2026-12-01",
            source_url="https://arxiv.org/abs/2610.27175",
        )
        note = frontiers.format_drift_note(
            "2026-12-02", "A Hadamard Matrix of Order 2396", "https://doi.org/10.5281/zenodo.24761030",
        )
        drift = frontiers.check_curated_drift(
            [target], run_live=True, openalex_fetcher=lambda *_: [],
            datacite_feed_fetcher=lambda _queries, _start, end: venues.VenueFetchResult(
                "ok", "datacite", [], covered_until=end,
            ),
            datacite_covered_until="2026-12-08T00:00:00Z",
            now=datetime.datetime(2026, 12, 9, tzinfo=datetime.timezone.utc),
            previous_problems=[{"id": target.id, "drift_note": note, "drift": "moved", "drift_hits": "1"}],
        )
        self.assertEqual(drift[target.id]["drift"], "moved")
        self.assertEqual(drift[target.id]["drift_note"], note)


class UnifiedProblemsAndDriftTests(unittest.TestCase):
    def test_live_drift_reads_hexagon_feed_once_and_applies_each_problems_date(self):
        with TemporaryDirectory() as tmp:
            curated = Path(tmp) / "curated.csv"
            _write_curated(curated, [
                _sample_curated_row(id="new-evidence", watch_query='"Szekeres conjecture"; "related result"'),
                _sample_curated_row(id="already-known", watch_query='"Szekeres conjecture"', evidence_date="2026-12-02"),
                _sample_curated_row(id="settled-demo", watch_query='"settled result"', status="settled"),
            ])
            entries = frontiers.load_curated_problems(curated)

        fetched_at = "2026-12-03T08:00:00Z"
        recent = venues.VenueFetchResult("ok", "fixture", [], fetched_at="2026-12-03T11:00:00Z")
        hit = {
            "venue": "hexagon", "title": "A proof of the Szekeres conjecture", "date": "2026-12-02",
            "url": "https://hexagonmath.org/abs/2612.00001",
        }
        hexagon = venues.VenueFetchResult("ok", "hexagon", [
            dict(hit, problem_id="new-evidence"), dict(hit, problem_id="already-known"),
        ], fetched_at=fetched_at)
        health = {}
        with (
            mock.patch.object(frontiers, "_venues_fetch_hexagon_drift_feed", return_value=hexagon) as feed,
            mock.patch.object(frontiers, "_venues_fetch_github_repo_drift_feed", return_value=recent),
            mock.patch.object(frontiers, "_venues_fetch_live_miners_drift_feed", return_value=recent),
            mock.patch.object(frontiers, "_venues_fetch_openalex_or_crossref_drift", return_value=recent),
            mock.patch.object(frontiers, "_venues_fetch_arxiv_drift", return_value=recent),
            mock.patch.object(frontiers, "_venues_fetch_palomar_drift_feed", return_value=recent),
            mock.patch.object(frontiers, "_venues_fetch_datacite_registered_window", return_value=recent),
            mock.patch.object(frontiers, "_venues_fetch_fc_open_prs", return_value=recent),
        ):
            now = datetime.datetime(2026, 12, 3, 12, tzinfo=datetime.timezone.utc)
            drift = frontiers.check_curated_drift(entries, run_live=True, venue_health_out=health, now=now)

        feed.assert_called_once_with([
            ("new-evidence", '"Szekeres conjecture"'), ("new-evidence", '"related result"'),
            ("already-known", '"Szekeres conjecture"'),
        ])
        self.assertEqual(drift["new-evidence"]["drift"], "moved")
        self.assertIn(hit["url"], drift["new-evidence"]["drift_note"])
        self.assertEqual(drift["already-known"]["drift"], "current")
        self.assertEqual(drift["already-known"]["drift_checked_at"], fetched_at)
        self.assertEqual(health["drift_hexagon"], {"status": "ok", "backend": "hexagon", "error": ""})
        self.assertEqual(health["drift_palomar"], {"status": "ok", "backend": "fixture", "error": ""})
        self.assertEqual(health["drift_github_repos"], {"status": "ok", "backend": "fixture", "error": ""})
        self.assertEqual(health["drift_live_miners"], {"status": "ok", "backend": "fixture", "error": ""})

        limited_feed = dataclasses.replace(hexagon, complete=False, error="Catalog limit reached")
        partial = frontiers.check_curated_drift(
            entries, run_live=True, openalex_fetcher=lambda *_: recent, hexagon_feed_fetcher=lambda _: limited_feed,
            venue_health_out=health, now=now,
        )
        self.assertEqual(partial["new-evidence"]["drift"], "moved")
        self.assertEqual(partial["already-known"]["drift"], "unchecked")
        self.assertEqual(health["drift_hexagon"]["status"], "error")

    def test_select_drift_entries_prioritizes_unchecked_then_oldest_checked(self):
        with TemporaryDirectory() as tmp:
            curated = Path(tmp) / "curated.csv"
            _write_curated(curated, [
                _sample_curated_row(id="settled-item", watch_query='"settled"', status="settled"),
                _sample_curated_row(id="no-query", watch_query=""),
                _sample_curated_row(id="checked-new", watch_query='"checked new"'),
                _sample_curated_row(id="unchecked-a", watch_query='"unchecked a"'),
                _sample_curated_row(id="checked-old", watch_query='"checked old"'),
                _sample_curated_row(id="unchecked-b", watch_query='"unchecked b"'),
            ])
            entries = frontiers.load_curated_problems(curated)

        previous = [
            {"id": "checked-new", "drift": "current", "drift_hits": "0", "drift_checked_at": "2026-12-03T00:00:00Z", "drift_note": ""},
            {"id": "checked-old", "drift": "current", "drift_hits": "0", "drift_checked_at": "2026-12-01T00:00:00Z", "drift_note": ""},
            {"id": "unchecked-b", "drift": "unchecked", "drift_hits": "0", "drift_checked_at": "", "drift_note": ""},
        ]
        self.assertEqual(
            frontiers.select_drift_entries(entries, previous, limit=None),
            {"checked-new", "unchecked-a", "checked-old", "unchecked-b"},
        )
        self.assertEqual(
            frontiers.select_drift_entries(entries, previous, limit=2),
            {"unchecked-a", "unchecked-b"},
        )
        self.assertEqual(
            frontiers.select_drift_entries(entries, previous, limit=3),
            {"unchecked-a", "unchecked-b", "checked-old"},
        )

    def test_live_drift_rotation_limits_per_phrase_queries_while_running_fast_feeds_for_all(self):
        with TemporaryDirectory() as tmp:
            curated = Path(tmp) / "curated.csv"
            _write_curated(curated, [
                _sample_curated_row(id="older-row", watch_query='"Older problem"', evidence_date="2026-11-01"),
                _sample_curated_row(id="newer-prior-moved", watch_query='"Prior moved"', evidence_date="2026-11-01"),
                _sample_curated_row(id="newer-feed-hit", watch_query='"Feed hit problem"', evidence_date="2026-11-01"),
            ])
            entries = frontiers.load_curated_problems(curated)

        previous = [
            {
                "id": "older-row",
                "drift": "current",
                "drift_hits": "0",
                "drift_checked_at": "2026-12-01T00:00:00Z",
                "drift_note": "",
            },
            {
                "id": "newer-prior-moved",
                "drift": "moved",
                "drift_hits": "1",
                "drift_checked_at": "2026-12-02T00:00:00Z",
                "drift_note": "2026-11-28: Existing external note [https://arxiv.org/abs/2611.12345]",
            },
            {
                "id": "newer-feed-hit",
                "drift": "current",
                "drift_hits": "0",
                "drift_checked_at": "2026-12-02T00:00:00Z",
                "drift_note": "",
            },
        ]

        seen_openalex: list[str] = []
        seen_palomar_ids: list[str] = []

        def fake_openalex(phrase: str, _latest_date: str):
            seen_openalex.append(phrase)
            return venues.VenueFetchResult("ok", "openalex", [], fetched_at="2026-12-03T11:00:00Z")

        def fake_palomar_feed(queries):
            seen_palomar_ids.extend(pid for pid, _ in queries)
            return venues.VenueFetchResult(
                "ok",
                "palomar",
                [
                    {
                        "venue": "palomar",
                        "problem_id": "newer-feed-hit",
                        "title": "Lean 4 proof of Feed hit problem",
                        "url": "https://palomar-registry.org/entry?id=PALOMAR-2026-12-03-000001&version=1",
                        "date": "2026-12-03",
                        "checked_at": "2026-12-03T10:30:00Z",
                    }
                ],
                fetched_at="2026-12-03T10:30:00Z",
            )

        health: dict[str, dict[str, str]] = {}
        now = datetime.datetime(2026, 12, 3, 12, tzinfo=datetime.timezone.utc)
        drift = frontiers.check_curated_drift(
            entries,
            run_live=True,
            previous_problems=previous,
            openalex_fetcher=fake_openalex,
            palomar_feed_fetcher=fake_palomar_feed,
            drift_limit=1,
            venue_health_out=health,
            now=now,
        )

        self.assertEqual(seen_openalex, ['"Older problem"'])
        self.assertEqual(seen_palomar_ids, ["older-row", "newer-prior-moved", "newer-feed-hit"])
        self.assertEqual(drift["older-row"]["drift"], "current")
        self.assertEqual(drift["older-row"]["drift_checked_at"], "2026-12-03T10:30:00Z")
        self.assertEqual(drift["newer-prior-moved"]["drift"], "moved")
        self.assertEqual(drift["newer-prior-moved"]["drift_checked_at"], "2026-12-02T00:00:00Z")
        self.assertIn("2611.12345", drift["newer-prior-moved"]["drift_note"])
        self.assertEqual(drift["newer-feed-hit"]["drift"], "moved")
        self.assertIn("PALOMAR-2026-12-03-000001", drift["newer-feed-hit"]["drift_note"])
        self.assertEqual(health["drift_palomar"], {"status": "ok", "backend": "palomar", "error": ""})

    def test_missed_drift_recall_matches_all_dois_in_the_note_and_ignores_curated_sources(self):
        with TemporaryDirectory() as tmp:
            missed_path = Path(tmp) / "missed-cases.csv"
            missed_path.write_text(
                "event,date,layer,key\nFirst,2026-12-01,drift,10.5281/zenodo.24761029\n"
                "Second,2026-12-02,drift,10.5281/zenodo.24761030\n"
                "Curated only,2026-12-03,drift,10.5281/zenodo.24761031\n",
                encoding="utf-8",
            )
            recall = build.check_missed_cases(missed_path=missed_path, drift_rows=[{
                "drift_note": "registered deposit https://doi.org/10.5281/zenodo.24761030 "
                              "(concept https://doi.org/10.5281/zenodo.24761029)",
                "source_url": "https://doi.org/10.5281/zenodo.24761031",
            }])
        self.assertEqual(recall["caught"], 2)
        self.assertEqual([case["shown"] for case in recall["cases"]], [True, True, False])

    def test_assemble_problems_deduplicates_aliases_and_joins_provenance(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "TruthMines" / "Demo").mkdir(parents=True)
            path = root / "curated.csv"
            _write_curated(
                path,
                [
                    _sample_curated_row(
                        id="hadamard-conjecture",
                        title="Hadamard Conjecture",
                        field="math.CO",
                        tier="landmark",
                        status="bounded",
                        verification="certificate",
                        attention="active",
                        aliases="Hadamard.HadamardConjecture; mo-85201",
                    )
                ],
            )
            curated = frontiers.load_curated_problems(path)
            fc_targets = [
                {
                    "declaration": "Hadamard.HadamardConjecture",
                    "area": "Combinatorics",
                    "path": "FormalConjectures/Hadamard.lean",
                    "open_pull_requests": 1,
                    "open_issues": 0,
                    "oma_override": "",
                },
                {
                    "declaration": "Other.OpenDecl",
                    "area": "Kourovka",
                    "path": "FormalConjectures/Kourovka/1.lean",
                    "open_pull_requests": 0,
                    "open_issues": 0,
                    "oma_override": "",
                },
            ]
            ext_targets = [
                {
                    "id": "mo-85201",
                    "collection": "MathOverflow (not formalized)",
                    "title": "Hadamard matrix orders",
                    "area": "Combinatorics",
                    "url": "https://mathoverflow.net/questions/85201",
                    "oma_override": "",
                    "source_registry": "lefttosolve2/open-math-agents",
                },
                {
                    "id": "erdos-999",
                    "collection": "Erdős Problems (not formalized)",
                    "title": "Sample Erdos Problem",
                    "area": "Number Theory",
                    "url": "https://www.erdosproblems.com/999",
                    "oma_override": "solved",
                    "source_registry": "lefttosolve2/open-math-agents",
                },
            ]
            tm_questions = [
                {
                    "question": "TruthMines.Demo.MyTheorem",
                    "statement": "Every demo holds",
                    "in_library": "Proved",
                    "keys": ["demo"],
                    "path": "TruthMines/Demo/Basic.lean",
                }
            ]

            rows = build.assemble_problems(
                curated_entries=curated,
                truth_mines_questions=tm_questions,
                fc_targets=fc_targets,
                external_targets=ext_targets,
                root=root,
            )
            by_id = {r["id"]: r for r in rows}

            # Matching FC and MO aliases merged cleanly into the single curated row
            self.assertNotIn("Hadamard.HadamardConjecture", by_id)
            self.assertNotIn("mo-85201", by_id)
            self.assertEqual(len(rows), 4)
            self.assertEqual(
                by_id["hadamard-conjecture"]["origin"],
                "curated; formal_conjectures; mathoverflow; oma",
            )
            self.assertEqual(by_id["erdos-999"]["status"], "settled")
            self.assertEqual(by_id["erdos-999"]["origin"], "erdos; oma")
            self.assertEqual(by_id["TruthMines.Demo.MyTheorem"]["truth_mines_path"], "TruthMines/Demo/Basic.lean")
            self.assertEqual(by_id["TruthMines.Demo.MyTheorem"]["status"], "settled")

    def test_drift_detection_filters_self_hits_skips_settled_and_resets_when_curated_advances(self):
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "curated.csv"
            _write_curated(
                path,
                [
                    _sample_curated_row(
                        id="open-front",
                        evidence_date="2025-06-01",
                        source_url="https://arxiv.org/abs/2506.00001",
                    ),
                    _sample_curated_row(
                        id="settled-front",
                        status="settled",
                        evidence_date="2026-09-01",
                        source_url="https://arxiv.org/abs/2609.00001",
                    ),
                ],
            )
            entries = frontiers.load_curated_problems(path)
            calls = []

            def fake_openalex(query, latest_date):
                calls.append((query, latest_date))
                return [
                    # Self-hit by arXiv ID must be ignored
                    frontiers.DriftHit("openalex", "Same paper", "https://arxiv.org/abs/2506.00001v2", "2026-01-01"),
                    # Older hit must be ignored
                    frontiers.DriftHit("openalex", "Old paper", "https://arxiv.org/abs/2501.00002", "2025-01-02"),
                    # Strictly newer distinct hit must surface
                    frontiers.DriftHit("openalex", "New Breakthrough", "https://arxiv.org/abs/2610.12345", "2026-10-15"),
                ]

            def fake_empty(_q, _d):
                return []

            now = datetime.datetime(2026, 12, 2, 12, 0, tzinfo=datetime.timezone.utc)
            drift = frontiers.check_curated_drift(
                entries,
                run_live=True,
                openalex_fetcher=fake_openalex,
                arxiv_fetcher=fake_empty,
                zenodo_fetcher=fake_empty,
                hexagon_fetcher=fake_empty,
                now=now,
            )

            # Settled entry skipped external queries completely
            self.assertEqual(len(calls), 1)
            self.assertEqual(drift["settled-front"]["drift"], "current")
            self.assertEqual(drift["settled-front"]["drift_hits"], "0")
            self.assertEqual(drift["settled-front"]["drift_checked_at"], "2026-12-02T12:00:00Z")

            self.assertEqual(drift["open-front"]["drift"], "moved")
            self.assertEqual(drift["open-front"]["drift_hits"], "1")
            hit_date, hit_title, hit_url = frontiers.parse_drift_note(drift["open-front"]["drift_note"])
            self.assertEqual((hit_date, hit_title, hit_url), ("2026-10-15", "New Breakthrough", "https://arxiv.org/abs/2610.12345"))

            # Advancing evidence_date past drift_date resets stale drift to unchecked offline
            _write_curated(
                path,
                [
                    _sample_curated_row(
                        id="open-front",
                        evidence_date="2026-10-20",
                        source_url="https://arxiv.org/abs/2610.12345",
                    ),
                ],
            )
            updated_entries = frontiers.load_curated_problems(path)
            prior_rows = [{"id": "open-front", **drift["open-front"]}]
            reset = frontiers.check_curated_drift(updated_entries, run_live=False, previous_problems=prior_rows, now=now)
            self.assertEqual(reset["open-front"]["drift"], "unchecked")
            self.assertEqual(reset["open-front"]["drift_hits"], "0")
            self.assertEqual(reset["open-front"]["drift_note"], "")

    def test_parse_openalex_and_arxiv_atom_parsers(self):
        oa_hits = frontiers.parse_openalex_works(
            {
                "results": [
                    {
                        "id": "https://openalex.org/W1",
                        "display_name": "A New Bound",
                        "doi": "https://doi.org/10.1234/demo",
                        "publication_date": "2026-11-10",
                        "primary_location": {"landing_page_url": "https://example.org/p"},
                        "ids": {"arxiv": "https://arxiv.org/abs/2611.00123"},
                    }
                ]
            }
        )
        self.assertEqual(len(oa_hits), 1)
        self.assertEqual(oa_hits[0].title, "A New Bound")
        self.assertEqual(oa_hits[0].date, "2026-11-10")

        atom_hits = frontiers.parse_arxiv_atom(
            """<?xml version="1.0" encoding="UTF-8"?>
            <feed xmlns="http://www.w3.org/2005/Atom">
              <entry>
                <id>http://arxiv.org/abs/2611.98765v2</id>
                <published>2026-11-18T10:00:00Z</published>
                <title>Improved Constant</title>
              </entry>
            </feed>"""
        )
        self.assertEqual(len(atom_hits), 1)
        self.assertEqual(atom_hits[0].url, "https://arxiv.org/abs/2611.98765")
        self.assertEqual(atom_hits[0].date, "2026-11-18")

    def test_drift_suppresses_cross_problem_fanout_live_and_offline_while_keeping_two_non_millennium(self):
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "curated.csv"
            _write_curated(
                path,
                [
                    _sample_curated_row(id="mill-a", tier="millennium", watch_query='"Mill A"'),
                    _sample_curated_row(id="mill-b", tier="millennium", watch_query='"Mill B"'),
                    _sample_curated_row(id="front-1", tier="frontier", watch_query='"Front 1"'),
                    _sample_curated_row(id="front-2", tier="frontier", watch_query='"Front 2"'),
                    _sample_curated_row(id="front-3", tier="landmark", watch_query='"Front 3"'),
                    _sample_curated_row(id="pair-a", tier="landmark", watch_query='"Pair A"'),
                    _sample_curated_row(id="pair-b", tier="frontier", watch_query='"Pair B"'),
                ],
            )
            entries = frontiers.load_curated_problems(path)
            now = datetime.datetime(2026, 12, 3, 0, 0, tzinfo=datetime.timezone.utc)

            mill_crank = frontiers.DriftHit("zenodo", "Bland Unified Notes", "https://doi.org/10.5281/zenodo.11111111", "2026-12-02")
            triple_crank = frontiers.DriftHit("zenodo", "Broad Manifesto", "https://doi.org/10.5281/zenodo.22222222", "2026-12-02")
            legit_pair = frontiers.DriftHit("arxiv", "Connected Extremal Graphs", "https://arxiv.org/abs/2612.00123", "2026-12-01")

            def fake_zenodo(query, _latest):
                if query in ('"Mill A"', '"Mill B"'):
                    return [mill_crank]
                if query in ('"Front 1"', '"Front 2"', '"Front 3"'):
                    return [triple_crank]
                if query in ('"Pair A"', '"Pair B"'):
                    return [legit_pair]
                return []

            live = frontiers.check_curated_drift(entries, run_live=True, zenodo_fetcher=fake_zenodo, now=now)
            # 2 distinct millennium problems sharing one URL -> suppressed across both
            self.assertEqual(live["mill-a"]["drift"], "current")
            self.assertEqual(live["mill-b"]["drift"], "current")
            # 3 distinct non-millennium problems sharing one URL -> suppressed across all 3
            for pid in ("front-1", "front-2", "front-3"):
                self.assertEqual(live[pid]["drift"], "current")
                self.assertEqual(live[pid]["drift_hits"], "0")
                self.assertEqual(live[pid]["drift_note"], "")
            # 2 non-millennium problems sharing a real paper -> preserved
            for pid in ("pair-a", "pair-b"):
                self.assertEqual(live[pid]["drift"], "moved")
                self.assertEqual(live[pid]["drift_hits"], "1")
                self.assertIn("2612.00123", live[pid]["drift_note"])

            # Offline eviction on stale previous_problems carrying fan-out crank notes
            prior_rows = [
                {
                    "id": pid,
                    "drift": "moved",
                    "drift_hits": "5",
                    "drift_checked_at": "2026-12-02T12:00:00Z",
                    "drift_note": frontiers.format_drift_note("2026-12-02", "Bland Unified Notes", "https://doi.org/10.5281/zenodo.11111111"),
                }
                for pid in ("mill-a", "mill-b")
            ] + [
                {
                    "id": pid,
                    "drift": "moved",
                    "drift_hits": "4",
                    "drift_checked_at": "2026-12-02T12:00:00Z",
                    "drift_note": frontiers.format_drift_note("2026-12-02", "Broad Manifesto", "https://doi.org/10.5281/zenodo.22222222"),
                }
                for pid in ("front-1", "front-2", "front-3")
            ] + [
                {
                    "id": pid,
                    "drift": "moved",
                    "drift_hits": "2",
                    "drift_checked_at": "2026-12-02T12:00:00Z",
                    "drift_note": frontiers.format_drift_note("2026-12-01", "Connected Extremal Graphs", "https://arxiv.org/abs/2612.00123"),
                }
                for pid in ("pair-a", "pair-b")
            ]
            offline = frontiers.check_curated_drift(entries, run_live=False, previous_problems=prior_rows, now=now)
            for pid in ("mill-a", "mill-b", "front-1", "front-2", "front-3"):
                self.assertEqual(
                    offline[pid],
                    {"drift": "unchecked", "drift_hits": "0", "drift_checked_at": "", "drift_note": ""},
                )
            for pid in ("pair-a", "pair-b"):
                self.assertEqual(offline[pid]["drift"], "moved")
                self.assertEqual(offline[pid]["drift_hits"], "2")

    def test_drift_filters_omnibus_crank_titles_and_self_repo_hits_preserving_real_papers(self):
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "curated.csv"
            _write_curated(
                path,
                [
                    _sample_curated_row(id="riemann-hypothesis-grh", tier="millennium", watch_query='"Riemann hypothesis" "Lean 4"'),
                    _sample_curated_row(id="navier-stokes-3d", tier="millennium", watch_query='"Navier-Stokes" blowup'),
                    _sample_curated_row(id="krzyz-conjecture", tier="frontier", watch_query='"Krzyz conjecture"'),
                ],
            )
            entries = frontiers.load_curated_problems(path)
            now = datetime.datetime(2026, 12, 3, 0, 0, tzinfo=datetime.timezone.utc)

            crank_note = frontiers.format_drift_note(
                "2026-12-02",
                "The Millennium Prize Problems: Definitive Solutions Using the Hamzah Equation, Formally Verified in Lean 4 with Zero sorry Statements. (2).",
                "https://doi.org/10.5281/zenodo.24747344",
            )
            ns_note = frontiers.format_drift_note(
                "2026-11-30",
                "A Simplified Proof of Finite-time Blowup of Navier-Stokes with Smooth Forcing",
                "https://arxiv.org/abs/2611.41379",
            )
            self_note = frontiers.format_drift_note(
                "2026-12-02",
                "Truth Mines Lean 4 Archive",
                "https://doi.org/10.5281/zenodo.24754230",
            )

            def fake_live(query, _latest):
                if "Riemann" in query:
                    return [
                        frontiers.DriftHit(
                            "zenodo",
                            "The Millennium Prize Problems: Definitive Solutions Using the Hamzah Equation, Formally Verified in Lean 4 with Zero sorry Statements. (2).",
                            "https://doi.org/10.5281/zenodo.24747344",
                            "2026-12-02",
                        )
                    ]
                if "Navier-Stokes" in query:
                    return [
                        frontiers.DriftHit(
                            "arxiv",
                            "A Simplified Proof of Finite-time Blowup of Navier-Stokes with Smooth Forcing",
                            "https://arxiv.org/abs/2611.41379",
                            "2026-11-30",
                        )
                    ]
                return [
                    frontiers.DriftHit(
                        "github",
                        "Truth Mines Krzyz",
                        "https://github.com/tomato414941/truth-mines/blob/main/TruthMines/Krzyz.lean",
                        "2026-12-02",
                    ),
                    frontiers.DriftHit(
                        "zenodo",
                        "Truth Mines Zenodo Archive",
                        "https://doi.org/10.5281/zenodo.24754230",
                        "2026-12-02",
                    ),
                ]

            live = frontiers.check_curated_drift(entries, run_live=True, zenodo_fetcher=fake_live, now=now)
            self.assertEqual(live["riemann-hypothesis-grh"]["drift"], "current")
            self.assertEqual(live["krzyz-conjecture"]["drift"], "current")
            self.assertEqual(live["navier-stokes-3d"]["drift"], "moved")
            self.assertIn("2611.41379", live["navier-stokes-3d"]["drift_note"])

            prior_rows = [
                {"id": "riemann-hypothesis-grh", "drift": "moved", "drift_hits": "19", "drift_checked_at": "2026-12-02T12:00:00Z", "drift_note": crank_note},
                {"id": "navier-stokes-3d", "drift": "moved", "drift_hits": "2", "drift_checked_at": "2026-12-02T12:00:00Z", "drift_note": ns_note},
                {"id": "krzyz-conjecture", "drift": "moved", "drift_hits": "1", "drift_checked_at": "2026-12-02T12:00:00Z", "drift_note": self_note},
            ]
            offline = frontiers.check_curated_drift(entries, run_live=False, previous_problems=prior_rows, now=now)
            self.assertEqual(
                offline["riemann-hypothesis-grh"],
                {"drift": "unchecked", "drift_hits": "0", "drift_checked_at": "", "drift_note": ""},
            )
            self.assertEqual(
                offline["krzyz-conjecture"],
                {"drift": "unchecked", "drift_hits": "0", "drift_checked_at": "", "drift_note": ""},
            )
            self.assertEqual(offline["navier-stokes-3d"]["drift"], "moved")
            self.assertEqual(offline["navier-stokes-3d"]["drift_hits"], "2")
            self.assertEqual(offline["navier-stokes-3d"]["drift_note"], ns_note)

            self.assertTrue(frontiers.is_self_repo_url("https://github.com/tomato414941/truth-mines/releases/tag/v1"))
            self.assertTrue(frontiers.is_self_repo_url("https://doi.org/10.5281/zenodo.24754230"))
            self.assertFalse(frontiers.is_self_repo_url("https://doi.org/10.5281/zenodo.247542301"))
            self.assertFalse(frontiers.is_self_repo_url("https://github.com/other/repo"))

    def test_drift_filters_mismatched_erdos_problem_numbers_live_and_offline(self):
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "curated.csv"
            _write_curated(
                path,
                [
                    _sample_curated_row(
                        id="erdos-530-sidon-subset",
                        title="Erdos Problem #530 (Largest Sidon Subset of an Arbitrary N-Set)",
                        field="math.CO",
                        tier="frontier",
                        status="open",
                        evidence_date="2026-11-25",
                        source_url="https://doi.org/10.5281/zenodo.24528338",
                        watch_query='"Erdos Problem 530" Sidon',
                        aliases="erdos-530",
                    ),
                ],
            )
            entries = frontiers.load_curated_problems(path)
            now = datetime.datetime(2026, 12, 3, 12, 0, tzinfo=datetime.timezone.utc)
            wrong_num_note = (
                "2026-11-26: A short proof that f(18)=11, f(20)=12 and f(22)=13 in "
                "Erdős Problem #757 [https://doi.org/10.5281/zenodo.24571312]"
            )

            def fake_live_wrong_only(_query, _since):
                return [
                    frontiers.DriftHit(
                        "zenodo",
                        "A short proof that f(18)=11, f(20)=12 and f(22)=13 in Erdős Problem #757",
                        "https://doi.org/10.5281/zenodo.24571312",
                        "2026-11-26",
                    ),
                    frontiers.DriftHit(
                        "zenodo",
                        "Notes on Erdős #757 and #758",
                        "https://doi.org/10.5281/zenodo.99999999",
                        "2026-11-27",
                    ),
                ]

            live_filtered = frontiers.check_curated_drift(
                entries, run_live=True, zenodo_fetcher=fake_live_wrong_only, now=now
            )
            self.assertEqual(live_filtered["erdos-530-sidon-subset"]["drift"], "current")
            self.assertEqual(live_filtered["erdos-530-sidon-subset"]["drift_hits"], "0")

            def fake_live_matching(_query, _since):
                return [
                    frontiers.DriftHit(
                        "zenodo",
                        "A short proof in Erdős Problem #757",
                        "https://doi.org/10.5281/zenodo.24571312",
                        "2026-11-26",
                    ),
                    frontiers.DriftHit(
                        "zenodo",
                        "Disproof of Erdős Problem #530 Part (ii)",
                        "https://doi.org/10.5281/zenodo.88888888",
                        "2026-12-01",
                    ),
                    frontiers.DriftHit(
                        "arxiv",
                        "Largest Sidon subsets in arbitrary real sets",
                        "https://arxiv.org/abs/2612.00001",
                        "2026-11-29",
                    ),
                ]

            live_kept = frontiers.check_curated_drift(
                entries, run_live=True, zenodo_fetcher=fake_live_matching, now=now
            )
            self.assertEqual(live_kept["erdos-530-sidon-subset"]["drift"], "moved")
            self.assertEqual(live_kept["erdos-530-sidon-subset"]["drift_hits"], "2")
            self.assertIn("530", live_kept["erdos-530-sidon-subset"]["drift_note"])

            prior_rows = [
                {
                    "id": "erdos-530-sidon-subset",
                    "drift": "moved",
                    "drift_hits": "2",
                    "drift_checked_at": "2026-12-02T14:37:35Z",
                    "drift_note": wrong_num_note,
                }
            ]
            offline = frontiers.check_curated_drift(
                entries, run_live=False, previous_problems=prior_rows, now=now
            )
            self.assertEqual(
                offline["erdos-530-sidon-subset"],
                {"drift": "unchecked", "drift_hits": "0", "drift_checked_at": "", "drift_note": ""},
            )

    def test_drift_matches_open_formal_conjectures_prs_by_erdos_number_and_lean_stem(self):
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "curated.csv"
            _write_curated(
                path,
                [
                    _sample_curated_row(
                        id="erdos-530-sidon-subset",
                        title="Erdos Problem #530 (Largest Sidon Subset)",
                        field="math.CO",
                        tier="frontier",
                        status="open",
                        evidence_date="2026-11-25",
                        source_url="https://doi.org/10.5281/zenodo.24528338",
                        watch_query='"Erdos Problem 530" Sidon',
                        aliases="erdos-530",
                    ),
                    _sample_curated_row(
                        id="borsuk-conjecture-low-dimension",
                        title="Borsuk's conjecture in low dimension",
                        field="math.MG",
                        tier="landmark",
                        status="bounded",
                        evidence_date="2026-11-12",
                        source_url="https://arxiv.org/abs/2611.17375",
                        watch_query='"Borsuk" counterexample',
                        aliases="Borsuk.borsuk_conjecture.four",
                    ),
                ],
            )
            entries = frontiers.load_curated_problems(path)
            now = datetime.datetime(2026, 12, 3, 12, 0, tzinfo=datetime.timezone.utc)
            health: dict[str, dict[str, str]] = {}

            def fake_prs():
                return venues.VenueFetchResult(
                    status="ok",
                    backend="github_graphql",
                    items=[
                        {
                            "number": 8984,
                            "title": "feat(ErdosProblems/530): formalize Erdős Problem 530 and link disproof of Part ii",
                            "url": "https://github.com/google-deepmind/formal-conjectures/pull/8984",
                            "date": "2026-12-02",
                            "paths": ["FormalConjectures/ErdosProblems/530.lean"],
                        },
                        {
                            "number": 9060,
                            "title": "feat(Wikipedia/BorsukConjecture): add optimization constant 28a",
                            "url": "https://github.com/google-deepmind/formal-conjectures/pull/9060",
                            "date": "2026-12-02",
                            "paths": ["FormalConjectures/Wikipedia/BorsukConjecture.lean"],
                        },
                        {
                            "number": 9001,
                            "title": "feat(ErdosProblems/757): unrelated problem",
                            "url": "https://github.com/google-deepmind/formal-conjectures/pull/9001",
                            "date": "2026-12-02",
                            "paths": ["FormalConjectures/ErdosProblems/757.lean"],
                        },
                    ],
                )

            drift = frontiers.check_curated_drift(
                entries,
                run_live=True,
                fc_prs_fetcher=fake_prs,
                venue_health_out=health,
                now=now,
            )
            self.assertEqual(health["drift_fc_prs"]["status"], "ok")
            self.assertEqual(drift["erdos-530-sidon-subset"]["drift"], "moved")
            self.assertIn("pull/8984", drift["erdos-530-sidon-subset"]["drift_note"])
            self.assertEqual(drift["borsuk-conjecture-low-dimension"]["drift"], "moved")
            self.assertIn("pull/9060", drift["borsuk-conjecture-low-dimension"]["drift_note"])

    def test_live_drift_github_repo_feed_respects_evidence_date_records_health_and_suppresses_fanout(self):
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "curated.csv"
            _write_curated(
                path,
                [
                    _sample_curated_row(
                        id="fresh-match",
                        evidence_date="2026-11-10",
                        watch_query='"Hypercube Turan"',
                    ),
                    _sample_curated_row(
                        id="stale-match",
                        evidence_date="2026-12-02",
                        watch_query='"Hypercube Turan"',
                    ),
                    _sample_curated_row(
                        id="fanout-one",
                        evidence_date="2026-01-01",
                        watch_query='"Alpha Fanout"',
                    ),
                    _sample_curated_row(
                        id="fanout-two",
                        evidence_date="2026-01-01",
                        watch_query='"Beta Fanout"',
                    ),
                    _sample_curated_row(
                        id="fanout-three",
                        evidence_date="2026-01-01",
                        watch_query='"Gamma Fanout"',
                    ),
                    _sample_curated_row(
                        id="settled-skip",
                        status="settled",
                        evidence_date="2026-01-01",
                        watch_query='"Settled Topic"',
                    ),
                ],
            )
            entries = frontiers.load_curated_problems(path)

        now = datetime.datetime(2026, 12, 4, 12, 0, tzinfo=datetime.timezone.utc)
        received_queries: list[list[tuple[str, str]]] = []
        search_payload = {
            "total_count": 2,
            "items": [
                {
                    "full_name": "alice/hypercube-turan-lean4",
                    "name": "hypercube-turan-lean4",
                    "html_url": "https://github.com/alice/hypercube-turan-lean4",
                    "description": "Improved hypercube Turan density bound in Lean 4",
                    "topics": ["lean4", "combinatorics"],
                    "pushed_at": "2026-12-01T15:00:00Z",
                    "stargazers_count": 11,
                    "fork": False,
                    "archived": False,
                },
                {
                    "full_name": "spammer/all-conjectures-mega-repo",
                    "name": "all-conjectures-mega-repo",
                    "html_url": "https://github.com/spammer/all-conjectures-mega-repo",
                    "description": "Claims Alpha Fanout, Beta Fanout, and Gamma Fanout together",
                    "topics": ["lean4"],
                    "pushed_at": "2026-12-02T15:00:00Z",
                    "stargazers_count": 0,
                    "fork": False,
                    "archived": False,
                },
            ],
        }

        def repo_feed(queries):
            received_queries.append(list(queries))
            return venues.fetch_github_repo_drift_feed(
                queries,
                since_date="2026-11-05",
                search_queries=("topic:lean4",),
                http_get=lambda *_args: venues.HttpResponse(200, json.dumps(search_payload)),
                max_pages=1,
            )

        health: dict[str, dict[str, str]] = {}
        drift = frontiers.check_curated_drift(
            entries,
            run_live=True,
            github_repo_feed_fetcher=repo_feed,
            venue_health_out=health,
            now=now,
        )
        self.assertEqual(len(received_queries), 1)
        self.assertNotIn("settled-skip", {pid for pid, _ in received_queries[0]})
        self.assertEqual(health["drift_github_repos"], {"status": "ok", "backend": "github_search", "error": ""})
        self.assertEqual(drift["fresh-match"]["drift"], "moved")
        self.assertEqual(drift["fresh-match"]["drift_hits"], "1")
        self.assertIn("https://github.com/alice/hypercube-turan-lean4", drift["fresh-match"]["drift_note"])
        self.assertTrue(drift["fresh-match"]["drift_checked_at"])
        self.assertEqual(drift["stale-match"]["drift"], "current")
        self.assertEqual(drift["stale-match"]["drift_hits"], "0")
        for pid in ("fanout-one", "fanout-two", "fanout-three"):
            self.assertEqual(drift[pid]["drift"], "current")
            self.assertEqual(drift[pid]["drift_hits"], "0")
            self.assertEqual(drift[pid]["drift_note"], "")

        degraded_health: dict[str, dict[str, str]] = {}
        degraded_result = venues.VenueFetchResult(
            status="rate_limited",
            backend="github_search",
            items=[
                {
                    "problem_id": "fresh-match",
                    "venue": "github_repo",
                    "title": "alice/hypercube-turan-lean4: Improved hypercube Turan density bound in Lean 4",
                    "url": "https://github.com/alice/hypercube-turan-lean4",
                    "date": "2026-12-01",
                    "checked_at": "2026-12-04T11:00:00Z",
                }
            ],
            error="GitHub repo drift fetch error: GitHub HTTP 429",
            fetched_at="2026-12-04T11:00:00Z",
            complete=False,
        )
        prior_rows = [
            {
                "id": "fanout-one",
                "drift": "moved",
                "drift_hits": "1",
                "drift_checked_at": "2026-12-02T00:00:00Z",
                "drift_note": "2026-11-28: Prior paper [https://arxiv.org/abs/2611.99991]",
            }
        ]
        degraded = frontiers.check_curated_drift(
            entries,
            run_live=True,
            previous_problems=prior_rows,
            github_repo_feed_fetcher=lambda _queries: degraded_result,
            venue_health_out=degraded_health,
            now=now,
        )
        self.assertEqual(degraded_health["drift_github_repos"]["status"], "rate_limited")
        self.assertEqual(degraded["fresh-match"]["drift"], "moved")
        self.assertEqual(degraded["stale-match"]["drift"], "unchecked")
        self.assertEqual(degraded["fanout-one"]["drift"], "moved")
        self.assertIn("2611.99991", degraded["fanout-one"]["drift_note"])

    def test_live_drift_live_miners_feed_respects_evidence_date_records_health_and_suppresses_fanout(self):
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "curated.csv"
            _write_curated(
                path,
                [
                    _sample_curated_row(
                        id="fresh-claim",
                        evidence_date="2026-11-24",
                        watch_query='"VP versus VNP"',
                    ),
                    _sample_curated_row(
                        id="stale-claim",
                        evidence_date="2026-12-03",
                        watch_query='"VP versus VNP"',
                    ),
                    _sample_curated_row(
                        id="fanout-a",
                        evidence_date="2026-01-01",
                        watch_query='"Alpha Fanout"',
                    ),
                    _sample_curated_row(
                        id="fanout-b",
                        evidence_date="2026-01-01",
                        watch_query='"Beta Fanout"',
                    ),
                    _sample_curated_row(
                        id="fanout-c",
                        evidence_date="2026-01-01",
                        watch_query='"Gamma Fanout"',
                    ),
                    _sample_curated_row(
                        id="settled-skip",
                        status="settled",
                        evidence_date="2026-01-01",
                        watch_query='"Settled Topic"',
                    ),
                ],
            )
            entries = frontiers.load_curated_problems(path)

        now = datetime.datetime(2026, 12, 6, 1, 0, tzinfo=datetime.timezone.utc)
        received_queries: list[list[tuple[str, str]]] = []
        status_md = (
            "| Problem | Solved? | Status | Checked |\n"
            "|---|---|---|---|\n"
            "| [VP versus VNP](https://isitsolved.com/vp-vs-vnp) | CLAIMED | claimed | 2026-12-02 |\n"
        )
        miner_md = (
            "| # | Target | Conjecture |\n"
            "|---|---|---|\n"
            "| 1 | [`mega`](targets/mega/README.md) | Omnibus Alpha Fanout, Beta Fanout, and Gamma Fanout (2026-12-04) |\n"
        )

        def fake_http(url, _headers, _timeout):
            if url == venues.ISITSOLVED_STATUS_URL:
                return venues.HttpResponse(200, status_md)
            return venues.HttpResponse(200, miner_md)

        def miners_feed(queries):
            received_queries.append(list(queries))
            return venues.fetch_live_miners_drift_feed(
                queries,
                http_get=fake_http,
                watched_repos=(("spammer/mega-miner", "README.md"),),
            )

        health: dict[str, dict[str, str]] = {}
        drift = frontiers.check_curated_drift(
            entries,
            run_live=True,
            live_miners_feed_fetcher=miners_feed,
            venue_health_out=health,
            now=now,
        )
        self.assertEqual(len(received_queries), 1)
        self.assertNotIn("settled-skip", {pid for pid, _ in received_queries[0]})
        self.assertEqual(health["drift_live_miners"], {"status": "ok", "backend": "live_miners", "error": ""})
        self.assertEqual(drift["fresh-claim"]["drift"], "moved")
        self.assertEqual(drift["fresh-claim"]["drift_hits"], "1")
        self.assertIn("https://isitsolved.com/vp-vs-vnp", drift["fresh-claim"]["drift_note"])
        self.assertEqual(drift["stale-claim"]["drift"], "current")
        self.assertEqual(drift["stale-claim"]["drift_hits"], "0")
        for pid in ("fanout-a", "fanout-b", "fanout-c"):
            self.assertEqual(drift[pid]["drift"], "current")
            self.assertEqual(drift[pid]["drift_hits"], "0")

        degraded_health: dict[str, dict[str, str]] = {}
        degraded_result = venues.VenueFetchResult(
            status="error",
            backend="live_miners",
            items=[
                {
                    "problem_id": "fresh-claim",
                    "venue": "live_miners",
                    "title": "isitsolved (claimed): VP versus VNP",
                    "url": "https://isitsolved.com/vp-vs-vnp",
                    "date": "2026-12-02",
                    "checked_at": "2026-12-06T00:50:00Z",
                }
            ],
            error="openai/math/README.md HTTP 503",
            fetched_at="2026-12-06T00:50:00Z",
            complete=False,
        )
        prior_rows = [
            {
                "id": "fanout-a",
                "drift": "moved",
                "drift_hits": "1",
                "drift_checked_at": "2026-12-02T00:00:00Z",
                "drift_note": "2026-11-28: Prior paper [https://arxiv.org/abs/2611.99991]",
            }
        ]
        degraded = frontiers.check_curated_drift(
            entries,
            run_live=True,
            previous_problems=prior_rows,
            live_miners_feed_fetcher=lambda _queries: degraded_result,
            venue_health_out=degraded_health,
            now=now,
        )
        self.assertEqual(degraded_health["drift_live_miners"]["status"], "error")
        self.assertEqual(degraded["fresh-claim"]["drift"], "moved")
        self.assertEqual(degraded["stale-claim"]["drift"], "unchecked")
        self.assertEqual(degraded["fanout-a"]["drift"], "moved")
        self.assertIn("2611.99991", degraded["fanout-a"]["drift_note"])

    def test_drift_palomar_venue_self_dedupe_and_accented_local_mentions(self):
        with TemporaryDirectory() as tmp:
            curated = Path(tmp) / "curated.csv"
            _write_curated(
                curated,
                [
                    _sample_curated_row(
                        id="polya-eigenvalue-conjecture",
                        title="Pólya Eigenvalue Conjecture",
                        field="math.SP",
                        evidence_date="2026-09-24",
                        source_url="https://arxiv.org/abs/2607.29305",
                        watch_query='"Polya inequality" Dirichlet; "Polya\'s conjecture"',
                    ),
                    _sample_curated_row(
                        id="already-cited-palomar",
                        title="Already Cited Palomar Theorem",
                        field="math.CO",
                        evidence_date="2026-11-26",
                        source_url="https://palomar-registry.org/entry?id=PALOMAR-2026-11-26-000048",
                        watch_query='"Already Cited"',
                    ),
                ],
            )
            entries = frontiers.load_curated_problems(curated)
            now = datetime.datetime(2026, 12, 3, 12, 0, tzinfo=datetime.timezone.utc)
            health: dict[str, dict[str, str]] = {}

            def fake_palomar(query, _since):
                if "Polya" in query:
                    return venues.VenueFetchResult(
                        status="ok",
                        backend="palomar",
                        items=[
                            {
                                "venue": "palomar",
                                "title": "Strict Dirichlet Pólya inequality on simply connected planar domains",
                                "url": "https://palomar-registry.org/entry?id=PALOMAR-2026-10-09-000003&version=1",
                                "date": "2026-10-09",
                                "extra_urls": [
                                    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-09-000003",
                                ],
                            }
                        ],
                    )
                return venues.VenueFetchResult(
                    status="ok",
                    backend="palomar",
                    items=[
                        {
                            "venue": "palomar",
                            "title": "Already Cited Palomar Theorem",
                            "url": "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-26-000048",
                            "date": "2026-11-27",
                            "extra_urls": [],
                        }
                    ],
                )

            live = frontiers.check_curated_drift(
                entries,
                run_live=True,
                palomar_fetcher=fake_palomar,
                venue_health_out=health,
                now=now,
            )
            self.assertEqual(health["drift_palomar"]["status"], "ok")
            self.assertEqual(live["polya-eigenvalue-conjecture"]["drift"], "moved")
            self.assertIn("PALOMAR-2026-10-09-000003", live["polya-eigenvalue-conjecture"]["drift_note"])
            self.assertEqual(live["already-cited-palomar"]["drift"], "current")

            offline = frontiers.check_curated_drift(
                entries[:1],
                run_live=False,
                mentions_rows=[
                    {
                        "key": "polya-local",
                        "title": "Pólya’s conjecture for Neumann eigenvalues of annuli",
                        "link": "https://arxiv.org/abs/2610.05146",
                        "date": "2026-10-04",
                    }
                ],
                now=now,
            )
            self.assertEqual(offline["polya-eigenvalue-conjecture"]["drift"], "moved")
            self.assertIn("2610.05146", offline["polya-eigenvalue-conjecture"]["drift_note"])

    def test_drift_circuit_breaker_trips_after_consecutive_failures_and_preserves_prior(self):
        with TemporaryDirectory() as tmp:
            curated = Path(tmp) / "curated.csv"
            rows = [
                _sample_curated_row(
                    id=f"prob-{i}",
                    title=f"Problem {i}",
                    field="math.CO",
                    evidence_date="2026-01-01",
                    source_url=f"https://arxiv.org/abs/2601.0000{i}",
                    watch_query=f'"Problem {i}"',
                )
                for i in range(1, 6)
            ]
            _write_curated(curated, rows)
            entries = frontiers.load_curated_problems(curated)
            now = datetime.datetime(2026, 12, 3, 12, 0, tzinfo=datetime.timezone.utc)
            health: dict[str, dict[str, str]] = {}
            bad_calls = 0
            good_calls = 0

            def broken_zenodo(_query, _since):
                nonlocal bad_calls
                bad_calls += 1
                return venues.VenueFetchResult(status="error", backend="zenodo", items=[], error="timeout")

            def healthy_palomar(query, _since):
                nonlocal good_calls
                good_calls += 1
                if "Problem 4" in query:
                    return venues.VenueFetchResult(
                        status="ok",
                        backend="palomar",
                        items=[
                            {
                                "venue": "palomar",
                                "title": "Problem 4 proved in Lean 4",
                                "url": "https://palomar-registry.org/entry?id=PALOMAR-2026-12-01-000004&version=1",
                                "date": "2026-12-01",
                                "extra_urls": [],
                            }
                        ],
                    )
                return venues.VenueFetchResult(status="ok", backend="palomar", items=[])

            prior = [
                {
                    "id": "prob-5",
                    "drift": "moved",
                    "drift_hits": "1",
                    "drift_checked_at": "2026-11-30T00:00:00Z",
                    "drift_note": "2026-11-29: Prior Problem 5 paper [https://arxiv.org/abs/2611.99999]",
                }
            ]
            drift = frontiers.check_curated_drift(
                entries,
                run_live=True,
                previous_problems=prior,
                zenodo_fetcher=broken_zenodo,
                palomar_fetcher=healthy_palomar,
                venue_health_out=health,
                max_consecutive_failures=3,
                now=now,
            )
            self.assertEqual(bad_calls, 3)
            self.assertEqual(good_calls, 5)
            self.assertEqual(health["drift_zenodo"]["status"], "error")
            self.assertEqual(health["drift_palomar"]["status"], "ok")
            self.assertEqual(drift["prob-4"]["drift"], "moved")
            self.assertIn("PALOMAR-2026-12-01-000004", drift["prob-4"]["drift_note"])
            self.assertEqual(drift["prob-5"]["drift"], "moved")
            self.assertIn("2611.99999", drift["prob-5"]["drift_note"])

    def test_curated_drift_recall_regression_against_real_curated_csv(self):
        by_id = {e.id: e for e in frontiers.load_curated_problems(HERE / "curated.csv")}
        report = frontiers.evaluate_curated_drift_recall(by_id)
        self.assertEqual(report["applicable"], len(frontiers.CURATED_DRIFT_RECALL_CASES))
        self.assertEqual(report["caught"], report["applicable"], msg=f"Missed recall cases: {report['missed']}")
        self.assertEqual(report["missed"], [])
        polya_phrases = frontiers.parse_semicolon_tokens(by_id["polya-eigenvalue-conjecture"].watch_query)
        self.assertTrue(
            any("pólya" in venues._format_datacite_phrase_query(p) for p in polya_phrases),
            msg="DataCite phrase query for polya-eigenvalue-conjecture did not expand accented Pólya",
        )

    def test_compute_catalog_local_drift_handles_settled_flips_mentions_and_coverage(self):
        catalog_rows = [
            {
                "id": "cat-settled",
                "tier": "catalog",
                "status": "settled",
                "origin": "erdos; oma",
                "evidence_date": "2026-10-01",
                "drift_checked_at": "",
            },
            {
                "id": "Arxiv.2104.00502.barker_conjecture",
                "tier": "catalog",
                "status": "open",
                "origin": "formal_conjectures",
                "evidence_date": "",
                "drift_checked_at": "",
            },
            {
                "id": "TruthMines.Demo.OpenMentioned",
                "tier": "catalog",
                "status": "open",
                "origin": "truth_mines",
                "source_url": "https://github.com/tomato414941/truth-mines/blob/main/TruthMines/Demo.lean",
                "evidence_date": "",
                "drift_checked_at": "",
            },
            {
                "id": "TruthMines.Demo.OpenClean",
                "tier": "catalog",
                "status": "open",
                "origin": "truth_mines",
                "source_url": "https://github.com/tomato414941/truth-mines/blob/main/TruthMines/Clean.lean",
                "evidence_date": "",
                "drift_checked_at": "",
            },
            {
                "id": "TruthMines.Demo.OpenFailedCoverage",
                "tier": "catalog",
                "status": "open",
                "origin": "truth_mines",
                "evidence_date": "",
                "drift_checked_at": "",
            },
            {
                "id": "TruthMines.Demo.OpenMissingCoverage",
                "tier": "catalog",
                "status": "open",
                "origin": "truth_mines",
                "evidence_date": "",
                "drift_checked_at": "",
            },
            {
                "id": "ext-open-unchanged",
                "tier": "catalog",
                "status": "open",
                "origin": "oma",
                "evidence_date": "",
                "drift_checked_at": "",
            },
        ]
        flips_rows = [
            {
                "declaration": "Arxiv.«2104.00502».barker_conjecture",
                "proof": "Palomar registry",
                "link": "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-27-000001",
            }
        ]
        mentions_rows = [
            # Self-repo and omnibus noise must be ignored
            {
                "key": "alpha_key",
                "title": "Truth Mines self mention",
                "date": "2026-12-02",
                "link": "https://github.com/tomato414941/truth-mines/blob/main/README.md",
                "venue": "github_code",
                "checked_at": "2026-12-02T12:00:00Z",
            },
            {
                "key": "alpha_key",
                "title": "The Totality Theorem: Theory of Everything",
                "date": "2026-12-02",
                "link": "https://doi.org/10.5281/zenodo.24746090",
                "venue": "zenodo",
                "checked_at": "2026-12-02T12:00:00Z",
            },
            # Two URLs for the same arXiv work dedupe to 1 hit
            {
                "key": "ALPHA_KEY",
                "title": "External arXiv note",
                "date": "2026-11-20",
                "link": "https://arxiv.org/abs/2611.55555",
                "venue": "arxiv",
                "checked_at": "2026-12-02T13:00:00Z",
            },
            {
                "key": "alpha_key",
                "title": "External arXiv note",
                "date": "2026-11-20",
                "link": "https://arxiv.org/pdf/2611.55555v1.pdf",
                "venue": "openalex",
                "checked_at": "2026-12-02T13:00:00Z",
            },
        ]
        mention_coverage = {
            "clean_key_1": {
                "arxiv": {"status": "ok", "checked_at": "2026-12-01T10:00:00Z"},
                "openalex": {"status": "fallback_ok", "checked_at": "2026-12-02T15:30:00Z"},
            },
            "clean_key_2": {
                "arxiv": {"status": "ok", "checked_at": "2026-12-02T14:00:00Z"},
            },
            "failed_key": {
                "arxiv": {"status": "ok", "checked_at": "2026-12-02T14:00:00Z"},
                "github_code": {"status": "error", "checked_at": "2026-12-02T14:00:00Z"},
            },
        }
        question_keys_by_id = {
            "TruthMines.Demo.OpenMentioned": ["alpha_key"],
            "TruthMines.Demo.OpenClean": ["clean_key_1", "clean_key_2"],
            "TruthMines.Demo.OpenFailedCoverage": ["failed_key"],
            "TruthMines.Demo.OpenMissingCoverage": ["untracked_key"],
        }

        local_drift = frontiers.compute_catalog_local_drift(
            catalog_rows,
            mentions_rows=mentions_rows,
            flips_rows=flips_rows,
            mention_coverage=mention_coverage,
            question_keys_by_id=question_keys_by_id,
            snapshot_date="2026-12-02",
        )

        # Settled catalog row -> current
        self.assertEqual(
            local_drift["cat-settled"],
            {"drift": "current", "drift_hits": "0", "drift_checked_at": "2026-10-01T00:00:00Z", "drift_note": ""},
        )
        # Flipped FC row (matching across stripped guillemets) -> moved
        self.assertEqual(local_drift["Arxiv.2104.00502.barker_conjecture"]["drift"], "moved")
        self.assertEqual(local_drift["Arxiv.2104.00502.barker_conjecture"]["drift_hits"], "1")
        self.assertEqual(local_drift["Arxiv.2104.00502.barker_conjecture"]["drift_checked_at"], "2026-12-02T00:00:00Z")
        self.assertIn("PALOMAR-2026-11-27-000001", local_drift["Arxiv.2104.00502.barker_conjecture"]["drift_note"])
        # Open truth_mines row with external mention -> moved (deduped to 1, crank & self excluded)
        self.assertEqual(local_drift["TruthMines.Demo.OpenMentioned"]["drift"], "moved")
        self.assertEqual(local_drift["TruthMines.Demo.OpenMentioned"]["drift_hits"], "1")
        self.assertEqual(local_drift["TruthMines.Demo.OpenMentioned"]["drift_checked_at"], "2026-12-02T13:00:00Z")
        self.assertIn("2611.55555", local_drift["TruthMines.Demo.OpenMentioned"]["drift_note"])
        # Open truth_mines row with all keys healthy & 0 hits -> current with max checked_at
        self.assertEqual(
            local_drift["TruthMines.Demo.OpenClean"],
            {"drift": "current", "drift_hits": "0", "drift_checked_at": "2026-12-02T15:30:00Z", "drift_note": ""},
        )
        # Failed coverage, missing coverage, and external open row -> omitted (stay unchecked)
        self.assertNotIn("TruthMines.Demo.OpenFailedCoverage", local_drift)
        self.assertNotIn("TruthMines.Demo.OpenMissingCoverage", local_drift)
        self.assertNotIn("ext-open-unchanged", local_drift)

    def test_apply_catalog_local_drift_updates_assembled_catalog_rows_without_touching_curated(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            curated_path = root / "curated.csv"
            _write_curated(
                curated_path,
                [
                    _sample_curated_row(
                        id="demo-curated",
                        title="Curated Frontier",
                        tier="frontier",
                        status="open",
                    )
                ],
            )
            curated = frontiers.load_curated_problems(curated_path)
            curated_drift_state = {
                "drift": "moved",
                "drift_hits": "2",
                "drift_checked_at": "2026-12-01T00:00:00Z",
                "drift_note": frontiers.format_drift_note(
                    "2026-11-28", "Curated Paper", "https://arxiv.org/abs/2611.00001"
                ),
            }
            tm_questions = [
                {
                    "question": "TruthMines.Demo.OpenMentioned",
                    "statement": "Open question with external mention",
                    "in_library": "Open",
                    "keys": ["tm_mention_key"],
                    "path": "TruthMines/Demo/Mentioned.lean",
                },
                {
                    "question": "TruthMines.Demo.OpenClean",
                    "statement": "Open question with healthy mention coverage",
                    "in_library": "Open",
                    "keys": ["tm_clean_key"],
                    "path": "TruthMines/Demo/Clean.lean",
                },
            ]
            fc_targets = [
                {
                    "declaration": "Arxiv.2104.00502.barker_conjecture",
                    "area": "Combinatorics",
                    "path": "FormalConjectures/Arxiv/2104.00502.lean",
                    "open_pull_requests": 0,
                    "open_issues": 0,
                    "oma_override": "",
                }
            ]
            ext_targets = [
                {
                    "id": "erdos-777",
                    "collection": "Erdős Problems (not formalized)",
                    "title": "Settled Erdos Problem",
                    "area": "Number Theory",
                    "url": "https://www.erdosproblems.com/777",
                    "oma_override": "solved",
                    "source_registry": "lefttosolve2/open-math-agents",
                },
                {
                    "id": "mo-12345",
                    "collection": "MathOverflow (not formalized)",
                    "title": "Open MO Question",
                    "area": "Combinatorics",
                    "url": "https://mathoverflow.net/questions/12345",
                    "oma_override": "",
                    "source_registry": "lefttosolve2/open-math-agents",
                },
            ]
            rows = build.assemble_problems(
                curated_entries=curated,
                drift_by_id={"demo-curated": dict(curated_drift_state)},
                truth_mines_questions=tm_questions,
                fc_targets=fc_targets,
                external_targets=ext_targets,
                root=root,
            )

            flips_rows = [
                {
                    "declaration": "Arxiv.«2104.00502».barker_conjecture",
                    "proof": "Palomar registry",
                    "link": "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-27-000001",
                },
                {
                    "declaration": "demo-curated",
                    "proof": "Should not touch curated row",
                    "link": "https://example.org/ignored",
                },
            ]
            mentions_rows = [
                {
                    "key": "tm_mention_key",
                    "title": "Truth Mines self mention",
                    "date": "2026-12-02",
                    "link": "https://github.com/tomato414941/truth-mines/blob/main/README.md",
                    "venue": "github_code",
                    "checked_at": "2026-12-02T12:00:00Z",
                },
                {
                    "key": "tm_mention_key",
                    "title": "External arXiv preprint",
                    "date": "2026-11-25",
                    "link": "https://arxiv.org/abs/2611.65432",
                    "venue": "arxiv",
                    "checked_at": "2026-12-02T13:00:00Z",
                },
            ]
            mention_coverage = {
                "tm_clean_key": {
                    "arxiv": {"status": "ok", "checked_at": "2026-12-01T10:00:00Z"},
                    "openalex": {"status": "fallback_ok", "checked_at": "2026-12-02T15:30:00Z"},
                }
            }

            returned = build.apply_catalog_local_drift(
                rows,
                truth_mines_questions=tm_questions,
                mentions_rows=mentions_rows,
                flips_rows=flips_rows,
                mention_coverage=mention_coverage,
                snapshot_date="2026-12-02",
            )
            self.assertIs(returned, rows)
            by_id = {row["id"]: row for row in rows}

            # Settled catalog row -> current
            self.assertEqual(by_id["erdos-777"]["drift"], "current")
            self.assertEqual(by_id["erdos-777"]["drift_hits"], "0")
            self.assertEqual(by_id["erdos-777"]["drift_note"], "")

            # Flipped FC catalog row -> moved
            self.assertEqual(by_id["Arxiv.2104.00502.barker_conjecture"]["drift"], "moved")
            self.assertEqual(by_id["Arxiv.2104.00502.barker_conjecture"]["drift_hits"], "1")
            self.assertEqual(by_id["Arxiv.2104.00502.barker_conjecture"]["drift_checked_at"], "2026-12-02T00:00:00Z")
            self.assertIn("PALOMAR-2026-11-27-000001", by_id["Arxiv.2104.00502.barker_conjecture"]["drift_note"])

            # Open truth_mines row with external mention -> moved
            self.assertEqual(by_id["TruthMines.Demo.OpenMentioned"]["drift"], "moved")
            self.assertEqual(by_id["TruthMines.Demo.OpenMentioned"]["drift_hits"], "1")
            self.assertEqual(by_id["TruthMines.Demo.OpenMentioned"]["drift_checked_at"], "2026-12-02T13:00:00Z")
            self.assertIn("2611.65432", by_id["TruthMines.Demo.OpenMentioned"]["drift_note"])

            # Open truth_mines row with healthy mention_coverage -> current
            self.assertEqual(by_id["TruthMines.Demo.OpenClean"]["drift"], "current")
            self.assertEqual(by_id["TruthMines.Demo.OpenClean"]["drift_hits"], "0")
            self.assertEqual(by_id["TruthMines.Demo.OpenClean"]["drift_checked_at"], "2026-12-02T15:30:00Z")
            self.assertEqual(by_id["TruthMines.Demo.OpenClean"]["drift_note"], "")

            # Uncovered open external catalog row remains unchecked
            self.assertEqual(by_id["mo-12345"]["drift"], "unchecked")
            self.assertEqual(by_id["mo-12345"]["drift_hits"], "0")

            # Curated row untouched
            for key, expected in curated_drift_state.items():
                self.assertEqual(by_id["demo-curated"][key], expected)

            # Every assembled row passes strict schema validation and idempotent re-application
            for row in rows:
                self.assertEqual(frontiers.validate_problem_row(row), [])
            snapshot_after_first = [dict(row) for row in rows]
            build.apply_catalog_local_drift(
                rows,
                truth_mines_questions=tm_questions,
                mentions_rows=mentions_rows,
                flips_rows=flips_rows,
                mention_coverage=mention_coverage,
                snapshot_date="2026-12-02",
            )
            self.assertEqual(rows, snapshot_after_first)


class AtlasAndLiveDataTests(unittest.TestCase):
    def test_atlas_generation_is_deterministic_and_escapes_script_tags(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            data_dir = root / "data"
            data_dir.mkdir()
            curated_path = root / "curated.csv"
            _write_curated(
                curated_path,
                [
                    _sample_curated_row(
                        id="xss-test",
                        title="Safe </script> Title",
                        boundary="Bound < 1/2",
                    )
                ],
            )
            curated = frontiers.load_curated_problems(curated_path)
            problems = build.assemble_problems(curated_entries=curated, root=root)
            frontiers.write_problems_csv(data_dir / "problems.csv", problems)
            land = landscape.build_landscape_rows(problems)
            landscape.write_landscape_csv(data_dir / "landscape.csv", land)
            frontiers.write_json_atomic(
                data_dir / "meta.json",
                {
                    "collections": [{"name": "Demo", "open_count": 1, "url": "https://example.org", "description": "Demo"}],
                    "generated_at": "2026-12-02T00:00:00Z",
                    "mode": "ours-only",
                    "recall": {"caught": 7, "total": 7, "cases": []},
                    "sources": {"venue_health": {"aimpl": {"status": "ok", "backend": "http", "checked_at": "2026-12-02", "detail": ""}}, "venue_health_summary": {"ok": 1, "fallback": 0, "degraded": 0}},
                    "totals": {"problems": len(problems), "curated": 1, "fields_covered": 1, "fields_total": 30},
                },
            )
            out1 = root / "a1.html"
            out2 = root / "a2.html"
            atlas.build_atlas(curated_path=curated_path, data_dir=data_dir, out_path=out1)
            atlas.build_atlas(curated_path=curated_path, data_dir=data_dir, out_path=out2)

            b1 = out1.read_bytes()
            b2 = out2.read_bytes()
            self.assertEqual(b1, b2)
            text = b1.decode("utf-8")
            self.assertNotIn("Safe </script> Title", text)
            self.assertIn(r"Safe <\/script> Title", text)
            self.assertNotIn("/home/", text)

    def test_live_dataset_files_meta_and_atlas_pass_all_invariants(self):
        data_dir = HERE / "data"

        # Exactly the 4 unified data files exist in data/
        actual_data_files = sorted(p.name for p in data_dir.iterdir() if p.is_file())
        self.assertEqual(actual_data_files, ["landscape.csv", "mentions.csv", "meta.json", "problems.csv"])

        # Staging validator passes cleanly on live data and freshly generated atlas.html
        with TemporaryDirectory() as tmp:
            atlas_path = Path(tmp) / "atlas.html"
            atlas.build_atlas(curated_path=HERE / "curated.csv", data_dir=data_dir, out_path=atlas_path)
            errors = refresh.validate_staging(data_dir, "ours-only", atlas_path=atlas_path)
            self.assertEqual(errors, [])

        meta = json.loads((data_dir / "meta.json").read_text(encoding="utf-8"))
        self.assertEqual(len(meta["collections"]), 22)
        self.assertEqual(meta["recall"]["caught"], meta["recall"]["total"])
        self.assertGreaterEqual(meta["recall"]["total"], 7)
        self.assertEqual(meta["totals"]["fields_total"], 30)
        self.assertEqual(meta["totals"]["fields_covered"], 30)

        # Region partition covers all 30 canonical arXiv math.* categories with zero duplicates
        region_codes = [code for region in atlas.MATH_REGIONS for code in region["codes"]]
        self.assertEqual(len(region_codes), 30)
        self.assertEqual(set(region_codes), set(venues.ALL_MATH_ARXIV_CATEGORIES))

    def test_live_refresh_ours_only_and_atlas_only_are_idempotent(self):
        with TemporaryDirectory() as tmp:
            tmp_dir = Path(tmp)
            out_dir = tmp_dir / "data"
            shutil.copytree(HERE / "data", out_dir)
            atlas_out = tmp_dir / "atlas.html"

            # First pass syncs to current repo state (so concurrent Lean landings do not fail CI)
            refresh.refresh(mode="ours-only", out_dir=out_dir, atlas_out=atlas_out, dry_run=False)

            res_ours = refresh.refresh(mode="ours-only", out_dir=out_dir, atlas_out=atlas_out, dry_run=True)
            self.assertFalse(res_ours["changed"], msg=f"Unexpected changes on ours-only dry-run: {res_ours}")
            self.assertEqual(res_ours["changed_files"], [])

            res_atlas = refresh.refresh(mode="atlas-only", out_dir=out_dir, atlas_out=atlas_out, dry_run=True)
            self.assertFalse(res_atlas["changed"], msg=f"Unexpected changes on atlas-only dry-run: {res_atlas}")
            self.assertEqual(res_atlas["changed_files"], [])

    def test_offline_drift_marks_row_current_when_evidence_date_catches_up_within_checked_date(self):
        with TemporaryDirectory() as tmp:
            curated = Path(tmp) / "curated.csv"
            _write_curated(
                curated,
                [
                    _sample_curated_row(id="caught-up", evidence_date="2026-12-03", verified_at="2026-12-03"),
                    _sample_curated_row(id="newer-than-check", evidence_date="2026-12-04", verified_at="2026-12-04"),
                ],
            )
            entries = frontiers.load_curated_problems(curated)
            prior = [
                {
                    "id": "caught-up",
                    "drift": "moved",
                    "drift_hits": "2",
                    "drift_checked_at": "2026-12-03T16:07:09Z",
                    "drift_note": "2025-05-21: Older paper [https://arxiv.org/abs/2505.00001]",
                },
                {
                    "id": "newer-than-check",
                    "drift": "moved",
                    "drift_hits": "1",
                    "drift_checked_at": "2026-12-03T16:07:09Z",
                    "drift_note": "2025-05-21: Older paper [https://arxiv.org/abs/2505.00002]",
                },
            ]
            drift = frontiers.check_curated_drift(entries, run_live=False, previous_problems=prior)
            self.assertEqual(drift["caught-up"]["drift"], "current")
            self.assertEqual(drift["caught-up"]["drift_hits"], "0")
            self.assertEqual(drift["caught-up"]["drift_checked_at"], "2026-12-03T16:07:09Z")
            self.assertEqual(drift["caught-up"]["drift_note"], "")
            self.assertEqual(drift["newer-than-check"]["drift"], "unchecked")


if __name__ == "__main__":
    unittest.main()
