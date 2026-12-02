import csv
import datetime
import io
import json
import os
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import build
import frontiers
import landscape
import refresh
import venues


def _write_csv(path: Path, fieldnames, rows):
    with path.open("w", newline="", encoding="utf-8") as handle:
        writer = csv.DictWriter(handle, list(fieldnames), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def _sample_famous_row(**overrides):
    row = {
        "id": "ramsey-r-5-5",
        "problem": "Diagonal Ramsey number R(5,5)",
        "area": "Combinatorics",
        "overall_status": "open",
        "smallest_open_case": "Determine exact value in [43, 46]",
        "latest_result": "Upper bound tightened to R(5,5) <= 46",
        "latest_date": "2024-08-29",
        "primary_source_url": "https://arxiv.org/abs/2408.16503",
        "active_competitors": "SAT and flag-algebra groups",
        "gap_type": "finite_window",
        "verification_surface": "sat_lrat",
        "watch_query": "Ramsey number R(5,5)",
        "checked_at": "2026-12-01",
        "target_id": "RamseyNumbers.ramsey_number_five_five",
    }
    row.update(overrides)
    return row


def _sample_excluded_row(**overrides):
    row = {
        "id": "trap-alpha",
        "problem": "Alpha conjecture",
        "category": "solved_trap",
        "target_ids": "Alpha.conjecture; ext-alpha",
        "owner_or_source": "Literature 2024",
        "reason": "Already disproved in published paper",
        "source_url": "https://doi.org/10.1000/alpha",
        "recorded_at": "2026-12-01",
    }
    row.update(overrides)
    return row


class BoundaryValidationTests(unittest.TestCase):
    def test_load_famous_frontiers_validates_valid_rows_and_rejects_schema_errors(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)

            good = root / "good.csv"
            _write_csv(
                good,
                frontiers.FAMOUS_CURATED_FIELDS,
                [
                    _sample_famous_row(id="ramsey-r-5-5", overall_status="open"),
                    _sample_famous_row(id="hadamard-part", overall_status="partially_settled"),
                    _sample_famous_row(id="rh-review", overall_status="claimed_under_review"),
                    _sample_famous_row(id="sofa-settled", overall_status="settled"),
                ],
            )
            loaded = frontiers.load_famous_frontiers(good)
            self.assertEqual(len(loaded), 4)
            self.assertEqual(loaded[0].id, "ramsey-r-5-5")
            self.assertEqual(loaded[0].gap_type, "finite_window")
            self.assertEqual(
                [item.overall_status for item in loaded],
                ["open", "partially_settled", "claimed_under_review", "settled"],
            )

            bad_header = root / "bad_header.csv"
            _write_csv(bad_header, frontiers.FAMOUS_CURATED_FIELDS[:-1], [{k: v for k, v in _sample_famous_row().items() if k != "target_id"}])
            with self.assertRaises(ValueError):
                frontiers.load_famous_frontiers(bad_header)

            for field, bad_val in (
                ("overall_status", "solved"),
                ("gap_type", "unknown_gap"),
                ("verification_surface", "coq"),
                ("latest_date", "2024-02-30"),
                ("latest_date", "2024-8-29"),
                ("checked_at", "not-a-date"),
                ("primary_source_url", "http://arxiv.org/abs/2408.16503"),
                ("primary_source_url", "arxiv.org/abs/2408.16503"),
                ("primary_source_url", ""),
            ):
                bad_path = root / f"bad_{field}_{abs(hash(bad_val))}.csv"
                _write_csv(bad_path, frontiers.FAMOUS_CURATED_FIELDS, [_sample_famous_row(**{field: bad_val})])
                with self.assertRaises(ValueError, msg=f"Expected ValueError for {field}={bad_val!r}"):
                    frontiers.load_famous_frontiers(bad_path)

            dup = root / "dup.csv"
            _write_csv(
                dup,
                frontiers.FAMOUS_CURATED_FIELDS,
                [_sample_famous_row(id="Dup-Id"), _sample_famous_row(id="dup-id")],
            )
            with self.assertRaises(ValueError):
                frontiers.load_famous_frontiers(dup)

    def test_load_excluded_and_claims_sorts_by_priority_and_validates_fields(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            good = root / "excluded.csv"
            _write_csv(
                good,
                frontiers.EXCLUDED_CLAIMS_FIELDS,
                [
                    _sample_excluded_row(id="z-dead", category="dead_end", source_url=""),
                    _sample_excluded_row(id="b-claim", category="claimed", source_url=""),
                    _sample_excluded_row(id="a-crowd", category="crowded_swarm"),
                    _sample_excluded_row(id="c-trap", category="solved_trap"),
                    _sample_excluded_row(id="a-trap", category="solved_trap"),
                ],
            )
            entries = frontiers.load_excluded_and_claims(good)
            self.assertEqual(
                [(e.id, e.category) for e in entries],
                [
                    ("a-trap", "solved_trap"),
                    ("c-trap", "solved_trap"),
                    ("b-claim", "claimed"),
                    ("a-crowd", "crowded_swarm"),
                    ("z-dead", "dead_end"),
                ],
            )

            for field, bad_val in (
                ("category", "invalid_cat"),
                ("recorded_at", "2026-13-01"),
                ("source_url", "http://example.org/insecure"),
                ("problem", ""),
            ):
                bad_path = root / f"bad_exc_{field}.csv"
                _write_csv(bad_path, frontiers.EXCLUDED_CLAIMS_FIELDS, [_sample_excluded_row(**{field: bad_val})])
                with self.assertRaises(ValueError):
                    frontiers.load_excluded_and_claims(bad_path)

            dup = root / "dup_exc.csv"
            _write_csv(
                dup,
                frontiers.EXCLUDED_CLAIMS_FIELDS,
                [_sample_excluded_row(id="same"), _sample_excluded_row(id="SAME")],
            )
            with self.assertRaises(ValueError):
                frontiers.load_excluded_and_claims(dup)


class LocalStatusOverlayTests(unittest.TestCase):
    def test_priority_precedence_and_case_guillemet_matching(self):
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "excluded.csv"
            _write_csv(
                path,
                frontiers.EXCLUDED_CLAIMS_FIELDS,
                [
                    _sample_excluded_row(id="e1", category="dead_end", target_ids="Shared.decl; OnlyDead"),
                    _sample_excluded_row(id="e2", category="crowded_swarm", target_ids="Shared.decl; Crowded.decl"),
                    _sample_excluded_row(id="e3", category="claimed", target_ids="Shared.decl; Claimed.decl; Arxiv.2401.00001.conj"),
                    _sample_excluded_row(id="e4", category="solved_trap", target_ids="Shared.decl"),
                ],
            )
            index = frontiers.build_local_status_index(frontiers.load_excluded_and_claims(path))

            self.assertEqual(frontiers.lookup_local_status(index, "Shared.decl"), "solved_trap")
            self.assertEqual(frontiers.lookup_local_status(index, "shared.decl"), "solved_trap")
            self.assertEqual(frontiers.lookup_local_status(index, "Claimed.decl"), "claimed")
            self.assertEqual(frontiers.lookup_local_status(index, "Crowded.decl"), "crowded_swarm")
            self.assertEqual(frontiers.lookup_local_status(index, "OnlyDead"), "dead_end")
            self.assertEqual(frontiers.lookup_local_status(index, "e2"), "crowded_swarm")
            self.assertEqual(frontiers.lookup_local_status(index, "Arxiv.«2401.00001».conj"), "claimed")
            self.assertEqual(frontiers.lookup_local_status(index, "OnlyDead", "Claimed.decl"), "claimed")
            self.assertEqual(frontiers.lookup_local_status(index, "Untouched.decl"), "")

    def test_overlay_upgrades_legacy_seven_column_csvs_and_is_idempotent(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            exc_path = root / "excluded.csv"
            _write_csv(
                exc_path,
                frontiers.EXCLUDED_CLAIMS_FIELDS,
                [
                    _sample_excluded_row(id="t1", category="solved_trap", target_ids="Decl.A; ext-1"),
                    _sample_excluded_row(id="c1", category="claimed", target_ids="Decl.B; ext-2"),
                ],
            )
            index = frontiers.build_local_status_index(frontiers.load_excluded_and_claims(exc_path))

            targets_path = root / "targets.csv"
            _write_csv(
                targets_path,
                build.TARGET_BASE_FIELDS,
                [
                    {
                        "declaration": "Decl.A",
                        "area": "Arxiv",
                        "path": "FormalConjectures/A.lean",
                        "new": "No",
                        "open_pull_requests": "0",
                        "open_issues": "0",
                        "oma_override": "",
                    },
                    {
                        "declaration": "Decl.C",
                        "area": "OEIS",
                        "path": "FormalConjectures/C.lean",
                        "new": "Yes",
                        "open_pull_requests": "1",
                        "open_issues": "0",
                        "oma_override": "claimed",
                    },
                ],
            )
            ext_path = root / "external-targets.csv"
            _write_csv(
                ext_path,
                build.EXTERNAL_TARGET_BASE_FIELDS,
                [
                    {
                        "id": "ext-2",
                        "collection": "Curated conjectures",
                        "title": "Two",
                        "area": "Algebra",
                        "url": "https://example.org/2",
                        "oma_override": "",
                        "source_registry": "lefttosolve2/open-math-agents",
                    },
                ],
            )

            matched_t = frontiers.overlay_local_status_on_csv(targets_path, "declaration", index, build.TARGET_BASE_FIELDS)
            matched_e = frontiers.overlay_local_status_on_csv(ext_path, "id", index, build.EXTERNAL_TARGET_BASE_FIELDS)
            self.assertEqual(matched_t, 1)
            self.assertEqual(matched_e, 1)

            first_bytes = targets_path.read_bytes()
            rows_t = build.read_csv(targets_path)
            self.assertEqual(list(rows_t[0].keys()), list(build.TARGET_FIELDS))
            self.assertEqual({r["declaration"]: r["local_status"] for r in rows_t}, {"Decl.A": "solved_trap", "Decl.C": ""})

            rows_e = build.read_csv(ext_path)
            self.assertEqual(list(rows_e[0].keys()), list(build.EXTERNAL_TARGET_FIELDS))
            self.assertEqual(rows_e[0]["local_status"], "claimed")

            # Second pass produces identical bytes.
            frontiers.overlay_local_status_on_csv(targets_path, "declaration", index, build.TARGET_BASE_FIELDS)
            self.assertEqual(targets_path.read_bytes(), first_bytes)

            # Missing file is a clean no-op; unexpected header raises ValueError.
            self.assertEqual(frontiers.overlay_local_status_on_csv(root / "missing.csv", "id", index, build.EXTERNAL_TARGET_BASE_FIELDS), 0)
            bad_csv = root / "bad.csv"
            bad_csv.write_text("wrong,header\n1,2\n", encoding="utf-8")
            with self.assertRaises(ValueError):
                frontiers.overlay_local_status_on_csv(bad_csv, "id", index, build.EXTERNAL_TARGET_BASE_FIELDS)


class DriftDetectionTests(unittest.TestCase):
    def _entry(self, **overrides):
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "famous.csv"
            _write_csv(path, frontiers.FAMOUS_CURATED_FIELDS, [_sample_famous_row(**overrides)])
            return frontiers.load_famous_frontiers(path)[0]

    def test_live_drift_detects_strictly_newer_hits_deduplicates_across_venues_and_ignores_self_hits(self):
        entry = self._entry(
            latest_date="2024-08-29",
            primary_source_url="https://arxiv.org/abs/2408.16503",
        )
        now = datetime.datetime(2026, 12, 1, 15, 0, tzinfo=datetime.timezone.utc)

        def fake_openalex(_query, _latest):
            return [
                # Self-hit via arXiv DOI and newer v2 date must be ignored.
                frontiers.DriftHit(
                    venue="openalex",
                    title="Original R(5,5) <= 46 preprint",
                    url="https://doi.org/10.48550/arxiv.2408.16503",
                    date="2024-09-10",
                ),
                # Equal date must be ignored (strictly > latest_date required).
                frontiers.DriftHit(
                    venue="openalex",
                    title="Same-day paper",
                    url="https://doi.org/10.1000/same-day",
                    date="2024-08-29",
                ),
                # Genuine newer paper (same arXiv paper as returned by arXiv venue below).
                frontiers.DriftHit(
                    venue="openalex",
                    title="Improved bound R(5,5) <= 45",
                    url="https://doi.org/10.48550/arxiv.2603.01234",
                    date="2026-03-10",
                ),
                # Second distinct newer paper.
                frontiers.DriftHit(
                    venue="openalex",
                    title="New SAT encoding for R(5,5)",
                    url="https://doi.org/10.1000/r55-sat",
                    date="2025-11-05",
                ),
            ]

        def fake_arxiv(_query, _latest):
            return [
                # Duplicate of the 2026-03-10 OpenAlex hit (must count as 1 unique hit).
                frontiers.DriftHit(
                    venue="arxiv",
                    title="Improved bound R(5,5) <= 45",
                    url="https://arxiv.org/abs/2603.01234",
                    date="2026-03-10",
                ),
                # Self-hit via versioned URL.
                frontiers.DriftHit(
                    venue="arxiv",
                    title="Original R(5,5) <= 46 v2",
                    url="https://arxiv.org/abs/2408.16503",
                    date="2025-01-02",
                ),
            ]

        rows = frontiers.check_frontiers_drift(
            [entry],
            run_live=True,
            openalex_fetcher=fake_openalex,
            arxiv_fetcher=fake_arxiv,
            now=now,
        )
        self.assertEqual(len(rows), 1)
        row = rows[0]
        self.assertEqual(row["drift_status"], "drift_detected")
        self.assertEqual(row["drift_hits"], "2")
        self.assertEqual(row["drift_latest_date"], "2026-03-10")
        self.assertEqual(row["drift_latest_title"], "Improved bound R(5,5) <= 45")
        self.assertIn("2603.01234", row["drift_latest_url"])
        self.assertEqual(row["drift_checked_at"], "2026-12-01T15:00:00Z")

    def test_live_drift_marks_current_when_only_self_or_older_hits_exist(self):
        entry = self._entry(
            latest_date="2024-08-29",
            primary_source_url="https://arxiv.org/abs/2408.16503",
        )
        rows = frontiers.check_frontiers_drift(
            [entry],
            run_live=True,
            openalex_fetcher=lambda _q, _d: [
                frontiers.DriftHit(
                    venue="openalex",
                    title="Self via landing page",
                    url="https://openalex.org/W999",
                    date="2025-01-01",
                    extra_urls=("https://arxiv.org/abs/2408.16503v2",),
                ),
                frontiers.DriftHit(
                    venue="openalex",
                    title="Older paper",
                    url="https://doi.org/10.1000/old",
                    date="2024-08-28",
                ),
            ],
            arxiv_fetcher=lambda _q, _d: [],
            now=datetime.datetime(2026, 12, 1, 15, 0, tzinfo=datetime.timezone.utc),
        )
        self.assertEqual(rows[0]["drift_status"], "current")
        self.assertEqual(rows[0]["drift_hits"], "0")
        self.assertEqual(rows[0]["drift_latest_url"], "")

    def test_live_drift_venue_failure_marks_incomplete_and_preserves_prior_hits(self):
        entry = self._entry(latest_date="2024-08-29")
        previous = [
            {
                "id": entry.id,
                "drift_status": "drift_detected",
                "drift_hits": "2",
                "drift_latest_date": "2026-02-14",
                "drift_latest_title": "Earlier detected paper",
                "drift_latest_url": "https://arxiv.org/abs/2602.09999",
                "drift_checked_at": "2026-11-20T06:15:00Z",
            }
        ]

        def failing_openalex(_q, _d):
            raise OSError("OpenAlex 503")

        rows = frontiers.check_frontiers_drift(
            [entry],
            run_live=True,
            previous_rows=previous,
            openalex_fetcher=failing_openalex,
            arxiv_fetcher=lambda _q, _d: [],
            now=datetime.datetime(2026, 12, 1, 15, 0, tzinfo=datetime.timezone.utc),
        )
        self.assertEqual(rows[0]["drift_status"], "incomplete")
        self.assertEqual(rows[0]["drift_hits"], "2")
        self.assertEqual(rows[0]["drift_latest_date"], "2026-02-14")
        self.assertEqual(rows[0]["drift_latest_title"], "Earlier detected paper")
        self.assertEqual(rows[0]["drift_latest_url"], "https://arxiv.org/abs/2602.09999")

    def test_offline_drift_resets_stale_prior_and_promotes_local_mentions_and_flips(self):
        # 1. Curated latest_date bumped past prior drift_latest_date resets stale drift to not_checked.
        updated_entry = self._entry(latest_date="2026-05-01")
        stale_prior = [
            {
                "id": updated_entry.id,
                "drift_status": "drift_detected",
                "drift_hits": "1",
                "drift_latest_date": "2026-03-10",
                "drift_latest_title": "Now-incorporated paper",
                "drift_latest_url": "https://arxiv.org/abs/2603.01234",
                "drift_checked_at": "2026-04-01T00:00:00Z",
            }
        ]
        rows = frontiers.check_frontiers_drift(
            [updated_entry],
            run_live=False,
            previous_rows=stale_prior,
            openalex_fetcher=lambda _q, _d: (_ for _ in ()).throw(AssertionError("offline must not call OpenAlex")),
            arxiv_fetcher=lambda _q, _d: (_ for _ in ()).throw(AssertionError("offline must not call arXiv")),
        )
        self.assertEqual(rows[0]["drift_status"], "not_checked")
        self.assertEqual(rows[0]["drift_hits"], "0")
        self.assertEqual(rows[0]["drift_latest_url"], "")

        # 2. Local newer mention triggers drift_detected offline and stays idempotent across runs.
        older_entry = self._entry(latest_date="2024-08-29", watch_query="Ramsey number R(5,5)")
        mentions = [
            {
                "key": "ramsey",
                "where": "arxiv",
                "title": "A fresh bound on the ramsey number r(5,5)",
                "date": "2026-11-18",
                "link": "https://arxiv.org/abs/2611.99999",
                "venue": "arxiv",
                "checked_at": "2026-11-30T18:00:00Z",
            },
            {
                "key": "ramsey",
                "where": "arxiv",
                "title": "Old Ramsey number R(5,5) note",
                "date": "2024-08-29",
                "link": "https://arxiv.org/abs/2408.00001",
                "venue": "arxiv",
                "checked_at": "2026-11-30T18:00:00Z",
            },
        ]
        first = frontiers.check_frontiers_drift([older_entry], run_live=False, mentions_rows=mentions)
        self.assertEqual(first[0]["drift_status"], "drift_detected")
        self.assertEqual(first[0]["drift_hits"], "1")
        self.assertEqual(first[0]["drift_latest_url"], "https://arxiv.org/abs/2611.99999")

        second = frontiers.check_frontiers_drift([older_entry], run_live=False, previous_rows=first, mentions_rows=mentions)
        self.assertEqual(second, first)

        # 3. Local flips.csv match on target_id triggers drift_detected offline.
        flips = [
            {
                "declaration": "RamseyNumbers.ramsey_number_five_five",
                "area": "Wikipedia",
                "proof": "Palomar registry",
                "link": "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-30-000001",
            }
        ]
        flipped = frontiers.check_frontiers_drift(
            [older_entry],
            run_live=False,
            flips_rows=flips,
            snapshot_date="2026-11-30",
        )
        self.assertEqual(flipped[0]["drift_status"], "drift_detected")
        self.assertEqual(flipped[0]["drift_hits"], "1")
        self.assertIn("PALOMAR-2026-11-30-000001", flipped[0]["drift_latest_url"])

        # 4. Bug B regression: advancing curated latest_date past prior drift_checked_at resets stale 'current' even when drift_latest_date is empty.
        bumped_entry = self._entry(latest_date="2026-12-01")
        stale_current_prior = [
            {
                "id": bumped_entry.id,
                "drift_status": "current",
                "drift_hits": "0",
                "drift_latest_date": "",
                "drift_latest_title": "",
                "drift_latest_url": "",
                "drift_checked_at": "2026-11-20T06:00:00Z",
            }
        ]
        reset_rows = frontiers.check_frontiers_drift(
            [bumped_entry],
            run_live=False,
            previous_rows=stale_current_prior,
        )
        self.assertEqual(reset_rows[0]["drift_status"], "not_checked")
        self.assertEqual(reset_rows[0]["drift_checked_at"], "")

        # Same-day check (latest_date == prior_checked_at[:10]) preserves 'current'.
        same_day_entry = self._entry(latest_date="2026-11-20")
        kept_rows = frontiers.check_frontiers_drift(
            [same_day_entry],
            run_live=False,
            previous_rows=stale_current_prior,
        )
        self.assertEqual(kept_rows[0]["drift_status"], "current")
        self.assertEqual(kept_rows[0]["drift_checked_at"], "2026-11-20T06:00:00Z")

    def test_live_drift_accepts_venue_fetch_result_fallbacks_zenodo_and_hexagon(self):
        entry = self._entry(
            latest_date="2024-08-29",
            primary_source_url="https://arxiv.org/abs/2408.16503",
        )
        now = datetime.datetime(2026, 12, 2, 12, 0, tzinfo=datetime.timezone.utc)
        health = {}

        # OpenAlex 429 -> Crossref fallback_ok with zero hits still confirms 'current' (not 'incomplete').
        current_rows = frontiers.check_frontiers_drift(
            [entry],
            run_live=True,
            openalex_fetcher=lambda _q, _d: venues.VenueFetchResult("fallback_ok", "crossref", [], "OpenAlex HTTP 429"),
            arxiv_fetcher=lambda _q, _d: venues.VenueFetchResult("ok", "datacite", [], ""),
            zenodo_fetcher=lambda _q, _d: venues.VenueFetchResult("ok", "zenodo", [], ""),
            hexagon_fetcher=lambda _q, _d: venues.VenueFetchResult("ok", "hexagon", [], ""),
            venue_health_out=health,
            now=now,
        )
        self.assertEqual(current_rows[0]["drift_status"], "current")
        self.assertEqual(health["drift_openalex"]["status"], "fallback_ok")
        self.assertEqual(health["drift_openalex"]["backend"], "crossref")

        # HexagonMath and Zenodo hits trigger drift_detected and deduplicate shared arXiv IDs.
        hit_rows = frontiers.check_frontiers_drift(
            [entry],
            run_live=True,
            openalex_fetcher=lambda _q, _d: venues.VenueFetchResult("ok", "openalex", [], ""),
            arxiv_fetcher=lambda _q, _d: venues.VenueFetchResult("ok", "datacite", [], ""),
            zenodo_fetcher=lambda _q, _d: venues.VenueFetchResult(
                "ok",
                "zenodo",
                [
                    {
                        "venue": "zenodo",
                        "title": "Lean 4 verification of R(5,5) bound",
                        "url": "https://doi.org/10.5281/zenodo.99999999",
                        "date": "2026-11-30",
                        "extra_urls": ["https://arxiv.org/abs/2611.55555"],
                    }
                ],
                "",
            ),
            hexagon_fetcher=lambda _q, _d: venues.VenueFetchResult(
                "ok",
                "hexagon",
                [
                    {
                        "venue": "hexagon",
                        "title": "Formalized R(5,5) bound on HexagonMath",
                        "url": "https://hexagonmath.org/abs/2611.00088v1",
                        "date": "2026-12-01",
                        "extra_urls": ["https://arxiv.org/abs/2611.55555"],
                    }
                ],
                "",
            ),
            now=now,
        )
        self.assertEqual(hit_rows[0]["drift_status"], "drift_detected")
        # Shared arXiv ID 2611.55555 deduplicates Zenodo + Hexagon into 1 hit, preferring newer 2026-12-01 date.
        self.assertEqual(hit_rows[0]["drift_hits"], "1")
        self.assertEqual(hit_rows[0]["drift_latest_date"], "2026-12-01")
        self.assertEqual(hit_rows[0]["drift_latest_url"], "https://hexagonmath.org/abs/2611.00088v1")

    def test_fetchers_construct_expected_queries_and_respect_arxiv_pause(self):
        seen_urls = []
        seen_headers = []

        def fake_oa_get(url, headers, _timeout):
            seen_urls.append(url)
            seen_headers.append(headers)
            return json.dumps(
                {
                    "results": [
                        {
                            "id": "https://openalex.org/W1",
                            "doi": "https://doi.org/10.1000/new",
                            "display_name": "New paper",
                            "publication_date": "2026-11-01",
                            "primary_location": {"landing_page_url": "https://example.org/new"},
                        }
                    ]
                }
            )

        with patch.dict(os.environ, {"OPENALEX_API_KEY": "test-key-123"}):
            oa_hits = frontiers.fetch_openalex_drift("Ramsey number R(5,5)", "2024-08-29", http_get=fake_oa_get)
        self.assertEqual(len(oa_hits), 1)
        self.assertIn("from_publication_date%3A2024-08-29", seen_urls[0])
        self.assertIn("api_key=test-key-123", seen_urls[0])
        self.assertIn("User-Agent", seen_headers[0])

        arxiv_urls = []

        def fake_arxiv_get(url, _headers, _timeout):
            arxiv_urls.append(url)
            if "api.datacite.org" in url:
                return venues.HttpResponse(status=503, body="unavailable")
            return """<?xml version="1.0" encoding="UTF-8"?>
<feed xmlns="http://www.w3.org/2005/Atom">
  <entry>
    <id>http://arxiv.org/abs/2611.12345v2</id>
    <published>2026-11-15T12:00:00Z</published>
    <title>Progress on R(5,5)</title>
  </entry>
</feed>"""

        arxiv_hits = frontiers.fetch_arxiv_drift("Ramsey number R(5,5)", "2024-08-29", http_get=fake_arxiv_get)
        self.assertEqual(len(arxiv_hits), 1)
        self.assertEqual(arxiv_hits[0].url, "https://arxiv.org/abs/2611.12345")
        self.assertEqual(arxiv_hits[0].date, "2026-11-15")
        self.assertIn("api.datacite.org/dois", arxiv_urls[0])
        self.assertIn("prefix=10.48550", arxiv_urls[0])
        self.assertIn("all%3A%22R%285%2C5%29%22", arxiv_urls[1])

        # Multiple entries enforce pause >= 3.1s between arXiv requests when sleep is supplied.
        e1 = self._entry(id="f1", watch_query="query one")
        e2 = self._entry(id="f2", watch_query="query two")
        pauses = []
        frontiers.check_frontiers_drift(
            [e1, e2],
            run_live=True,
            openalex_fetcher=lambda _q, _d: [],
            arxiv_fetcher=lambda _q, _d: [],
            sleep=pauses.append,
        )
        self.assertEqual(len(pauses), 1)
        self.assertGreaterEqual(pauses[0], 3.1)

    def test_settled_frontier_skips_external_venues_and_stays_current_and_idempotent(self):
        entry = self._entry(
            id="moving-sofa-problem",
            overall_status="settled",
            latest_date="2026-09-01",
            checked_at="2026-12-02",
            watch_query='"moving sofa problem"',
            target_id="MovingSofa.gerver_optimal",
        )
        now = datetime.datetime(2026, 12, 2, 14, 30, tzinfo=datetime.timezone.utc)
        health = {}
        mentions = [
            {
                "key": "moving sofa problem",
                "where": "arxiv",
                "title": "Follow-up survey on the moving sofa problem",
                "date": "2026-11-15",
                "link": "https://arxiv.org/abs/2611.99998",
                "venue": "arxiv",
                "checked_at": "2026-12-02T10:00:00Z",
            }
        ]
        flips = [
            {
                "declaration": "MovingSofa.gerver_optimal",
                "area": "Wikipedia",
                "proof": "Lean 4",
                "link": "https://github.com/example/moving-sofa",
            }
        ]

        def fail_if_called(_q, _d):
            raise AssertionError("settled frontiers must not query external drift venues")

        live_rows = frontiers.check_frontiers_drift(
            [entry],
            run_live=True,
            mentions_rows=mentions,
            flips_rows=flips,
            snapshot_date="2026-12-01",
            openalex_fetcher=fail_if_called,
            arxiv_fetcher=fail_if_called,
            zenodo_fetcher=fail_if_called,
            hexagon_fetcher=fail_if_called,
            venue_health_out=health,
            now=now,
        )
        self.assertEqual(len(live_rows), 1)
        self.assertEqual(live_rows[0]["drift_status"], "current")
        self.assertEqual(live_rows[0]["drift_hits"], "0")
        self.assertEqual(live_rows[0]["drift_latest_date"], "")
        self.assertEqual(live_rows[0]["drift_latest_url"], "")
        self.assertEqual(live_rows[0]["drift_checked_at"], "2026-12-02T14:30:00Z")
        self.assertEqual(health, {})

        # Subsequent offline pass preserves live drift_checked_at idempotently.
        later = datetime.datetime(2026, 12, 2, 15, 0, tzinfo=datetime.timezone.utc)
        offline_after_live = frontiers.check_frontiers_drift(
            [entry],
            run_live=False,
            previous_rows=live_rows,
            mentions_rows=mentions,
            flips_rows=flips,
            snapshot_date="2026-12-01",
            now=later,
        )
        self.assertEqual(offline_after_live, live_rows)

        # Offline transition from a prior drift_detected resets cleanly to deterministic checked_at.
        stale_drift = [
            {
                "id": entry.id,
                "drift_status": "drift_detected",
                "drift_hits": "3",
                "drift_latest_date": "2026-11-15",
                "drift_latest_title": "Old drift",
                "drift_latest_url": "https://arxiv.org/abs/2611.99998",
                "drift_checked_at": "2026-11-30T00:00:00Z",
            }
        ]
        reset_rows = frontiers.check_frontiers_drift(
            [entry],
            run_live=False,
            previous_rows=stale_drift,
            now=later,
        )
        self.assertEqual(reset_rows[0]["drift_status"], "current")
        self.assertEqual(reset_rows[0]["drift_hits"], "0")
        self.assertEqual(reset_rows[0]["drift_latest_url"], "")
        self.assertEqual(reset_rows[0]["drift_checked_at"], "2026-12-02T00:00:00Z")

    def test_claimed_under_review_frontier_runs_live_drift_checks(self):
        entry = self._entry(
            id="unique-games-conjecture",
            overall_status="claimed_under_review",
            latest_date="2026-10-22",
            primary_source_url="https://arxiv.org/abs/2610.12378",
            watch_query='"Unique Games Conjecture"',
            target_id="wp-unique-games-conjecture",
        )
        now = datetime.datetime(2026, 12, 2, 14, 30, tzinfo=datetime.timezone.utc)
        calls = []

        def fake_arxiv(query, latest):
            calls.append((query, latest))
            return [
                frontiers.DriftHit(
                    venue="arxiv",
                    title="Independent audit of the Unique Games Conjecture proof",
                    url="https://arxiv.org/abs/2611.88888",
                    date="2026-11-28",
                )
            ]

        rows = frontiers.check_frontiers_drift(
            [entry],
            run_live=True,
            openalex_fetcher=lambda _q, _d: [],
            arxiv_fetcher=fake_arxiv,
            now=now,
        )
        self.assertEqual(len(calls), 1)
        self.assertEqual(rows[0]["drift_status"], "drift_detected")
        self.assertEqual(rows[0]["drift_hits"], "1")
        self.assertEqual(rows[0]["drift_latest_url"], "https://arxiv.org/abs/2611.88888")


class RefreshAndEndToEndTests(unittest.TestCase):
    def test_build_command_covers_ours_only_drift_only_and_full_drift(self):
        ours_cmd = refresh.build_command("ours-only", Path("/tmp/out"))
        self.assertIn("--ours-only", ours_cmd)
        self.assertNotIn("--drift", ours_cmd)
        self.assertNotIn("--targets", ours_cmd)

        drift_cmd = refresh.build_command("drift-only", Path("/tmp/out"))
        self.assertIn("--ours-only", drift_cmd)
        self.assertIn("--drift", drift_cmd)
        self.assertNotIn("--targets", drift_cmd)

        full_cmd = refresh.build_command("full", Path("/tmp/out"))
        self.assertIn("--drift", full_cmd)
        self.assertIn("--mentions", full_cmd)

        fast_cmd = refresh.build_command("fast", Path("/tmp/out"))
        self.assertNotIn("--drift", fast_cmd)
        self.assertNotIn("--mentions", fast_cmd)

    def test_build_ours_only_is_zero_network_and_rejects_upstream_flags(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            out = root / "data"
            out.mkdir()
            famous_in = root / "famous-frontiers.csv"
            excluded_in = root / "excluded-and-claims.csv"
            _write_csv(famous_in, frontiers.FAMOUS_CURATED_FIELDS, [_sample_famous_row()])
            _write_csv(
                excluded_in,
                frontiers.EXCLUDED_CLAIMS_FIELDS,
                [_sample_excluded_row(id="claim-r55", category="claimed", target_ids="RamseyNumbers.ramsey_number_five_five; ext-r55")],
            )
            _write_csv(
                out / "sources.csv",
                ["measure", "source", "value", "since"],
                [{"measure": "collection_open", "source": "google-deepmind/formal-conjectures", "value": "100", "since": ""}],
            )
            _write_csv(out / "totals.csv", ["metric", "value"], [{"metric": "open_now", "value": "100"}])
            _write_csv(
                out / "targets.csv",
                build.TARGET_BASE_FIELDS,
                [
                    {
                        "declaration": "RamseyNumbers.ramsey_number_five_five",
                        "area": "Wikipedia",
                        "path": "FormalConjectures/Wikipedia/RamseyNumbers.lean",
                        "new": "No",
                        "open_pull_requests": "1",
                        "open_issues": "0",
                        "oma_override": "",
                    }
                ],
            )
            _write_csv(
                out / "external-targets.csv",
                build.EXTERNAL_TARGET_BASE_FIELDS,
                [
                    {
                        "id": "ext-r55",
                        "collection": "Curated conjectures",
                        "title": "R(5,5)",
                        "area": "Combinatorics",
                        "url": "https://example.org/r55",
                        "oma_override": "",
                        "source_registry": "lefttosolve2/open-math-agents",
                    }
                ],
            )

            argv = [
                "build.py",
                "--ours-only",
                "--out", str(out),
                "--famous-frontiers", str(famous_in),
                "--excluded-claims", str(excluded_in),
            ]
            with (
                patch("sys.argv", argv),
                patch("sys.stdout", io.StringIO()),
                patch("urllib.request.urlopen", side_effect=AssertionError("--ours-only must not make HTTP calls")),
                patch("subprocess.run", side_effect=AssertionError("--ours-only must not run subprocesses")),
                patch("build.questions", return_value=[{"question": "Q.one", "statement": "One", "in_library": "Open", "keys": []}]),
            ):
                build.main()

            targets = build.read_csv(out / "targets.csv")
            self.assertEqual(list(targets[0].keys()), list(build.TARGET_FIELDS))
            self.assertEqual(targets[0]["local_status"], "claimed")

            ext = build.read_csv(out / "external-targets.csv")
            self.assertEqual(list(ext[0].keys()), list(build.EXTERNAL_TARGET_FIELDS))
            self.assertEqual(ext[0]["local_status"], "claimed")

            famous_out = build.read_csv(out / "famous-frontiers.csv")
            self.assertEqual(list(famous_out[0].keys()), list(frontiers.FAMOUS_DATA_FIELDS))
            self.assertEqual(famous_out[0]["local_status"], "claimed")
            self.assertEqual(famous_out[0]["drift_status"], "not_checked")

            sources = {r["measure"]: r["value"] for r in build.read_csv(out / "sources.csv")}
            self.assertEqual(sources["collection_open"], "100")
            self.assertEqual(sources["famous_frontiers_tracked"], "1")
            self.assertEqual(sources["local_claims_active"], "1")
            self.assertEqual(sources["local_traps_excluded"], "0")

            # Combining --ours-only with --targets must fail argument parsing.
            with patch("sys.argv", ["build.py", "--ours-only", "--targets", "--out", str(out)]), patch("sys.stderr", io.StringIO()):
                with self.assertRaises(SystemExit) as ctx:
                    build.main()
                self.assertNotEqual(ctx.exception.code, 0)

    def test_refresh_ours_only_end_to_end_staged_idempotent_and_dry_run(self):
        with TemporaryDirectory() as tmp:
            out = Path(tmp) / "data"
            out.mkdir()
            _write_csv(
                out / "sources.csv",
                ["measure", "source", "value", "since"],
                [
                    {"measure": "collection_open", "source": "google-deepmind/formal-conjectures", "value": "50", "since": ""},
                    {"measure": "venue_health_ok", "source": "Venues", "value": "3", "since": "2026-12-02"},
                    {"measure": "venue_status_drift_arxiv", "source": "datacite", "value": "ok", "since": "2026-12-02"},
                ],
            )
            _write_csv(out / "totals.csv", ["metric", "value"], [{"metric": "open_now", "value": "50"}])
            _write_csv(
                out / "targets.csv",
                build.TARGET_BASE_FIELDS,
                [
                    {
                        "declaration": "Hadamard.HadamardConjecture",
                        "area": "Wikipedia",
                        "path": "FormalConjectures/Wikipedia/Hadamard.lean",
                        "new": "No",
                        "open_pull_requests": "0",
                        "open_issues": "0",
                        "oma_override": "",
                    }
                ],
            )

            def quiet_runner(cmd, check=True):
                return subprocess.run(cmd, check=check, stdout=subprocess.DEVNULL)

            dry = refresh.refresh(mode="ours-only", out_dir=out, dry_run=True, runner=quiet_runner)
            self.assertTrue(dry["changed"])
            self.assertIn("famous-frontiers.csv", dry["changed_files"])
            self.assertIn("excluded-and-claims.csv", dry["changed_files"])
            self.assertIn("landscape.csv", dry["changed_files"])
            self.assertFalse((out / "famous-frontiers.csv").exists())

            first = refresh.refresh(mode="ours-only", out_dir=out, runner=quiet_runner)
            self.assertTrue(first["changed"])
            self.assertTrue((out / "famous-frontiers.csv").is_file())
            self.assertTrue((out / "excluded-and-claims.csv").is_file())
            self.assertTrue((out / "landscape.csv").is_file())
            self.assertEqual(len(build.read_csv(out / "landscape.csv")), 30)
            self.assertEqual(list(build.read_csv(out / "targets.csv")[0].keys()), list(build.TARGET_FIELDS))

            second = refresh.refresh(mode="ours-only", out_dir=out, runner=quiet_runner)
            self.assertFalse(second["changed"])
            self.assertEqual(second["changed_files"], [])

    def test_refresh_drift_only_validates_headers_and_rolls_back_on_error(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            out = root / "data"
            out.mkdir()
            _write_csv(out / "sources.csv", ["measure", "source", "value", "since"], [{"measure": "famous_frontiers_tracked", "source": "Curated frontiers", "value": "1", "since": ""}])
            _write_csv(out / "totals.csv", ["metric", "value"], [{"metric": "famous_frontiers", "value": "1"}])
            _write_csv(out / "ours.csv", refresh.EXPECTED_HEADERS["ours.csv"], [])
            _write_csv(out / "recall.csv", refresh.EXPECTED_HEADERS["recall.csv"], [])
            _write_csv(out / "excluded-and-claims.csv", frontiers.EXCLUDED_CLAIMS_FIELDS, [_sample_excluded_row()])
            valid_famous = {**_sample_famous_row(), "local_status": "", "drift_status": "current", "drift_hits": "0", "drift_latest_date": "", "drift_latest_title": "", "drift_latest_url": "", "drift_checked_at": "2026-12-01T15:00:00Z"}
            _write_csv(out / "famous-frontiers.csv", frontiers.FAMOUS_DATA_FIELDS, [valid_famous])
            landscape.write_landscape_csv(out / "landscape.csv", landscape.build_landscape_rows(famous_rows=[valid_famous]))

            def good_drift_runner(cmd, check=True):
                self.assertIn("--ours-only", cmd)
                self.assertIn("--drift", cmd)
                staging = Path(cmd[cmd.index("--out") + 1])
                updated = {**valid_famous, "drift_status": "drift_detected", "drift_hits": "1", "drift_latest_date": "2026-11-30", "drift_latest_title": "New bound", "drift_latest_url": "https://arxiv.org/abs/2611.00001"}
                _write_csv(staging / "famous-frontiers.csv", frontiers.FAMOUS_DATA_FIELDS, [updated])

            res = refresh.refresh(mode="drift-only", out_dir=out, runner=good_drift_runner)
            self.assertTrue(res["changed"])
            self.assertEqual(res["changed_files"], ["famous-frontiers.csv"])
            self.assertEqual(build.read_csv(out / "famous-frontiers.csv")[0]["drift_status"], "drift_detected")

            def bad_header_runner(cmd, check=True):
                staging = Path(cmd[cmd.index("--out") + 1])
                (staging / "famous-frontiers.csv").write_text("bad,header\n1,2\n", encoding="utf-8")

            with self.assertRaises(RuntimeError):
                refresh.refresh(mode="drift-only", out_dir=out, runner=bad_header_runner)

            # Destination stays intact and staging dir is cleaned up.
            self.assertEqual(build.read_csv(out / "famous-frontiers.csv")[0]["drift_status"], "drift_detected")
            self.assertEqual(list(root.glob(".frontier-map-staging-*")), [])

    def test_famous_frontier_local_status_priority_and_missed_cases_layer(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            famous_in = root / "famous.csv"
            excluded_in = root / "excluded.csv"
            out = root / "out"
            out.mkdir()
            _write_csv(famous_in, frontiers.FAMOUS_CURATED_FIELDS, [_sample_famous_row(id="ramsey-r-5-5", target_id="RamseyNumbers.ramsey_number_five_five")])
            _write_csv(
                excluded_in,
                frontiers.EXCLUDED_CLAIMS_FIELDS,
                [
                    _sample_excluded_row(id="c1", category="crowded_swarm", target_ids="ramsey-r-5-5"),
                    _sample_excluded_row(id="c2", category="solved_trap", target_ids="RamseyNumbers.ramsey_number_five_five"),
                ],
            )
            build.build_frontiers_layer(out, run_live=False, famous_path=famous_in, excluded_path=excluded_in)
            famous_out = build.read_csv(out / "famous-frontiers.csv")
            # solved_trap on target_id beats crowded_swarm on id.
            self.assertEqual(famous_out[0]["local_status"], "solved_trap")

            fake_cases = [{"event": "Ramsey frontier tracked", "date": "2026-12-01", "layer": "famous_frontiers", "key": "ramsey-r-5-5"}]
            orig_read_csv = build.read_csv

            def patched_read_csv(path):
                if Path(path).name == "missed-cases.csv":
                    return fake_cases
                return orig_read_csv(path)

            with patch("build.read_csv", side_effect=patched_read_csv):
                stats = build.check_missed_cases(out, [])
            self.assertEqual(stats, {"cases_shown": 1, "cases_total": 1})
            recall_rows = orig_read_csv(out / "recall.csv")
            self.assertEqual(recall_rows[0]["shown"], "Yes")
            self.assertEqual(recall_rows[0]["where"], "ramsey-r-5-5")

    def test_live_curated_csvs_validate_and_map_cleanly_to_landscape(self):
        here = Path(__file__).resolve().parent
        famous = frontiers.load_famous_frontiers(here / "famous-frontiers.csv")
        excluded = frontiers.load_excluded_and_claims(here / "excluded-and-claims.csv")
        self.assertGreaterEqual(len(famous), 100)
        self.assertGreaterEqual(len(excluded), 50)
        local_index = frontiers.build_local_status_index(excluded)

        for entry in famous:
            mapped_field = landscape.map_area_to_math_field(entry.area)
            self.assertTrue(
                mapped_field,
                f"Curated frontier {entry.id!r} has unmapped area {entry.area!r}",
            )
            local_status = frontiers.lookup_local_status(
                local_index, entry.id, *frontiers.parse_semicolon_tokens(entry.target_id)
            )
            if local_status == "solved_trap":
                self.assertIn(
                    entry.overall_status,
                    ("settled", "claimed_under_review", "partially_settled"),
                    f"Open frontier {entry.id!r} collides with a solved_trap",
                )
            for phrase in frontiers.parse_semicolon_tokens(entry.watch_query):
                self.assertNotIn("site:", phrase.lower(), f"Unsupported site: operator in {entry.id!r}")
                self.assertNotRegex(phrase, r"\bOR\b", f"Unsplit OR operator in {entry.id!r}: {phrase!r}")


if __name__ == "__main__":
    unittest.main()
