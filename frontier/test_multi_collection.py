import csv
import datetime
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from build import (
    ARXIV_CATEGORIES,
    ARXIV_COLLECTION,
    ARXIV_MAX_ENTRIES,
    ARXIV_REQUEST_PAUSE,
    ARXIV_SOURCE_REGISTRY,
    COLLECTION_LINKS,
    MATHSE_TOP_COLLECTION,
    build_external_collections,
    extract_external_targets,
    load_arxiv_open_problems,
    load_oma_status_overrides,
    parse_arxiv_open_problems,
    read_csv,
    summarize_collections,
)
from frontiers import write_json_atomic, write_problems_csv
from landscape import build_landscape_rows, write_landscape_csv
from refresh import build_command, refresh
from venues import ALL_MATH_ARXIV_CATEGORIES, VenueFetchResult


class ExternalCollectionsTests(unittest.TestCase):
    def test_extract_external_targets_combines_deduplicates_and_applies_overrides(self):
        extra_data = {
            "problems": [
                {
                    "id": "erdos-671",
                    "title": "Erdős Problem 671",
                    "source": "Erdős Problems (not formalized)",
                    "fields": ["Real Functions"],
                    "ref": "https://www.erdosproblems.com/671",
                },
                {
                    "id": "wp-riemann-hypothesis",
                    "title": "Riemann hypothesis",
                    "source": "Wikipedia list (not formalized)",
                    "fields": ["Number Theory"],
                    "ref": "https://en.wikipedia.org/wiki/Riemann_hypothesis",
                },
            ]
        }
        curated_data = [
            {
                "id": "wpc-log-rank",
                "title": "Log-rank conjecture",
                "fields": ["Computational Complexity"],
                "area": "Communication complexity",
                "ref": "https://en.wikipedia.org/wiki/Log-rank_conjecture",
            },
            {
                "id": "erdos-671",
                "title": "Duplicate entry that should be ignored",
                "fields": ["Other"],
                "ref": "https://example.org/dup",
            },
        ]
        stackexchange_data = [
            {
                "site": "mathoverflow",
                "id": 100,
                "title": "Accepted question",
                "score": 999,
                "accepted": True,
                "tags": ["open-problems", "nt.number-theory"],
                "link": "https://mathoverflow.net/questions/100",
            },
            {
                "site": "math",
                "id": 101,
                "title": "Math SE question",
                "score": 888,
                "accepted": False,
                "tags": ["open-problems", "algebra"],
                "link": "https://math.stackexchange.com/questions/101",
            },
            {
                "site": "mathoverflow",
                "id": 200,
                "title": "Lower scored MO open problem",
                "score": 50,
                "accepted": False,
                "tags": ["open-problems", "co.combinatorics"],
                "link": "https://mathoverflow.net/questions/200",
            },
            {
                "site": "mathoverflow",
                "id": 201,
                "title": "Highest scored MO open problem",
                "score": 250,
                "accepted": False,
                "tags": ["open-problems", "nt.number-theory"],
                "link": "https://mathoverflow.net/questions/201",
            },
        ]
        overrides = [
            {"id": "wp-riemann-hypothesis", "status": "solved"},
            {"id": "wpc-log-rank", "status": "open"},
        ]

        rows = extract_external_targets(
            extra_data,
            curated_data,
            stackexchange_data,
            override_entries=overrides,
            stackexchange_limit=1,
            mathse_limit=1,
        )
        by_id = {row["id"]: row for row in rows}

        self.assertEqual(set(by_id), {"erdos-671", "wp-riemann-hypothesis", "wpc-log-rank", "mo-201", "mse-101"})
        self.assertEqual(by_id["erdos-671"]["collection"], "Erdős Problems (not formalized)")
        self.assertEqual(by_id["wp-riemann-hypothesis"]["oma_override"], "solved")
        self.assertEqual(by_id["wpc-log-rank"]["collection"], "Curated conjectures")
        self.assertEqual(by_id["wpc-log-rank"]["oma_override"], "open")
        self.assertEqual(by_id["mo-201"]["collection"], "MathOverflow (top open)")
        self.assertEqual(by_id["mo-201"]["area"], "nt.number-theory")
        self.assertEqual(by_id["mse-101"]["collection"], MATHSE_TOP_COLLECTION)
        self.assertEqual(by_id["mse-101"]["area"], "algebra")
        self.assertEqual(rows, sorted(rows, key=lambda r: (r["collection"], r["id"])))

        # Setting mathse_limit=0 omits Math.SE cleanly.
        mo_only = extract_external_targets(
            extra_data,
            curated_data,
            stackexchange_data,
            override_entries=overrides,
            stackexchange_limit=1,
            mathse_limit=0,
        )
        self.assertNotIn("mse-101", {row["id"] for row in mo_only})

        with_proofs = extract_external_targets(
            extra_data,
            curated_data,
            stackexchange_data,
            override_entries=overrides + [{"id": "erdos-671", "status": "claimed"}],
            proof_names={"erdos-671", "mo-201"},
            stackexchange_limit=1,
        )
        by_id_proofs = {row["id"]: row for row in with_proofs}
        self.assertEqual(by_id_proofs["erdos-671"]["oma_override"], "solved")
        self.assertEqual(by_id_proofs["mo-201"]["oma_override"], "solved")
        self.assertEqual(by_id_proofs["wpc-log-rank"]["oma_override"], "open")

    def test_summarize_collections_counts_flagged_and_unflagged_open(self):
        external_rows = [
            {"id": "a", "collection": "Curated conjectures", "oma_override": "claimed"},
            {"id": "b", "collection": "Curated conjectures", "oma_override": "open"},
            {"id": "c", "collection": "Curated conjectures", "oma_override": ""},
            {"id": "d", "collection": "Open Problem Garden", "oma_override": "solved"},
        ]
        summary = summarize_collections(fc_open_now=1890, fc_flagged=20, external_rows=external_rows)
        self.assertEqual(summary[0]["collection"], "google-deepmind/formal-conjectures")
        self.assertEqual(summary[0]["formalized"], "Yes")
        self.assertEqual(summary[0]["unflagged_open"], 1870)

        self.assertEqual(summary[1]["collection"], "Curated conjectures")
        self.assertEqual(summary[1]["open_count"], 3)
        self.assertEqual(summary[1]["claimed_or_solved"], 1)
        self.assertEqual(summary[1]["unflagged_open"], 2)

        self.assertEqual(summary[2]["collection"], "Open Problem Garden")
        self.assertEqual(summary[2]["claimed_or_solved"], 1)
        self.assertEqual(summary[2]["unflagged_open"], 0)

    def test_build_external_collections_reads_local_oma_cache_without_network(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            oma_cache = root / "oma"
            (oma_cache / "data" / "sources").mkdir(parents=True)
            (oma_cache / "data" / "extra.json").write_text(
                json.dumps(
                    {
                        "problems": [
                            {
                                "id": "opg-1",
                                "title": "Garden problem",
                                "source": "Open Problem Garden",
                                "fields": ["Combinatorics"],
                                "ref": "https://www.openproblemgarden.org/op/1",
                            }
                        ]
                    }
                ),
                encoding="utf-8",
            )
            (oma_cache / "data" / "sources" / "curated.json").write_text(
                json.dumps(
                    [
                        {
                            "id": "wpc-1",
                            "title": "Curated problem",
                            "fields": ["Algebra"],
                            "ref": "https://en.wikipedia.org/wiki/Example",
                        }
                    ]
                ),
                encoding="utf-8",
            )
            (oma_cache / "data" / "sources" / "stackexchange.json").write_text("[]", encoding="utf-8")
            (oma_cache / "data" / "status_overrides.json").write_text(
                json.dumps({"entries": [{"id": "opg-1", "status": "claimed"}]}),
                encoding="utf-8",
            )

            self.assertEqual(len(load_oma_status_overrides(oma_cache=oma_cache)), 1)

            out = root / "out"
            out.mkdir()
            ext_rows, col_rows, metrics, _kourovka = build_external_collections(
                out=out,
                oma_cache=oma_cache,
                fc_open_now=100,
                fc_flagged=5,
                sync=False,
            )

            self.assertEqual(len(ext_rows), 2)
            self.assertEqual(len(col_rows), 3)
            self.assertEqual(metrics, {
                "external_collections": 2,
                "external_targets": 2,
                "external_unflagged": 1,
            })

    def test_extract_external_targets_applies_open_prs_and_solved_precedence(self):
        extra_data = {
            "problems": [
                {
                    "id": "wp-square-packing-in-a-square",
                    "title": "Square packing in a square",
                    "source": "Wikipedia list (not formalized)",
                    "fields": ["Geometry"],
                    "ref": "https://en.wikipedia.org/wiki/Square_packing_in_a_square",
                },
                {
                    "id": "erdos-1120",
                    "title": "Erdős Problem 1120",
                    "source": "Erdős Problems (not formalized)",
                    "fields": ["Real Functions"],
                    "ref": "https://www.erdosproblems.com/1120",
                },
            ]
        }
        curated_data = [
            {
                "id": "wpc-log-rank",
                "title": "Log-rank conjecture",
                "fields": ["Computational Complexity"],
                "ref": "https://en.wikipedia.org/wiki/Log-rank_conjecture",
            },
        ]
        stackexchange_data = [
            {
                "site": "mathoverflow",
                "id": 201,
                "title": "Highest scored MO open problem",
                "score": 250,
                "accepted": False,
                "tags": ["open-problems", "nt.number-theory"],
                "link": "https://mathoverflow.net/questions/201",
            },
        ]
        rows = extract_external_targets(
            extra_data,
            curated_data,
            stackexchange_data,
            override_entries=[
                {"id": "wpc-log-rank", "status": "open"},
                {"id": "erdos-1120", "status": "solved"},
            ],
            proof_names=(),
            open_pr_names={
                "wp-square-packing-in-a-square",
                "wpc-log-rank",
                "erdos-1120",
                "mo-201.R2",
            },
            stackexchange_limit=1,
        )
        by_id = {row["id"]: row for row in rows}
        self.assertEqual(by_id["wp-square-packing-in-a-square"]["oma_override"], "claimed")
        self.assertEqual(by_id["wpc-log-rank"]["oma_override"], "claimed")
        self.assertEqual(by_id["erdos-1120"]["oma_override"], "solved")
        self.assertEqual(by_id["mo-201"]["oma_override"], "")

    def test_parse_and_load_arxiv_open_problems_filters_deduplicates_and_normalizes(self):
        feed_co = """<?xml version="1.0" encoding="UTF-8"?>
<feed xmlns="http://www.w3.org/2005/Atom" xmlns:arxiv="http://arxiv.org/schemas/atom">
  <entry>
    <id>http://arxiv.org/abs/2611.38356v2</id>
    <published>2026-11-28T12:00:00Z</published>
    <title>On the parity of
      kth roots of permutations</title>
    <summary>We study kth roots of permutations and formulate a conjecture on parity counts.</summary>
    <arxiv:primary_category term="math.CO"/>
  </entry>
  <entry>
    <id>http://arxiv.org/abs/2611.37903v1</id>
    <published>2026-11-27T12:00:00Z</published>
    <title>A counterexample to the conjecture on Newton polytopes</title>
    <summary>We construct a counterexample to the conjecture of An, Tung, and Zhang.</summary>
    <arxiv:primary_category term="math.CO"/>
  </entry>
  <entry>
    <id>http://arxiv.org/abs/2611.16898v1</id>
    <published>2026-11-27T11:00:00Z</published>
    <title>A complete solution to the Naor reverse isoperimetry conjecture</title>
    <summary>We address the reverse isoperimetry conjecture and give a full resolution.</summary>
    <arxiv:primary_category term="math.MG"/>
  </entry>
  <entry>
    <id>http://arxiv.org/abs/2611.38489v1</id>
    <published>2026-11-27T10:00:00Z</published>
    <title>Positivity of polynomial quotients</title>
    <summary>We prove the conjecture of Gatzweiler and Krattenthaler for all parameters.</summary>
    <arxiv:primary_category term="math.CO"/>
  </entry>
  <entry>
    <id>http://arxiv.org/abs/2611.38500v1</id>
    <published>2026-11-26T10:00:00Z</published>
    <title>Partial progress and new questions on graph colorings</title>
    <summary>We prove the conjecture for trees, while the general case remains open and we ask whether a linear bound holds.</summary>
    <arxiv:primary_category term="math.CO"/>
  </entry>
  <entry>
    <id>http://arxiv.org/abs/2611.30001v1</id>
    <published>2026-11-25T10:00:00Z</published>
    <title>A survey of recent conjectures in combinatorics</title>
    <summary>In this survey we review several conjectures.</summary>
    <arxiv:primary_category term="math.CO"/>
  </entry>
  <entry>
    <id>http://arxiv.org/abs/2609.00001v1</id>
    <published>2026-09-01T10:00:00Z</published>
    <title>Too old open problem paper</title>
    <summary>We pose an open problem outside the recent window.</summary>
    <arxiv:primary_category term="math.CO"/>
  </entry>
</feed>"""

        feed_gr = """<?xml version="1.0" encoding="UTF-8"?>
<feed xmlns="http://www.w3.org/2005/Atom" xmlns:arxiv="http://arxiv.org/schemas/atom">
  <entry>
    <id>http://arxiv.org/abs/2611.38356v1</id>
    <published>2026-11-28T12:00:00Z</published>
    <title>Duplicate cross-listed entry</title>
    <summary>We ask whether the same conjecture holds.</summary>
    <arxiv:primary_category term="math.CO"/>
  </entry>
  <entry>
    <id>http://arxiv.org/abs/2611.37339v1</id>
    <published>2026-11-24T12:00:00Z</published>
    <title>Non-PORC ideal counting in free nilpotent Lie rings</title>
    <summary>Several open questions on ideal zeta functions are raised.</summary>
    <arxiv:primary_category term="math.GR"/>
  </entry>
</feed>"""

        now = datetime.datetime(2026, 12, 1, 0, 0, tzinfo=datetime.timezone.utc)
        parsed = parse_arxiv_open_problems(feed_co, default_category="math.CO", cutoff=now - datetime.timedelta(days=45))
        self.assertEqual([row["id"] for row in parsed], ["arxiv-2611.38356", "arxiv-2611.38500"])
        self.assertEqual(parsed[0]["title"], "On the parity of kth roots of permutations")
        self.assertEqual(parsed[0]["url"], "https://arxiv.org/abs/2611.38356")
        self.assertEqual(parsed[0]["area"], "math.CO")
        self.assertEqual(parsed[0]["collection"], ARXIV_COLLECTION)
        self.assertEqual(parsed[0]["source_registry"], ARXIV_SOURCE_REGISTRY)

        def fake_fetcher(url):
            if "math.CO" in url:
                return feed_co
            if "math.GR" in url:
                return feed_gr
            raise AssertionError(f"Unexpected URL: {url}")

        loaded = load_arxiv_open_problems(
            categories=("math.CO", "math.GR"),
            days=45,
            max_entries=10,
            now=now,
            fetcher=fake_fetcher,
        )
        self.assertEqual([row["id"] for row in loaded], ["arxiv-2611.38356", "arxiv-2611.37339", "arxiv-2611.38500"])

        capped = load_arxiv_open_problems(
            categories=("math.CO", "math.GR"),
            days=45,
            max_entries=2,
            now=now,
            fetcher=fake_fetcher,
        )
        self.assertEqual([row["id"] for row in capped], ["arxiv-2611.38356", "arxiv-2611.37339"])

    def test_load_arxiv_open_problems_falls_back_gracefully_on_network_failure(self):
        def failing_fetcher(url):
            raise OSError("network unreachable")

        self.assertEqual(
            load_arxiv_open_problems(categories=("math.CO", "math.GR"), fetcher=failing_fetcher),
            [],
        )
        fallback = [
            {
                "id": "arxiv-2611.38356",
                "collection": ARXIV_COLLECTION,
                "title": "Cached paper",
                "area": "math.CO",
                "url": "https://arxiv.org/abs/2611.38356",
                "source_registry": ARXIV_SOURCE_REGISTRY,
            }
        ]
        restored = load_arxiv_open_problems(
            categories=("math.CO", "math.GR"),
            fetcher=failing_fetcher,
            fallback_rows=fallback,
        )
        self.assertEqual(restored, fallback)

    def test_arxiv_rows_match_overrides_proofs_open_prs_and_palomar_in_external_targets(self):
        arxiv_entries = [
            {
                "id": "arxiv-2611.38356",
                "collection": ARXIV_COLLECTION,
                "title": "Unflagged paper",
                "area": "math.CO",
                "url": "https://arxiv.org/abs/2611.38356",
                "source_registry": ARXIV_SOURCE_REGISTRY,
            },
            {
                "id": "arxiv-2611.32454",
                "collection": ARXIV_COLLECTION,
                "title": "Claimed by open PR",
                "area": "math.NT",
                "url": "https://arxiv.org/abs/2611.32454",
                "source_registry": ARXIV_SOURCE_REGISTRY,
            },
            {
                "id": "arxiv-2611.19635",
                "collection": ARXIV_COLLECTION,
                "title": "Solved in Palomar",
                "area": "math.CO",
                "url": "https://arxiv.org/abs/2611.19635",
                "source_registry": ARXIV_SOURCE_REGISTRY,
            },
            {
                "id": "arxiv-2611.11111",
                "collection": ARXIV_COLLECTION,
                "title": "Solved in OMA proofs",
                "area": "math.GR",
                "url": "https://arxiv.org/abs/2611.11111",
                "source_registry": ARXIV_SOURCE_REGISTRY,
            },
            {
                "id": "arxiv-2611.22222",
                "collection": ARXIV_COLLECTION,
                "title": "Matched in status_overrides",
                "area": "math.MG",
                "url": "https://arxiv.org/abs/2611.22222",
                "source_registry": ARXIV_SOURCE_REGISTRY,
            },
        ]
        rows = extract_external_targets(
            {"problems": []},
            [],
            [],
            override_entries=[
                {"id": "arxiv-2611-22222", "status": "claimed"},
            ],
            proof_names={"arxiv-2611.11111"},
            open_pr_names={"arxiv-2611.32454", "arxiv-2611.11111", "arxiv-2611.19635"},
            palomar_entries=[
                {
                    "status": "registered",
                    "title": "Box-Free 2-Colorings (arXiv:2611.19635)",
                    "theorem_names": ["BoxFree.main"],
                },
                {
                    "status": "withdrawn",
                    "title": "Withdrawn (arXiv:2611.38356)",
                    "theorem_names": [],
                },
            ],
            arxiv_entries=arxiv_entries,
        )
        by_id = {row["id"]: row for row in rows}
        self.assertEqual(by_id["arxiv-2611.38356"]["oma_override"], "")
        self.assertEqual(by_id["arxiv-2611.38356"]["source_registry"], ARXIV_SOURCE_REGISTRY)
        self.assertEqual(by_id["arxiv-2611.32454"]["oma_override"], "claimed")
        self.assertEqual(by_id["arxiv-2611.19635"]["oma_override"], "solved")
        self.assertEqual(by_id["arxiv-2611.11111"]["oma_override"], "solved")
        self.assertEqual(by_id["arxiv-2611.22222"]["oma_override"], "claimed")

        summary = summarize_collections(fc_open_now=100, fc_flagged=10, external_rows=rows)
        arxiv_summary = next(row for row in summary if row["collection"] == ARXIV_COLLECTION)
        self.assertEqual(arxiv_summary["registry"], ARXIV_SOURCE_REGISTRY)
        self.assertEqual(arxiv_summary["open_count"], 5)
        self.assertEqual(arxiv_summary["claimed_or_solved"], 4)
        self.assertEqual(arxiv_summary["unflagged_open"], 1)
        self.assertEqual(arxiv_summary["link"], COLLECTION_LINKS[ARXIV_COLLECTION])

    def test_build_external_collections_preserves_existing_arxiv_rows_on_fetch_failure(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            oma_cache = root / "oma"
            (oma_cache / "data" / "sources").mkdir(parents=True)
            (oma_cache / "data" / "extra.json").write_text(json.dumps({"problems": []}), encoding="utf-8")
            (oma_cache / "data" / "sources" / "curated.json").write_text("[]", encoding="utf-8")
            (oma_cache / "data" / "sources" / "stackexchange.json").write_text("[]", encoding="utf-8")
            (oma_cache / "data" / "status_overrides.json").write_text(json.dumps({"entries": []}), encoding="utf-8")

            out = root / "out"
            out.mkdir()
            write_problems_csv(
                out / "problems.csv",
                [
                    {
                        "id": "arxiv-2611.38356",
                        "title": "Previously fetched paper",
                        "field": "math.CO",
                        "tier": "catalog",
                        "status": "open",
                        "verification": "none",
                        "attention": "quiet",
                        "origin": "arxiv",
                        "boundary": "arXiv recent open problems (math.CO)",
                        "evidence": "",
                        "evidence_date": "",
                        "verified_at": "",
                        "source_url": "https://arxiv.org/abs/2611.38356",
                        "drift": "unchecked",
                        "drift_hits": "0",
                        "drift_checked_at": "",
                        "drift_note": "",
                        "truth_mines_path": "",
                    }
                ],
            )

            health = {}
            with patch(
                "build.fetch_arxiv_recent_open_problems",
                return_value=VenueFetchResult("error", "datacite", [], "offline"),
            ):
                ext_rows, _cols, _metrics, _kourovka = build_external_collections(
                    out=out,
                    oma_cache=oma_cache,
                    fc_open_now=100,
                    fc_flagged=0,
                    sync=False,
                    open_pr_names={"arxiv-2611.38356"},
                    include_arxiv=True,
                    venue_health_out=health,
                )

            self.assertEqual(len(ext_rows), 1)
            self.assertEqual(ext_rows[0]["id"], "arxiv-2611.38356")
            self.assertEqual(ext_rows[0]["oma_override"], "claimed")
            # Bug C regression: stale CSV fallback is surfaced explicitly in venue health.
            self.assertEqual(health["arxiv_recent"]["status"], "stale_cache")
            self.assertEqual(health["arxiv_recent"]["backend"], "stale_csv")

    def test_extract_external_targets_applies_settled_elsewhere_and_erdos_statuses(self):
        extra_data = {
            "problems": [
                {
                    "id": "wp-williamson-conjecture",
                    "title": "Williamson conjecture",
                    "source": "Wikipedia list (not formalized)",
                    "fields": ["Combinatorics"],
                    "ref": "https://en.wikipedia.org/wiki/Williamson_conjecture",
                },
                {
                    "id": "opg-goldbergs-conjecture",
                    "title": "Goldberg's conjecture",
                    "source": "Open Problem Garden",
                    "fields": ["Graph Theory"],
                    "ref": "https://www.openproblemgarden.org/op/goldbergs_conjecture",
                },
                {
                    "id": "erdos-1016",
                    "title": "Erdős Problem 1016",
                    "source": "Erdős Problems (not formalized)",
                    "fields": ["Number Theory"],
                    "ref": "https://www.erdosproblems.com/1016",
                },
                {
                    "id": "erdos-321",
                    "title": "Erdős Problem 321",
                    "source": "Erdős Problems (not formalized)",
                    "fields": ["Number Theory"],
                    "ref": "https://www.erdosproblems.com/321",
                },
                {
                    "id": "erdos-671",
                    "title": "Erdős Problem 671",
                    "source": "Erdős Problems (not formalized)",
                    "fields": ["Real Functions"],
                    "ref": "https://www.erdosproblems.com/671",
                },
                {
                    "id": "oeis-a004767",
                    "title": "OEIS A004767",
                    "source": "Curated conjectures",
                    "fields": ["Number Theory"],
                    "ref": "https://oeis.org/A004767",
                },
            ]
        }
        stackexchange_data = [
            {
                "site": "mathoverflow",
                "id": 1973,
                "title": "MO 1973",
                "score": 100,
                "accepted": False,
                "tags": ["open-problems", "algebra"],
                "link": "https://mathoverflow.net/questions/1973",
            }
        ]
        arxiv_entries = [
            {
                "id": "arxiv-2611.44444",
                "collection": ARXIV_COLLECTION,
                "title": "Dot ID matched by hyphenated settled_elsewhere key",
                "area": "math.AC",
                "url": "https://arxiv.org/abs/2611.44444",
                "source_registry": ARXIV_SOURCE_REGISTRY,
            },
            {
                "id": "arxiv-2611.55555",
                "collection": ARXIV_COLLECTION,
                "title": "Unflagged arXiv paper",
                "area": "math.GT",
                "url": "https://arxiv.org/abs/2611.55555",
                "source_registry": ARXIV_SOURCE_REGISTRY,
            },
        ]
        rows = extract_external_targets(
            extra_data,
            [],
            stackexchange_data,
            override_entries=[
                {"id": "wp-williamson-conjecture", "status": "claimed"},
                {"id": "erdos-321", "status": "claimed"},
            ],
            proof_names={"erdos-671"},
            settled_names={
                "wp-Williamson-Conjecture",
                "opg-goldbergs-conjecture",
                "mo-1973",
                "oeis-a004767",
                "arxiv-2611-44444",
            },
            erdos_statuses={
                "1016": "claimed",
                "321": "solved",
                "671": "claimed",
            },
            arxiv_entries=arxiv_entries,
            stackexchange_limit=5,
        )
        by_id = {row["id"]: row for row in rows}
        self.assertEqual(by_id["wp-williamson-conjecture"]["oma_override"], "solved")
        self.assertEqual(by_id["opg-goldbergs-conjecture"]["oma_override"], "solved")
        self.assertEqual(by_id["mo-1973"]["oma_override"], "solved")
        self.assertEqual(by_id["oeis-a004767"]["oma_override"], "solved")
        self.assertEqual(by_id["arxiv-2611.44444"]["oma_override"], "solved")
        self.assertEqual(by_id["arxiv-2611.55555"]["oma_override"], "")
        self.assertEqual(by_id["erdos-1016"]["oma_override"], "claimed")
        self.assertEqual(by_id["erdos-321"]["oma_override"], "solved")
        # Already solved via proof_names must not downgrade to claimed.
        self.assertEqual(by_id["erdos-671"]["oma_override"], "solved")

    def test_build_external_collections_loads_local_settled_elsewhere_without_network(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            oma_cache = root / "oma"
            (oma_cache / "data" / "sources").mkdir(parents=True)
            (oma_cache / "data" / "settled_elsewhere").mkdir(parents=True)
            (oma_cache / "data" / "extra.json").write_text(
                json.dumps(
                    {
                        "problems": [
                            {
                                "id": "opg-1",
                                "title": "Settled elsewhere problem",
                                "source": "Open Problem Garden",
                                "fields": ["Combinatorics"],
                                "ref": "https://www.openproblemgarden.org/op/1",
                            },
                            {
                                "id": "erdos-99",
                                "title": "Erdős Problem 99",
                                "source": "Erdős Problems (not formalized)",
                                "fields": ["Number Theory"],
                                "ref": "https://www.erdosproblems.com/99",
                            },
                        ]
                    }
                ),
                encoding="utf-8",
            )
            (oma_cache / "data" / "sources" / "curated.json").write_text("[]", encoding="utf-8")
            (oma_cache / "data" / "sources" / "stackexchange.json").write_text("[]", encoding="utf-8")
            (oma_cache / "data" / "status_overrides.json").write_text(json.dumps({"entries": []}), encoding="utf-8")
            (oma_cache / "data" / "settled_elsewhere" / "qa_opg_arxiv.json").write_text(
                json.dumps({"entries": {"opg-1": {"reason": "Proved in paper"}}}),
                encoding="utf-8",
            )

            out = root / "out"
            out.mkdir()
            with patch("build._fetch_erdos_problems_yaml", side_effect=AssertionError("sync=False must stay offline")):
                ext_list, _cols, metrics, _kourovka = build_external_collections(
                    out=out,
                    oma_cache=oma_cache,
                    fc_open_now=100,
                    fc_flagged=0,
                    sync=False,
                    erdos_statuses={"99": "claimed"},
                )

            ext_rows = {row["id"]: row for row in ext_list}
            self.assertEqual(ext_rows["opg-1"]["oma_override"], "solved")
            self.assertEqual(ext_rows["erdos-99"]["oma_override"], "claimed")
            self.assertEqual(metrics["external_targets"], 2)
            self.assertEqual(metrics["external_unflagged"], 0)

    def test_arxiv_categories_and_cap_cover_expanded_math_areas(self):
        self.assertEqual(len(ARXIV_CATEGORIES), 30)
        self.assertEqual(ARXIV_CATEGORIES, tuple(ALL_MATH_ARXIV_CATEGORIES.keys()))
        self.assertNotIn("math.GM", ARXIV_CATEGORIES)
        self.assertNotIn("math.HO", ARXIV_CATEGORIES)
        self.assertEqual(ARXIV_MAX_ENTRIES, 400)
        self.assertGreaterEqual(ARXIV_REQUEST_PAUSE, 3.0)

        now = datetime.datetime(2026, 12, 1, 0, 0, tzinfo=datetime.timezone.utc)
        seen_cats = []
        pauses = []

        def fake_fetcher(url):
            cat = next(c for c in ARXIV_CATEGORIES if c in url)
            seen_cats.append(cat)
            idx = ARXIV_CATEGORIES.index(cat)
            entries_xml = "\n".join(
                f"""  <entry>
    <id>http://arxiv.org/abs/2611.{idx + 10}{n:03d}v1</id>
    <published>2026-11-28T12:00:00Z</published>
    <title>Open problem {n} in {cat}</title>
    <summary>We formulate an open problem in {cat}.</summary>
    <arxiv:primary_category term="{cat}"/>
  </entry>"""
                for n in range(20)
            )
            return (
                '<?xml version="1.0" encoding="UTF-8"?>\n'
                '<feed xmlns="http://www.w3.org/2005/Atom" xmlns:arxiv="http://arxiv.org/schemas/atom">\n'
                f"{entries_xml}\n</feed>"
            )

        rows = load_arxiv_open_problems(now=now, fetcher=fake_fetcher, sleep=pauses.append)
        self.assertEqual(seen_cats, list(ARXIV_CATEGORIES))
        self.assertEqual(len(pauses), len(ARXIV_CATEGORIES) - 1)
        self.assertTrue(all(p == ARXIV_REQUEST_PAUSE for p in pauses))
        self.assertEqual(len(rows), ARXIV_MAX_ENTRIES)
        self.assertEqual({row["area"] for row in rows}, set(ARXIV_CATEGORIES))

    def test_arxiv_filter_rejects_named_plural_participial_and_title_verdict_solutions(self):
        feed = """<?xml version="1.0" encoding="UTF-8"?>
<feed xmlns="http://www.w3.org/2005/Atom" xmlns:arxiv="http://arxiv.org/schemas/atom">
  <entry>
    <id>http://arxiv.org/abs/2611.38062v1</id>
    <published>2026-11-28T12:00:00Z</published>
    <title>Unimodality of the $q$-super Catalan polynomials</title>
    <summary>We prove Allen's conjecture that the $q$-super Catalan polynomial is unimodal for all nonnegative integers $m,n$.</summary>
    <arxiv:primary_category term="math.CO"/>
  </entry>
  <entry>
    <id>http://arxiv.org/abs/2611.36940v1</id>
    <published>2026-11-28T11:00:00Z</published>
    <title>Discrepancy of words and twenty-two conjectures of Kimberling</title>
    <summary>We settle all $22$ conjectures: $19$ are true and $3$ are false.</summary>
    <arxiv:primary_category term="math.NT"/>
  </entry>
  <entry>
    <id>http://arxiv.org/abs/2611.38230v1</id>
    <published>2026-11-28T10:00:00Z</published>
    <title>Genus monotonicity for numerical semigroups</title>
    <summary>We prove that $n_{g+1} \\ge n_g$ for every integer $g \\ge 0$, establishing the weak monotonicity form of the Bras-Amorós conjecture.</summary>
    <arxiv:primary_category term="math.CO"/>
  </entry>
  <entry>
    <id>http://arxiv.org/abs/2611.26905v1</id>
    <published>2026-11-28T09:00:00Z</published>
    <title>The Strong AJ Conjecture for Hyperbolic Prime Knots is False</title>
    <summary>The strong AJ conjecture relates two invariants of a knot in $S^3$.</summary>
    <arxiv:primary_category term="math.GT"/>
  </entry>
  <entry>
    <id>http://arxiv.org/abs/2611.37744v1</id>
    <published>2026-11-28T08:00:00Z</published>
    <title>Kitaoka's Conjecture on universal quadratic forms is true</title>
    <summary>We prove the classification of totally real number fields, settling a conjecture by Kitaoka from the early 1990s.</summary>
    <arxiv:primary_category term="math.NT"/>
  </entry>
  <entry>
    <id>http://arxiv.org/abs/2611.40575v1</id>
    <published>2026-11-28T07:00:00Z</published>
    <title>Exponential and graphic counterexamples to Sinclair's front-loading conjecture</title>
    <summary>We study a family of simple $2$-connected graphs whose cycle matroids violate Sinclair's front-loading conjecture.</summary>
    <arxiv:primary_category term="math.CO"/>
  </entry>
  <entry>
    <id>http://arxiv.org/abs/2611.40262v1</id>
    <published>2026-11-28T06:00:00Z</published>
    <title>Some bounds on the number of integer points in a ball or on a sphere</title>
    <summary>As a consequence, we resolve an open question of Mazo and Odlyzko.</summary>
    <arxiv:primary_category term="math.NT"/>
  </entry>
  <entry>
    <id>http://arxiv.org/abs/2611.37649v1</id>
    <published>2026-11-28T05:00:00Z</published>
    <title>Graph reductions and the topology of flag complexes</title>
    <summary>These three graphs disprove the acyclicity assertion of Conjecture 14. The graph of order $14$ and its extension disprove the remaining assertion and Conjecture 15.</summary>
    <arxiv:primary_category term="math.CO"/>
  </entry>
  <entry>
    <id>http://arxiv.org/abs/2611.29175v2</id>
    <published>2026-11-28T04:00:00Z</published>
    <title>Is every knot a three-way deadlock? Counterexamples and a universality conjecture for the segment number</title>
    <summary>We show that previous expectations fail and disprove the earlier lower bound conjecture. These results lead us to conjecture that every non-trivial knot has segment number three.</summary>
    <arxiv:primary_category term="math.GT"/>
  </entry>
  <entry>
    <id>http://arxiv.org/abs/2611.15599v1</id>
    <published>2026-11-28T03:00:00Z</published>
    <title>Covering numbers of metric spaces</title>
    <summary>We propose and provide evidence for the following conjecture: covering numbers are supermultiplicative. We prove an infinitesimal version of the conjecture for Finsler manifolds.</summary>
    <arxiv:primary_category term="math.MG"/>
  </entry>
  <entry>
    <id>http://arxiv.org/abs/2611.37797v1</id>
    <published>2026-11-28T02:00:00Z</published>
    <title>On the inverse Galois problem for domination polynomials</title>
    <summary>Realizing a nontrivial finite group of odd order would disprove the conjecture of Oboudi.</summary>
    <arxiv:primary_category term="math.CO"/>
  </entry>
</feed>"""

        now = datetime.datetime(2026, 12, 1, 0, 0, tzinfo=datetime.timezone.utc)
        parsed = parse_arxiv_open_problems(
            feed,
            default_category="math.CO",
            cutoff=now - datetime.timedelta(days=45),
        )
        self.assertEqual(
            [row["id"] for row in parsed],
            ["arxiv-2611.29175", "arxiv-2611.15599", "arxiv-2611.37797"],
        )


def _write_valid_unified_bundle(directory: Path, atlas_path: Path, problem_id: str = "demo-problem"):
    rows = [
        {
            "id": problem_id,
            "title": "Demo Frontier",
            "field": "math.CO",
            "tier": "frontier",
            "status": "open",
            "verification": "paper",
            "attention": "active",
            "origin": "curated",
            "boundary": "Open for n >= 10",
            "evidence": "Proved for n < 10",
            "evidence_date": "2026-11-30",
            "verified_at": "2026-12-01",
            "source_url": "https://arxiv.org/abs/2611.00001",
            "drift": "current",
            "drift_hits": "0",
            "drift_checked_at": "2026-12-01T00:00:00Z",
            "drift_note": "",
            "truth_mines_path": "",
        }
    ]
    write_problems_csv(directory / "problems.csv", rows)
    write_landscape_csv(directory / "landscape.csv", build_landscape_rows(rows))
    write_json_atomic(
        directory / "meta.json",
        {
            "collections": [],
            "generated_at": "2026-12-01T00:00:00Z",
            "mode": "ours-only",
            "recall": {"caught": 1, "total": 1, "cases": []},
            "sources": {"venue_health": {}, "venue_health_summary": {"ok": 0, "fallback": 0, "degraded": 0}},
            "totals": {"problems": len(rows)},
        },
    )
    atlas_path.write_text('<!DOCTYPE html><script id="atlas-data">{}</script>', encoding="utf-8")


class RefreshScriptTests(unittest.TestCase):
    def test_build_command_modes(self):
        full_cmd = build_command("full", Path("/tmp/out"), mentions_budget=900, drift_limit=120)
        self.assertIn("-u", full_cmd)
        self.assertIn("--targets", full_cmd)
        self.assertIn("--external-targets", full_cmd)
        self.assertIn("--mentions", full_cmd)
        self.assertIn("--drift", full_cmd)
        self.assertIn("--sources", full_cmd)
        self.assertEqual(full_cmd[full_cmd.index("--mentions-budget") + 1], "900")
        self.assertEqual(full_cmd[full_cmd.index("--drift-limit") + 1], "120")

        fast_cmd = build_command("fast", Path("/tmp/out"), drift_limit=50)
        self.assertIn("--external-targets", fast_cmd)
        self.assertNotIn("--mentions", fast_cmd)
        self.assertNotIn("--drift", fast_cmd)
        self.assertNotIn("--drift-limit", fast_cmd)

        mentions_cmd = build_command("mentions-only", Path("/tmp/out"), mentions_budget=600)
        self.assertIn("--mentions-only", mentions_cmd)
        self.assertEqual(mentions_cmd[mentions_cmd.index("--mentions-budget") + 1], "600")
        self.assertNotIn("--targets", mentions_cmd)

        ours_cmd = build_command("ours-only", Path("/tmp/out"))
        self.assertIn("--ours-only", ours_cmd)
        self.assertNotIn("--drift", ours_cmd)
        self.assertNotIn("--targets", ours_cmd)

        drift_cmd = build_command("drift-only", Path("/tmp/out"), drift_limit=50)
        self.assertIn("--ours-only", drift_cmd)
        self.assertIn("--drift", drift_cmd)
        self.assertNotIn("--targets", drift_cmd)
        self.assertEqual(drift_cmd[drift_cmd.index("--drift-limit") + 1], "50")

        atlas_cmd = build_command("atlas-only", Path("/tmp/out"))
        self.assertIn("--atlas-only", atlas_cmd)
        self.assertNotIn("--targets", atlas_cmd)

    def test_refresh_is_idempotent_and_respects_dry_run(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            out = root / "data"
            out.mkdir()
            atlas_out = root / "atlas.html"

            def fake_runner(cmd, check=True):
                staging = Path(cmd[cmd.index("--out") + 1])
                staged_atlas = Path(cmd[cmd.index("--atlas-out") + 1])
                _write_valid_unified_bundle(staging, staged_atlas, problem_id="p-123")

            dry = refresh(mode="ours-only", out_dir=out, atlas_out=atlas_out, dry_run=True, runner=fake_runner)
            self.assertTrue(dry["changed"])
            self.assertEqual(sorted(dry["changed_files"]), ["atlas.html", "landscape.csv", "meta.json", "problems.csv"])
            self.assertFalse((out / "problems.csv").exists())
            self.assertFalse(atlas_out.exists())

            first = refresh(mode="ours-only", out_dir=out, atlas_out=atlas_out, runner=fake_runner)
            self.assertTrue(first["changed"])
            self.assertEqual(read_csv(out / "problems.csv")[0]["id"], "p-123")
            self.assertTrue(atlas_out.is_file())

            second = refresh(mode="ours-only", out_dir=out, atlas_out=atlas_out, runner=fake_runner)
            self.assertFalse(second["changed"])
            self.assertEqual(second["changed_files"], [])

    def test_refresh_preserves_existing_data_when_validation_fails(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            out = root / "data"
            out.mkdir()
            atlas_out = root / "atlas.html"
            _write_valid_unified_bundle(out, atlas_out, problem_id="keep-55")

            def bad_runner(cmd, check=True):
                staging = Path(cmd[cmd.index("--out") + 1])
                staged_atlas = Path(cmd[cmd.index("--atlas-out") + 1])
                _write_valid_unified_bundle(staging, staged_atlas, problem_id="bad")
                (staging / "meta.json").write_text("{not valid json", encoding="utf-8")

            with self.assertRaises(RuntimeError):
                refresh(mode="ours-only", out_dir=out, atlas_out=atlas_out, runner=bad_runner)

            self.assertEqual(read_csv(out / "problems.csv")[0]["id"], "keep-55")
            self.assertEqual(list(root.glob(".frontier-map-staging-*")), [])
