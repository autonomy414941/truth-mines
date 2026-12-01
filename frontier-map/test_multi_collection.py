import csv
import datetime
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from build import (
    ARXIV_COLLECTION,
    ARXIV_SOURCE_REGISTRY,
    COLLECTION_FIELDS,
    COLLECTION_LINKS,
    EXTERNAL_TARGET_FIELDS,
    build_external_collections,
    extract_external_targets,
    load_arxiv_open_problems,
    load_oma_status_overrides,
    parse_arxiv_open_problems,
    read_csv,
    summarize_collections,
)
from refresh import EXPECTED_HEADERS, build_command, refresh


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
        )
        by_id = {row["id"]: row for row in rows}

        self.assertEqual(set(by_id), {"erdos-671", "wp-riemann-hypothesis", "wpc-log-rank", "mo-201"})
        self.assertEqual(by_id["erdos-671"]["collection"], "Erdős Problems (not formalized)")
        self.assertEqual(by_id["wp-riemann-hypothesis"]["oma_override"], "solved")
        self.assertEqual(by_id["wpc-log-rank"]["collection"], "Curated conjectures")
        self.assertEqual(by_id["wpc-log-rank"]["oma_override"], "open")
        self.assertEqual(by_id["mo-201"]["collection"], "MathOverflow (top open)")
        self.assertEqual(by_id["mo-201"]["area"], "nt.number-theory")
        self.assertEqual(rows, sorted(rows, key=lambda r: (r["collection"], r["id"])))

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
            figures, totals = build_external_collections(
                out=out,
                oma_cache=oma_cache,
                fc_open_now=100,
                fc_flagged=5,
                sync=False,
            )
            ext_rows = read_csv(out / "external-targets.csv")
            col_rows = read_csv(out / "collections.csv")

            self.assertEqual(len(ext_rows), 2)
            self.assertEqual(list(ext_rows[0].keys()), list(EXTERNAL_TARGET_FIELDS))
            self.assertEqual(len(col_rows), 3)
            self.assertEqual(list(col_rows[0].keys()), list(COLLECTION_FIELDS))
            self.assertEqual(totals, {"external_targets": 2, "external_unflagged": 1})
            self.assertEqual({row[0]: row[2] for row in figures}, {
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
            with (out / "external-targets.csv").open("w", newline="", encoding="utf-8") as handle:
                writer = csv.DictWriter(handle, EXTERNAL_TARGET_FIELDS, lineterminator="\n")
                writer.writeheader()
                writer.writerow(
                    {
                        "id": "arxiv-2611.38356",
                        "collection": ARXIV_COLLECTION,
                        "title": "Previously fetched paper",
                        "area": "math.CO",
                        "url": "https://arxiv.org/abs/2611.38356",
                        "oma_override": "",
                        "source_registry": ARXIV_SOURCE_REGISTRY,
                    }
                )

            with (
                patch("build._fetch_arxiv_feed", side_effect=OSError("offline")),
                patch("build.time.sleep"),
            ):
                build_external_collections(
                    out=out,
                    oma_cache=oma_cache,
                    fc_open_now=100,
                    fc_flagged=0,
                    sync=False,
                    open_pr_names={"arxiv-2611.38356"},
                    include_arxiv=True,
                )

            ext_rows = read_csv(out / "external-targets.csv")
            self.assertEqual(len(ext_rows), 1)
            self.assertEqual(ext_rows[0]["id"], "arxiv-2611.38356")
            self.assertEqual(ext_rows[0]["oma_override"], "claimed")


def _write_valid_mentions_only_bundle(directory: Path, open_now: int = 100):
    files = {
        "sources.csv": [["own_questions", "Truth Mines", "1", ""]],
        "totals.csv": [["open_now", str(open_now)]],
        "ours.csv": [["Q", "Stmt", "Open", "K", "0", "", "Checked"]],
        "recall.csv": [["Event", "2026-11-30", "Yes", "K"]],
    }
    for name, rows in files.items():
        with (directory / name).open("w", newline="", encoding="utf-8") as handle:
            writer = csv.writer(handle)
            writer.writerow(EXPECTED_HEADERS[name])
            writer.writerows(rows)


class RefreshScriptTests(unittest.TestCase):
    def test_build_command_modes(self):
        full_cmd = build_command("full", Path("/tmp/out"))
        self.assertIn("--targets", full_cmd)
        self.assertIn("--external-targets", full_cmd)
        self.assertIn("--mentions", full_cmd)
        self.assertIn("--sources", full_cmd)

        fast_cmd = build_command("fast", Path("/tmp/out"))
        self.assertIn("--external-targets", fast_cmd)
        self.assertNotIn("--mentions", fast_cmd)

        mentions_cmd = build_command("mentions-only", Path("/tmp/out"))
        self.assertIn("--mentions-only", mentions_cmd)
        self.assertNotIn("--targets", mentions_cmd)

    def test_refresh_is_idempotent_and_respects_dry_run(self):
        with TemporaryDirectory() as tmp:
            out = Path(tmp) / "data"
            out.mkdir()

            def fake_runner(cmd, check=True):
                staging = Path(cmd[cmd.index("--out") + 1])
                _write_valid_mentions_only_bundle(staging, open_now=123)

            dry = refresh(mode="mentions-only", out_dir=out, dry_run=True, runner=fake_runner)
            self.assertTrue(dry["changed"])
            self.assertEqual(sorted(dry["changed_files"]), ["ours.csv", "recall.csv", "sources.csv", "totals.csv"])
            self.assertFalse((out / "totals.csv").exists())

            first = refresh(mode="mentions-only", out_dir=out, runner=fake_runner)
            self.assertTrue(first["changed"])
            self.assertEqual(read_csv(out / "totals.csv"), [{"metric": "open_now", "value": "123"}])

            second = refresh(mode="mentions-only", out_dir=out, runner=fake_runner)
            self.assertFalse(second["changed"])
            self.assertEqual(second["changed_files"], [])

    def test_refresh_preserves_existing_data_when_validation_fails(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            out = root / "data"
            out.mkdir()
            _write_valid_mentions_only_bundle(out, open_now=55)

            def bad_runner(cmd, check=True):
                staging = Path(cmd[cmd.index("--out") + 1])
                (staging / "totals.csv").write_text("metric,value\nopen_now,not_an_int\n", encoding="utf-8")

            with self.assertRaises(RuntimeError):
                refresh(mode="mentions-only", out_dir=out, runner=bad_runner)

            self.assertEqual(read_csv(out / "totals.csv"), [{"metric": "open_now", "value": "55"}])
            self.assertEqual(list(root.glob(".frontier-map-staging-*")), [])
