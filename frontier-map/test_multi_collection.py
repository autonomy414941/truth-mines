import csv
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from build import (
    COLLECTION_FIELDS,
    EXTERNAL_TARGET_FIELDS,
    build_external_collections,
    extract_external_targets,
    load_oma_status_overrides,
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
