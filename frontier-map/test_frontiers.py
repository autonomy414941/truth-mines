"""Behavioral tests for curated.csv, unified problems.csv, drift detection, meta.json, atlas.py, and live dataset invariants."""
from __future__ import annotations

import csv
import datetime
import json
import shutil
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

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
        "evidence_date": "2025-01-15",
        "source_url": "https://arxiv.org/abs/2501.00001",
        "watch_query": '"Demo Open Conjecture"',
        "aliases": "Demo.conjecture; opg-demo-conjecture",
    }
    base.update(overrides)
    return base


class CuratedSchemaTests(unittest.TestCase):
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
            self.assertEqual(entries[1].source_url, "")

    def test_load_curated_problems_rejects_duplicates_bad_enums_and_missing_url(self):
        cases = [
            ("duplicate id", [_sample_curated_row(id="dup"), _sample_curated_row(id="DUP")]),
            ("invalid field", [_sample_curated_row(field="math.GM")]),
            ("invalid tier", [_sample_curated_row(tier="catalog")]),
            ("invalid status", [_sample_curated_row(status="partially_settled")]),
            ("invalid verification", [_sample_curated_row(verification="sat_lrat")]),
            ("invalid attention", [_sample_curated_row(attention="crowded_swarm")]),
            ("invalid date", [_sample_curated_row(evidence_date="2026-02-30")]),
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


class UnifiedProblemsAndDriftTests(unittest.TestCase):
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
        atlas_path = HERE / "atlas.html"

        # Exactly the 4 unified data files exist in data/
        actual_data_files = sorted(p.name for p in data_dir.iterdir() if p.is_file())
        self.assertEqual(actual_data_files, ["landscape.csv", "mentions.csv", "meta.json", "problems.csv"])

        # Staging validator passes cleanly on live data + atlas.html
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


if __name__ == "__main__":
    unittest.main()
