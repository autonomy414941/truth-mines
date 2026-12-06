"""Behavioral tests for deterministic experiments/ auto-discovery and curated repo-path resolution."""
from __future__ import annotations

import csv
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

import build
import frontiers
import venues

HERE = Path(__file__).resolve().parent


def _write_curated(path: Path, rows: list[dict[str, str]]) -> None:
    with path.open("w", newline="", encoding="utf-8") as handle:
        writer = csv.DictWriter(handle, list(frontiers.CURATED_FIELDS), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def _sample_curated_row(**overrides: str) -> dict[str, str]:
    evidence_date = overrides.get("evidence_date", "2026-12-02")
    base = {
        "id": "demo-problem",
        "title": "Demo Open Problem",
        "field": "math.CO",
        "tier": "frontier",
        "status": "bounded",
        "verification": "certificate",
        "attention": "ours",
        "boundary": "Open for n >= 12",
        "evidence": "Verified for n <= 11 in arXiv:2501.00001.",
        "evidence_date": evidence_date,
        "verified_at": evidence_date,
        "source_url": "https://arxiv.org/abs/2501.00001",
        "watch_query": '"Demo Open Problem"',
        "aliases": "",
    }
    base.update(overrides)
    return base


class DiscoverExperimentsTests(unittest.TestCase):
    def test_discover_returns_empty_when_experiments_dir_is_missing(self):
        with TemporaryDirectory() as tmp:
            self.assertEqual(build.discover_truth_mines_experiments(root=Path(tmp)), [])

    def test_discover_parses_readme_verifiers_companions_and_fallback(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            # TruthMines Lean modules (exact dir, prefix dir, unique .lean stem, short non-matching dir)
            (root / "TruthMines" / "DemoModule").mkdir(parents=True)
            (root / "TruthMines" / "DemoModule" / "Basic.lean").write_text("", encoding="utf-8")
            (root / "TruthMines" / "PartialPetrial").mkdir(parents=True)
            (root / "TruthMines" / "PartialPetrial" / "Main.lean").write_text("", encoding="utf-8")
            (root / "TruthMines" / "MultiComp").mkdir(parents=True)
            (root / "TruthMines" / "MultiComp" / "OutputProjections.lean").write_text("", encoding="utf-8")
            (root / "TruthMines" / "Short").mkdir(parents=True)

            # 1. Exact directory companion + README with badge, links, inline math, and verifier
            exp1 = root / "experiments" / "demo-module"
            exp1.mkdir(parents=True)
            (exp1 / "README.md").write_text(
                "# Bounds for `Demo` $k$-graphs\n\n"
                "![badge](https://example.org/b.svg)\n\n"
                "This [certificate](cert.json) proves $f(n) \\le 12$ for every finite graph.\n\n"
                "## Details\nIgnored later paragraph.\n",
                encoding="utf-8",
            )
            (exp1 / "verify_demo.py").write_text("print('ok')\n", encoding="utf-8")

            # 2. Prefix companion + display math block immediately following opening clause
            exp2 = root / "experiments" / "partial-petrial-trees"
            exp2.mkdir(parents=True)
            (exp2 / "README.md").write_text(
                "# Partial petrial trees\n\n"
                "For every finite tree, the certificates give\n\n"
                "$$\n0.5 \\le c \\le 0.7.\n$$\n",
                encoding="utf-8",
            )
            (exp2 / "certificate.json").write_text("{}\n", encoding="utf-8")

            # 3. Lean file stem companion + exploratory script without verifier
            exp3 = root / "experiments" / "output-projections"
            exp3.mkdir(parents=True)
            (exp3 / "README.md").write_text(
                "# Output projections\n\nExplores projections of quadratic circuits.\n",
                encoding="utf-8",
            )
            (exp3 / "search.py").write_text("", encoding="utf-8")

            # 4. No README + search.c only (must NOT count as verifier) + short prefix must NOT falsely match
            exp4 = root / "experiments" / "short-census-run"
            exp4.mkdir(parents=True)
            (exp4 / "search.c").write_text("int main(void) { return 0; }\n", encoding="utf-8")

            # 5. Nested verifier one directory level down
            exp5 = root / "experiments" / "nested-check"
            (exp5 / "src").mkdir(parents=True)
            (exp5 / "src" / "check_bounds.py").write_text("", encoding="utf-8")

            # 6. Hidden directory is ignored
            (root / "experiments" / ".scratch").mkdir(parents=True)

            discovered = build.discover_truth_mines_experiments(root=root)
            by_slug = {e.slug: e for e in discovered}
            self.assertEqual(
                [e.slug for e in discovered],
                [
                    "demo-module",
                    "nested-check",
                    "output-projections",
                    "partial-petrial-trees",
                    "short-census-run",
                ],
            )

            e1 = by_slug["demo-module"]
            self.assertEqual(e1.rel_path, "experiments/demo-module")
            self.assertEqual(e1.title, "Bounds for Demo k-graphs")
            self.assertEqual(e1.summary, r"This certificate proves f(n) \le 12 for every finite graph.")
            self.assertEqual(e1.field, "math.CO")
            self.assertTrue(e1.has_readme)
            self.assertTrue(e1.has_verifier)
            self.assertEqual(e1.companion_lean_path, "TruthMines/DemoModule")

            e2 = by_slug["partial-petrial-trees"]
            self.assertEqual(e2.companion_lean_path, "TruthMines/PartialPetrial")
            self.assertIn(r"0.5 \le c \le 0.7.", e2.summary)
            self.assertTrue(e2.has_verifier)

            e3 = by_slug["output-projections"]
            self.assertEqual(e3.companion_lean_path, "TruthMines/MultiComp")
            self.assertFalse(e3.has_verifier)

            e4 = by_slug["short-census-run"]
            self.assertEqual(e4.title, "Short Census Run")
            self.assertEqual(e4.summary, "")
            self.assertFalse(e4.has_readme)
            self.assertFalse(e4.has_verifier)
            self.assertEqual(e4.companion_lean_path, "")

            e5 = by_slug["nested-check"]
            self.assertTrue(e5.has_verifier)


class AssembleExperimentsIntegrationTests(unittest.TestCase):
    def test_curated_citations_cover_multiple_experiments_and_prefer_truth_mines_path(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "TruthMines" / "RadoDemo").mkdir(parents=True)
            for slug in ("foo", "foo-tightened", "rado-lower", "slug-matched-exp"):
                d = root / "experiments" / slug
                d.mkdir(parents=True)
                (d / "README.md").write_text(f"# {slug}\n\nGraph experiment for {slug}.\n", encoding="utf-8")

            curated_path = root / "curated.csv"
            _write_curated(
                curated_path,
                [
                    _sample_curated_row(
                        id="multi-exp-curated",
                        evidence=(
                            "Proved bounds in experiments/foo and refined in experiments/foo-tightened. "
                            "Ignoring missing experiments/nonexistent-dir."
                        ),
                    ),
                    _sample_curated_row(
                        id="lean-and-exp-curated",
                        evidence="Formalized in TruthMines/RadoDemo with certificate in experiments/rado-lower.",
                    ),
                    _sample_curated_row(
                        id="slug-matched-exp",
                        evidence="No explicit path written here.",
                    ),
                ],
            )
            curated = frontiers.load_curated_problems(curated_path)
            rows = build.assemble_problems(curated_entries=curated, root=root)
            by_id = {r["id"]: r for r in rows}

            self.assertEqual(len(rows), 3)
            self.assertEqual(by_id["multi-exp-curated"]["truth_mines_path"], "experiments/foo")
            self.assertIn("truth_mines", by_id["multi-exp-curated"]["origin"])
            self.assertEqual(by_id["lean-and-exp-curated"]["truth_mines_path"], "TruthMines/RadoDemo")
            self.assertIn("truth_mines", by_id["lean-and-exp-curated"]["origin"])
            self.assertEqual(by_id["slug-matched-exp"]["truth_mines_path"], "experiments/slug-matched-exp")
            self.assertIn("truth_mines", by_id["slug-matched-exp"]["origin"])
            for slug in ("foo", "foo-tightened", "rado-lower", "slug-matched-exp"):
                self.assertNotIn(f"experiment-{slug}", by_id)

    def test_companion_and_standalone_experiments_emit_valid_deterministic_catalog_rows(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "TruthMines" / "DemoModule").mkdir(parents=True)

            # Companion experiment (must NOT duplicate Lean module)
            comp = root / "experiments" / "demo-module"
            comp.mkdir(parents=True)
            (comp / "README.md").write_text("# Demo Module\n\nCompanion verifier.\n", encoding="utf-8")
            (comp / "verify.py").write_text("", encoding="utf-8")

            # Standalone verified experiment
            s_ver = root / "experiments" / "lattice-percolation"
            s_ver.mkdir(parents=True)
            (s_ver / "README.md").write_text(
                "# Exact bounds for lattice percolation\n\nRigorous bounds on site percolation threshold.\n",
                encoding="utf-8",
            )
            (s_ver / "verify.py").write_text("", encoding="utf-8")

            # Standalone exploratory census (README, no verifier)
            s_exp = root / "experiments" / "cubic-graph-census"
            s_exp.mkdir(parents=True)
            (s_exp / "README.md").write_text(
                "# Cubic graph spectral census\n\nExhaustive census of small cubic graphs.\n",
                encoding="utf-8",
            )
            (s_exp / "census.py").write_text("", encoding="utf-8")

            # Standalone bare directory (no README, no verifier)
            s_bare = root / "experiments" / "bare-draft"
            s_bare.mkdir(parents=True)

            curated_path = root / "curated.csv"
            _write_curated(curated_path, [_sample_curated_row(id="unrelated-curated")])
            curated = frontiers.load_curated_problems(curated_path)

            tm_questions = [
                {
                    "question": "TruthMines.DemoModule.MainProp",
                    "statement": "Main property holds",
                    "in_library": "Proved",
                    "keys": [],
                    "path": "TruthMines/DemoModule/Basic.lean",
                }
            ]

            rows1 = build.assemble_problems(curated_entries=curated, truth_mines_questions=tm_questions, root=root)
            rows2 = build.assemble_problems(curated_entries=curated, truth_mines_questions=tm_questions, root=root)
            self.assertEqual(rows1, rows2)

            by_id = {r["id"]: r for r in rows1}
            self.assertNotIn("experiment-demo-module", by_id)
            self.assertIn("TruthMines.DemoModule.MainProp", by_id)

            ver_row = by_id["experiment-lattice-percolation"]
            self.assertEqual(ver_row["tier"], "catalog")
            self.assertEqual(ver_row["status"], "bounded")
            self.assertEqual(ver_row["verification"], "certificate")
            self.assertEqual(ver_row["attention"], "ours")
            self.assertEqual(ver_row["origin"], "truth_mines")
            self.assertEqual(ver_row["truth_mines_path"], "experiments/lattice-percolation")
            self.assertIn(ver_row["field"], venues.ALL_MATH_ARXIV_CATEGORIES)
            self.assertEqual(
                ver_row["source_url"],
                "https://github.com/tomato414941/truth-mines/tree/main/experiments/lattice-percolation",
            )

            exp_row = by_id["experiment-cubic-graph-census"]
            self.assertEqual(exp_row["status"], "open")
            self.assertEqual(exp_row["verification"], "paper")
            self.assertEqual(exp_row["attention"], "ours")
            self.assertEqual(exp_row["origin"], "truth_mines")
            self.assertEqual(exp_row["field"], "math.CO")

            bare_row = by_id["experiment-bare-draft"]
            self.assertEqual(bare_row["status"], "open")
            self.assertEqual(bare_row["verification"], "none")
            self.assertEqual(bare_row["title"], "Bare Draft")
            self.assertEqual(bare_row["boundary"], "Bare Draft")

            for idx, row in enumerate(rows1, start=1):
                self.assertEqual(frontiers.validate_problem_row(row, idx), [])

            # Once a previously standalone experiment is cited in curated.csv, stale catalog rows drop offline
            _write_curated(
                curated_path,
                [_sample_curated_row(id="unrelated-curated", evidence="Now linked to experiments/lattice-percolation.")],
            )
            updated_curated = frontiers.load_curated_problems(curated_path)
            updated_rows = build.assemble_problems(
                curated_entries=updated_curated,
                truth_mines_questions=tm_questions,
                previous_problems=rows1,
                root=root,
            )
            updated_by_id = {r["id"]: r for r in updated_rows}
            self.assertNotIn("experiment-lattice-percolation", updated_by_id)
            self.assertEqual(updated_by_id["unrelated-curated"]["truth_mines_path"], "experiments/lattice-percolation")


class LiveRepositoryExperimentsInvariantTests(unittest.TestCase):
    def test_live_repo_curated_paths_and_zero_orphan_experiments(self):
        root = build.ROOT
        curated_entries = frontiers.load_curated_problems(HERE / "curated.csv")
        discovered = build.discover_truth_mines_experiments(root=root)
        experiments_by_slug = {exp.slug: exp for exp in discovered}

        real_exp_slugs = sorted(
            d.name for d in (root / "experiments").iterdir() if d.is_dir() and not d.name.startswith(".")
        )
        self.assertGreaterEqual(len(real_exp_slugs), 62)
        self.assertEqual([exp.slug for exp in discovered], real_exp_slugs)

        # Known companion Lean module pairings resolve cleanly without false matches
        expected_companions = {
            "alpern-rendezvous": "TruthMines/AlpernRendezvous",
            "ear-intersecting-triangulations": "TruthMines/EarIntersectingTriangulations",
            "few-gate-separations": "TruthMines/MultiplicativeComplexity",
            "hypercube-c6-turan": "TruthMines/HypercubeC6Turan",
            "output-projections": "TruthMines/MultiplicativeComplexity",
            "partial-petrial-trees": "TruthMines/PartialPetrial",
            "rado-modular-analogue": "TruthMines/RadoModular",
        }
        for slug, expected_lean in expected_companions.items():
            self.assertEqual(experiments_by_slug[slug].companion_lean_path, expected_lean)

        qs = build.questions()
        rows1 = build.assemble_problems(curated_entries=curated_entries, truth_mines_questions=qs, root=root)
        rows2 = build.assemble_problems(curated_entries=curated_entries, truth_mines_questions=qs, root=root)
        self.assertEqual(rows1, rows2)

        for idx, row in enumerate(rows1, start=1):
            self.assertEqual(frontiers.validate_problem_row(row, idx), [])

        by_id = {r["id"]: r for r in rows1}

        # Every formerly manually-mapped curated entry resolves to an existing TruthMines/ or experiments/ path
        expected_curated_linked = (
            "alpern-rendezvous-line",
            "based-simplices-r4-realization",
            "chromatic-number-of-r3",
            "green-21-rado-three-variable",
            "kalai-meagher-triangulations",
            "krzyz-conjecture",
            "kuperberg-quadrilateral-conjecture",
            "lefschetz-matrix-determinant-degree",
            "mcmullen-projective-convex",
            "neighbourly-four-simplices-s4",
            "opaque-forest-problem",
            "pemantle-kahn-winkler-forests",
            "rado-unit-disk-covering",
            "sheehan-uniquely-hamiltonian",
            "stochastic-voting-acyclicity",
            "transfer-krull-semirings",
        )
        for cid in expected_curated_linked:
            row = by_id[cid]
            rel = row["truth_mines_path"]
            self.assertTrue(
                rel.startswith(("TruthMines/", "experiments/")),
                msg=f"{cid} missing resolved truth_mines_path: {rel!r}",
            )
            self.assertTrue((root / rel).exists(), msg=f"{cid} resolved path does not exist: {rel!r}")
            self.assertIn("truth_mines", row["origin"])

        # Collect curated-covered experiment paths
        curated_covered_exps: set[str] = set()
        for entry in curated_entries:
            _primary, matched_exps = build.resolve_curated_truth_mines_paths(
                entry, root=root, experiments_by_slug=experiments_by_slug
            )
            curated_covered_exps.update(matched_exps)

        # Every single real experiments/*/ directory must be accounted for with 0 orphans
        orphans: list[str] = []
        for exp in discovered:
            in_curated = exp.rel_path in curated_covered_exps
            has_lean = bool(exp.companion_lean_path) and (root / exp.companion_lean_path).exists()
            standalone_row = by_id.get(f"experiment-{exp.slug}")
            if standalone_row is not None:
                self.assertEqual(standalone_row["truth_mines_path"], exp.rel_path)
                self.assertEqual(standalone_row["origin"], "truth_mines")
                self.assertEqual(standalone_row["attention"], "ours")
                if standalone_row["field"]:
                    self.assertIn(standalone_row["field"], venues.ALL_MATH_ARXIV_CATEGORIES)
            if not (in_curated or has_lean or standalone_row is not None):
                orphans.append(exp.slug)

        self.assertEqual(orphans, [], msg=f"Found orphan experiments: {orphans}")


if __name__ == "__main__":
    unittest.main()
