"""Regression tests for the inactive dual-layout readers."""

import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from check_concepts import inventory_from_audit, read_graph, validate_index
from check_submission import check_lean_static_text
from lean_targets import build_groups, package_name, select_targets
from verify_lean import build_claim_audit_data, merge_claim_audit_fragments, render_claim_audit_markdown, verify_files


OWNER = "TruthMines.Analysis.Moments"
PREFIX = OWNER.replace(".", "/")
S, P, T = (f"{PREFIX}/{f}.lean" for f in ("Statement", "Proof/Step", "Theorem"))
CLAIM = OWNER + ".Claim.bound"
THM = OWNER + ".bound"


class Readers(unittest.TestCase):
    def write(self, rel, text):
        path = self.root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.write(S, f"module\n@[expose] public section\ndef {CLAIM} : Prop := True\n")
        self.write(P, f"module\npublic import {OWNER}.Statement\npublic theorem step : {CLAIM} := trivial\n")
        self.write(T, f"module\npublic import {OWNER}.Statement\nimport {OWNER}.Proof.Step\n"
                      f"public theorem {THM} : {CLAIM} := step\n")
        self.graph = read_graph(self.root)
        self.rows = [dict(file=file, passed=True, mode="lake-compiled", errors=[],
                          claim_bodies=bodies, theorems=thms)
                     for file, bodies, thms in [(S, {CLAIM: "True"}, []), (P, {}, ["step"]),
                                                (T, {THM: "True"}, [THM])]]
        self.inventory = inventory_from_audit(self.graph, self.rows)
        self.pin = dict(schema_version=1, id="moments", title="Moments",
                        questions=[dict(module=OWNER+".Statement", claim=CLAIM, role="law")],
                        methods=[dict(module=OWNER+".Proof.Step")],
                        sources=[dict(kind="repository", url="https://example.org/a", locator="1")])

    def test_production_still_closed(self):
        self.assertTrue(any(f.severity == "error" for f in check_lean_static_text("module\n", S)))

    def test_header_fails_closed(self):
        for bad in ["import all Mathlib.Init", "meta import Mathlib.Init", "import\nMathlib.Init",
                    "import TruthMines.Analysis.Moments.Theorem", "axiom bad : False"]:
            self.write(S, "module\n" + bad)
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                read_graph(self.root)

    def test_planner_pairs_without_invalidating_other_statements(self):
        self.write("TruthMines/Analysis/Use/Statement.lean", f"module\npublic import {OWNER}.Statement\n")
        self.assertEqual(package_name(P), "Analysis/Moments")
        self.assertEqual(package_name("TruthMines/Results/Old/Statement.lean"), "Results/Old")
        groups = build_groups([S, P, T, "TruthMines/Analysis/Use/Statement.lean"])
        self.assertEqual([name for name, _ in groups], [PREFIX, "TruthMines/Analysis/Use"])
        plan = select_targets(self.root, [P])
        self.assertEqual(set(plan.files), {S, T, P})
        (self.root / S).unlink()
        with self.assertRaisesRegex(ValueError, "Incomplete concept"):
            select_targets(self.root, [P])

    def test_missing_duplicate_or_wrong_evidence(self):
        for rows in [self.rows[:-1], self.rows * 2, [*self.rows[:-1], dict(self.rows[-1], theorems=[])],
                     [*self.rows[:-1], dict(self.rows[-1], mode="lake-source")]]:
            with self.assertRaises(ValueError):
                inventory_from_audit(self.graph, rows)

    def test_downstream_report_preserves_concept_identity(self):
        data = build_claim_audit_data(self.rows, changed_files=[P], downstream_files=[S, T])
        view = render_claim_audit_markdown(data)
        self.assertIn(PREFIX, view)
        self.assertNotIn("TruthMines/Results/Analysis", view)
        claim = data["results_packages"][0]["claims"][0]
        self.assertEqual(claim["claim_name"], CLAIM)
        self.assertEqual(claim["theorem_name"], THM)
        self.assertTrue(claim["proved"])

    def test_audit_reconciles_across_shards(self):
        part1, part2 = self.root / "a.json", self.root / "b.json"
        part1.write_text(json.dumps(dict(changed=[P], downstream=[T], results=self.rows[1:])))
        part2.write_text(json.dumps(dict(changed=[], downstream=[S], results=[self.rows[0]])))
        data = merge_claim_audit_fragments([part1, part2])
        self.assertIn(PREFIX, render_claim_audit_markdown(data))
        with self.assertRaisesRegex(ValueError, "Missing compiled pair"):
            merge_claim_audit_fragments([part1])
        with self.assertRaisesRegex(ValueError, "Duplicate concept result"):
            merge_claim_audit_fragments([part1, part2, part2])

    def test_index_and_invalidations(self):
        target = "landmarks/moments.json"
        self.write(target, json.dumps(self.pin))
        self.assertEqual(validate_index(self.root, self.graph, self.inventory, set()), 1)
        for delta in [dict(related=["absent"]), dict(schema_version=True), dict(credits=[]),
                      dict(methods=[dict(module=OWNER+".Proof.Removed")]), dict(questions=[]),
                      dict(papers=["papers/../README.md"]), dict(sources=[])]:
            self.write(target, json.dumps({**self.pin, **delta}))
            with self.subTest(delta=delta), self.assertRaises(ValueError):
                validate_index(self.root, self.graph, self.inventory, set())
        self.write(target, '{"id":"moments",' + json.dumps(self.pin)[1:])
        with self.assertRaisesRegex(ValueError, "Duplicate JSON"):
            validate_index(self.root, self.graph, self.inventory, set())
        (self.root / target).unlink()
        with self.assertRaisesRegex(ValueError, "Missing pins"):
            validate_index(self.root, self.graph, self.inventory, set())

    @unittest.skipUnless(shutil.which("lean") and shutil.which("lake"), "Lean and Lake required")
    def test_real_compiled_and_source_roles(self):
        self.write("lakefile.toml", 'name = "probe"\n[[lean_lib]]\nname = "TruthMines"\nglobs = ["TruthMines.+"]\n')
        self.write("lean-toolchain", (Path(__file__).resolve().parents[1] / "lean-toolchain").read_text())
        bad = "TruthMines.Analysis.Wrong"
        self.write("TruthMines/Analysis/Wrong/Statement.lean",
                   f"module\n@[expose] public section\ndef {bad}.Claim.bound : Prop := True\n"
                   f"theorem {bad}.helper : True := trivial\n")
        self.write("TruthMines/Analysis/Wrong/Theorem.lean",
                   f"module\npublic import {bad}.Statement\npublic theorem {bad}.bound : True := trivial\n")
        build = subprocess.run(["lake", "build", OWNER+".Theorem", bad+".Theorem"], cwd=self.root,
                               capture_output=True, text=True, timeout=120)
        self.assertEqual(build.returncode, 0, build.stdout + build.stderr)
        paths = [self.root / rel for rel in [S, T, "TruthMines/Analysis/Wrong/Statement.lean",
                                             "TruthMines/Analysis/Wrong/Theorem.lean"]]
        for compiled in (True, False):
            with self.subTest(compiled=compiled):
                rows = verify_files(paths, compiled=compiled, require_compiled=compiled)
                self.assertEqual([r.passed for r in rows], [True, True, False, False],
                                 [r.errors for r in rows])
                self.assertIn(CLAIM, rows[0].claim_bodies)
                self.assertIn(THM, rows[1].claim_bodies)
                self.assertIn("Proof declaration", str(rows[2].errors))
                self.assertIn("exact type", str(rows[3].errors))
