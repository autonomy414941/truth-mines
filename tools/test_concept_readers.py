"""Regression tests for the dual-layout admission."""

import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from check_concepts import inventory_from_audit, read_graph, validate_index
from check_submission import check_lean_static_text, resolve_targets, run_submission_checks
from concept_contract import audit_digest, pinned_claims
import concept_import_probe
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

    def test_admission_and_mixed_change(self):
        subprocess.run(["git", "init", "-q"], cwd=self.root, check=True)
        self.write("landmarks/moments.json", json.dumps(self.pin))
        self.write("TruthMines/Results/Old/Statement.lean", "module\n")
        self.write("TruthMines/Results/Old/Solution.lean", "module\nimport TruthMines.Results.Old.Statement\n")
        legacy = "TruthMines/Results/Old/Helper.lean"
        self.write(legacy, "module\n")
        targets = resolve_targets(self.root, [P, legacy])
        report = run_submission_checks(self.root, targets)
        self.assertTrue(report.passed, report.errors)
        self.write(legacy, f"module\nimport {OWNER}.Proof.Step\n")
        self.assertFalse(run_submission_checks(self.root, targets).passed)
        self.assertTrue(check_lean_static_text(f"module\nimport {OWNER}.Theorem\n", legacy))
        self.assertTrue(check_lean_static_text("module\n", PREFIX + "/Junk.lean"))

    def test_index_only_and_delete_only_select_both_roots(self):
        pin = "landmarks/moments.json"
        self.write(pin, json.dumps(self.pin))
        for changed, deleted in [([pin], []), ([], [pin])]:
            self.assertEqual(set(select_targets(self.root, changed, deleted).files), {S, T})

    def test_revision_and_plan_reconciliation(self):
        self.write("landmarks/moments.json", json.dumps(self.pin))
        refs = dict(head="head", tree="tree", base="base")
        digest = audit_digest([P, S, T], pinned_claims(self.root), refs)
        path = self.root / "part.json"
        part = dict(changed=[P], downstream=[S, T], results=self.rows, smoke_only=False,
                    version=1, revision=refs)

        def merge(**updates):
            path.write_text(json.dumps({**part, **updates}))
            return merge_claim_audit_fragments([path], expected_concepts=digest)

        self.assertEqual(merge()["concept_audit"]["revision"], refs)
        with self.assertRaises(ValueError):
            merge_claim_audit_fragments([], expected_concepts=digest)
        for update in [dict(version=2), dict(smoke_only=True), dict(results=self.rows[::2]),
                       dict(changed=[], results=self.rows[::2]),
                       *[dict(revision={**refs, key: "stale"}) for key in refs]]:
            with self.subTest(update=update), self.assertRaises(ValueError):
                merge(**update)
        self.pin["questions"][0]["claim"] = OWNER + ".Claim.other"
        self.write("landmarks/moments.json", json.dumps(self.pin))
        digest = audit_digest([P, S, T], pinned_claims(self.root), refs)
        with self.assertRaises(ValueError):
            merge()

    @unittest.skipUnless(shutil.which("lean"), "Lean required")
    def test_instance_and_simp_visibility(self):
        concept_import_probe.main()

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

    def test_markdown_summarizes_unchanged_passing_downstream_concepts(self):
        alpha_owner = "TruthMines.Algebra.Alpha"
        alpha_prefix = alpha_owner.replace(".", "/")
        alpha_s, alpha_t = f"{alpha_prefix}/Statement.lean", f"{alpha_prefix}/Theorem.lean"
        zeta_owner = "TruthMines.Topology.Zeta"
        zeta_prefix = zeta_owner.replace(".", "/")
        zeta_s, zeta_t = f"{zeta_prefix}/Statement.lean", f"{zeta_prefix}/Theorem.lean"
        huge_body = " ∧ ".join(f"(Nat.succ {i} = {i + 1})" for i in range(400))
        rows = [
            dict(file=alpha_s, passed=True, mode="lake-compiled", errors=[],
                 claim_bodies={f"{alpha_owner}.Claim.big": huge_body}, theorems=[]),
            dict(file=alpha_t, passed=True, mode="lake-compiled", errors=[],
                 claim_bodies={f"{alpha_owner}.big": huge_body}, theorems=[f"{alpha_owner}.big"]),
            dict(file=zeta_s, passed=True, mode="lake-compiled", errors=[],
                 claim_bodies={f"{zeta_owner}.Claim.main": "True"}, theorems=[]),
            dict(file=zeta_t, passed=True, mode="lake-compiled", errors=[],
                 claim_bodies={f"{zeta_owner}.main": "True"}, theorems=[f"{zeta_owner}.main"]),
        ]
        # Changed late-alphabet concept must render in full without being truncated behind unchanged concepts.
        data = build_claim_audit_data(rows, changed_files=[zeta_s, zeta_t], downstream_files=[alpha_s, alpha_t])
        view = render_claim_audit_markdown(data, max_bytes=2000)
        self.assertIn(f"### `{zeta_prefix}/`", view)
        self.assertIn(f"{zeta_owner}.main", view)
        self.assertIn("## Unchanged Downstream Packages (All Passed)", view)
        self.assertIn(f"`{alpha_prefix}/`", view)
        self.assertNotIn("Truncated to 2000 bytes", view)

        # A failing unchanged downstream concept must still render in full detail.
        failing_rows = [
            dict(rows[0], passed=False, errors=["audit failed"]),
            rows[1], rows[2], rows[3],
        ]
        fail_data = build_claim_audit_data(
            failing_rows, changed_files=[zeta_s, zeta_t], downstream_files=[alpha_s, alpha_t]
        )
        fail_view = render_claim_audit_markdown(fail_data)
        self.assertIn(f"### `{alpha_prefix}/`", fail_view)
        self.assertIn("audit failed", fail_view)
        self.assertLess(fail_view.index(f"### `{zeta_prefix}/`"), fail_view.index(f"### `{alpha_prefix}/`"))

        # Metadata-only PR (changed_files=[]) still renders downstream concepts in full.
        meta_data = build_claim_audit_data(rows[:2], changed_files=[], downstream_files=[alpha_s, alpha_t])
        meta_view = render_claim_audit_markdown(meta_data)
        self.assertIn(f"### `{alpha_prefix}/`", meta_view)
        self.assertNotIn("## Unchanged Downstream Packages (All Passed)", meta_view)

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

    def test_audit_renders_pr_head_and_rejects_mismatched_pr_head(self):
        self.write("landmarks/moments.json", json.dumps(self.pin))
        inv = pinned_claims(self.root)
        part1, part2 = self.root / "a.json", self.root / "b.json"
        rev = dict(base="base111", head="merge222", pr_head="pr333", tree="tree444")
        digest = audit_digest([P, S, T], inv, rev)
        part1.write_text(json.dumps(dict(version=1, revision=rev, smoke_only=False,
                                         changed=[P], downstream=[T], results=self.rows[1:])))
        part2.write_text(json.dumps(dict(version=1, revision=rev, smoke_only=False,
                                         changed=[], downstream=[S], results=[self.rows[0]])))
        data = merge_claim_audit_fragments([part1, part2], expected_concepts=digest)
        view = render_claim_audit_markdown(data)
        self.assertIn("Verified PR head `pr333` (merge commit `merge222`) against `base111`, tree `tree444`.", view)
        same_rev = dict(base="base111", head="pr333", pr_head="pr333", tree="tree444")
        same_digest = audit_digest([P, S, T], inv, same_rev)
        part1.write_text(json.dumps(dict(version=1, revision=same_rev, smoke_only=False,
                                         changed=[P], downstream=[T], results=self.rows[1:])))
        part2.write_text(json.dumps(dict(version=1, revision=same_rev, smoke_only=False,
                                         changed=[], downstream=[S], results=[self.rows[0]])))
        same_view = render_claim_audit_markdown(
            merge_claim_audit_fragments([part1, part2], expected_concepts=same_digest)
        )
        self.assertIn("Verified head `pr333` against `base111`, tree `tree444`.", same_view)
        part2.write_text(json.dumps(dict(version=1, revision={**rev, "pr_head": "other999"}, smoke_only=False,
                                         changed=[], downstream=[S], results=[self.rows[0]])))
        with self.assertRaisesRegex(ValueError, "Invalid or stale audit fragment"):
            merge_claim_audit_fragments([part1, part2], expected_concepts=digest)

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
        good_ind = "TruthMines.Analysis.InductivePred"
        self.write("TruthMines/Analysis/InductivePred/Statement.lean",
                   f"module\n@[expose] public section\n"
                   f"inductive {good_ind}.Reach : Nat → Prop\n"
                   f"  | base : {good_ind}.Reach 0\n"
                   f"  | step {{n : Nat}} : {good_ind}.Reach n → {good_ind}.Reach (n + 1)\n"
                   f"def {good_ind}.Claim.reachable : Prop := {good_ind}.Reach 1\n")
        self.write("TruthMines/Analysis/InductivePred/Theorem.lean",
                   f"module\npublic import {good_ind}.Statement\n"
                   f"public theorem {good_ind}.reachable : {good_ind}.Claim.reachable := .step .base\n")
        self.write("TruthMines/Analysis/Wrong/Statement.lean",
                   f"module\n@[expose] public section\ndef {bad}.Claim.bound : Prop := True\n"
                   f"def {bad}.hidden : {bad}.Claim.bound := trivial\n"
                   f"theorem {bad}.helper : True := trivial\n")
        self.write("TruthMines/Analysis/Wrong/Theorem.lean",
                   f"module\npublic import {bad}.Statement\npublic theorem {bad}.bound : True := trivial\n")
        leaked = "TruthMines/Analysis/Wrong/Proof/Leak.lean"
        self.write(leaked, f"module\npublic import {OWNER}.Proof.Step\n")
        build = subprocess.run(["lake", "build", OWNER+".Theorem", good_ind+".Theorem", bad+".Theorem", bad+".Proof.Leak"], cwd=self.root,
                               capture_output=True, text=True, timeout=120)
        self.assertEqual(build.returncode, 0, build.stdout + build.stderr)
        paths = [self.root / rel for rel in [S, T, "TruthMines/Analysis/Wrong/Statement.lean",
                                             "TruthMines/Analysis/Wrong/Theorem.lean", leaked,
                                             "TruthMines/Analysis/InductivePred/Statement.lean",
                                             "TruthMines/Analysis/InductivePred/Theorem.lean"]]
        for compiled in (True, False):
            with self.subTest(compiled=compiled):
                rows = verify_files(paths, compiled=compiled, require_compiled=compiled)
                self.assertEqual([r.passed for r in rows], [True, True, False, False, False, True, True],
                                 [r.errors for r in rows])
                self.assertIn(CLAIM, rows[0].claim_bodies)
                self.assertIn(THM, rows[1].claim_bodies)
                self.assertIn("Proof declaration", str(rows[2].errors))
                self.assertIn("Proof-valued definition", str(rows[2].errors))
                self.assertIn("exact type", str(rows[3].errors))
                self.assertIn("Disallowed concept import", str(rows[4].errors))
