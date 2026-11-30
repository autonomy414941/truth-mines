#!/usr/bin/env python3
"""Tests for tools/verify_lean.py and tools/index_formal_conjectures.py."""

from __future__ import annotations

import json
import os
import pathlib
import stat
import subprocess
import tempfile
import textwrap
import unittest

import index_formal_conjectures as indexer
import verify_lean as verifier


def _write_fake_lean(directory: pathlib.Path, stdout_text: str, exit_code: int = 0) -> pathlib.Path:
    script = directory / "fake_lean.py"
    script.write_text(
        textwrap.dedent(
            f"""\
            #!/usr/bin/env python3
            import sys
            if "--version" in sys.argv:
                print("Lean (version 4.33.1, fake)")
                raise SystemExit(0)
            sys.stdout.write({stdout_text!r})
            raise SystemExit({exit_code})
            """
        ),
        encoding="utf-8",
    )
    script.chmod(script.stat().st_mode | stat.S_IXUSR)
    return script


class VerifyLeanTests(unittest.TestCase):
    def test_inspects_scoped_theorems_and_ignores_private_and_comments(self) -> None:
        source = textwrap.dedent(
            """\
            /-
            theorem commented_out : True := trivial
            /- nested theorem also_commented : True := trivial -/
            -/
            import Mathlib.Data.Nat.Prime.Basic
            -- theorem line_commented : True := trivial

            namespace QuadraticCircuits
            section Helpers
            private theorem helper : True := trivial
            @[simp] private theorem hidden_attr : True := trivial
            @[simp] theorem αResult : True := trivial
            theorem main_bound : True := trivial
            end Helpers
            lemma corollary.part_a : True := trivial
            theorem _root_.global_fact : True := trivial
            end QuadraticCircuits
            """
        )
        info = verifier.inspect_lean_source(source)
        self.assertEqual(info.imports, ("Mathlib.Data.Nat.Prime.Basic",))
        self.assertEqual(info.broad_imports, ())
        self.assertEqual(
            info.theorems,
            (
                "QuadraticCircuits.αResult",
                "QuadraticCircuits.main_bound",
                "QuadraticCircuits.corollary.part_a",
                "global_fact",
            ),
        )

    def test_rejects_broad_mathlib_import_unless_allowed(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            lean_file = root / "broad.lean"
            lean_file.write_text("public import Mathlib\ntheorem t : True := trivial\n", encoding="utf-8")
            fake_lean = _write_fake_lean(root, "'t' does not depend on any axioms\n")

            blocked = verifier.verify_file(lean_file, lean_bin=str(fake_lean), standalone=True)
            self.assertFalse(blocked.passed)
            self.assertEqual(blocked.broad_imports, ("Mathlib",))

            allowed = verifier.verify_file(
                lean_file,
                lean_bin=str(fake_lean),
                allow_broad_mathlib=True,
                standalone=True,
            )
            self.assertTrue(allowed.passed)
            self.assertEqual(allowed.axioms, {"t": []})

    def test_accepts_standard_axioms_and_rejects_sorry_or_compiler_axioms(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            lean_file = root / "sample.lean"
            lean_file.write_text("theorem ok : True := trivial\n", encoding="utf-8")

            good_lean = _write_fake_lean(
                root,
                "===TM_TYPE_START ok===\n"
                "@ok : True\n"
                "===TM_TYPE_END ok===\n"
                "'ok' depends on axioms: [propext, Classical.choice, Quot.sound]\n",
            )
            res_ok = verifier.verify_file(lean_file, lean_bin=str(good_lean), standalone=True)
            self.assertTrue(res_ok.passed)
            self.assertEqual(res_ok.types, {"ok": "@ok : True"})
            self.assertEqual(res_ok.axioms, {"ok": ["propext", "Classical.choice", "Quot.sound"]})

            sorry_lean = _write_fake_lean(
                root,
                "'ok' depends on axioms: [propext, sorryAx]\n",
            )
            res_sorry = verifier.verify_file(lean_file, lean_bin=str(sorry_lean), standalone=True)
            self.assertFalse(res_sorry.passed)
            self.assertEqual(res_sorry.disallowed_axioms, {"ok": ["sorryAx"]})

            native_lean = _write_fake_lean(
                root,
                "'ok' depends on axioms: [Lean.ofReduceBool, Lean.trustCompiler]\n",
            )
            res_native = verifier.verify_file(lean_file, lean_bin=str(native_lean), standalone=True)
            self.assertFalse(res_native.passed)
            self.assertEqual(
                res_native.disallowed_axioms,
                {"ok": ["Lean.ofReduceBool", "Lean.trustCompiler"]},
            )

    def test_rejects_file_without_public_theorems_by_default(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            lean_file = root / "defs_only.lean"
            lean_file.write_text("private theorem hidden : True := trivial\n", encoding="utf-8")
            fake_lean = _write_fake_lean(root, "")

            res = verifier.verify_file(lean_file, lean_bin=str(fake_lean), standalone=True)
            self.assertFalse(res.passed)

    def test_parses_multiline_wrapped_axiom_reports(self) -> None:
        long_name = (
            "TruthMines.MultiplicativeComplexity.OutputProjections."
            "qmcLe_six_modulo_direction"
        )
        primed_name = "TruthMines.AdjacentDivisors.kthPrimorial_twelve_div_primeCounting'_eight"
        wrapped = (
            f"'{long_name}' depends on axioms: [propext,\n"
            " Classical.choice,\n"
            " Quot.sound]\n"
            f"'{primed_name}' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
            "'short_fact'' does not depend on any axioms\n"
        )
        parsed = verifier.parse_axiom_output(wrapped)
        self.assertEqual(
            parsed,
            {
                long_name: ["propext", "Classical.choice", "Quot.sound"],
                primed_name: ["propext", "Classical.choice", "Quot.sound"],
                "short_fact'": [],
            },
        )


class IndexFormalConjecturesTests(unittest.TestCase):
    def test_parses_multiline_attributes_namespaces_ams_and_sorry(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            target = root / "FormalConjectures" / "ErdosProblems" / "sample.lean"
            target.parent.mkdir(parents=True)
            target.write_text(
                textwrap.dedent(
                    """\
                    module
                    public import FormalConjecturesUtil
                    @[expose] public section
                    namespace Arxiv.«2211.10788»

                    /--
                    @[category research open, AMS 99]
                    theorem inside_docstring : True := sorry
                    -/
                    @[category research open, question, AMS 11 5]
                    theorem conjecture.part_a : True := by
                      sorry

                    @[category research solved,
                      AMS 5,
                      formal_proof using lean4 at "https://example.invalid/proof"]
                    theorem already_settled : True := by
                      trivial

                    theorem unrelated_untagged : True := by
                      sorry

                    end Arxiv.«2211.10788»
                    """
                ),
                encoding="utf-8",
            )

            open_records = indexer.index_repository(root, category="research open")
            self.assertEqual(len(open_records), 1)
            rec = open_records[0]
            self.assertEqual(rec.source, "ErdosProblems")
            self.assertEqual(rec.declaration, "Arxiv.«2211.10788».conjecture.part_a")
            self.assertTrue(rec.is_question)
            self.assertEqual(rec.ams, (11, 5))
            self.assertTrue(rec.has_sorry)

            all_records = indexer.index_repository(root, category="all")
            self.assertEqual(len(all_records), 2)
            self.assertFalse(all_records[1].has_sorry)

            ams11 = indexer.index_repository(root, category="all", ams_code=11)
            self.assertEqual([r.declaration for r in ams11], ["Arxiv.«2211.10788».conjecture.part_a"])

            summary = indexer.summarize(all_records)
            self.assertEqual(summary["statements"], 2)
            self.assertEqual(summary["files"], 1)
            self.assertEqual(summary["by_category"], {"research open": 1, "research solved": 1})

    def test_records_upstream_repo_and_commit_provenance(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            target = root / "FormalConjectures" / "OEIS" / "251758.lean"
            target.parent.mkdir(parents=True)
            target.write_text(
                "namespace OeisA251758\n"
                "@[category research open, question, AMS 11]\n"
                "theorem conjecture : True := by sorry\n"
                "end OeisA251758\n",
                encoding="utf-8",
            )
            subprocess.run(["git", "-C", str(root), "init", "-q"], check=True)
            subprocess.run(["git", "-C", str(root), "config", "user.email", "test@example.invalid"], check=True)
            subprocess.run(["git", "-C", str(root), "config", "user.name", "Test"], check=True)
            subprocess.run(
                [
                    "git",
                    "-C",
                    str(root),
                    "remote",
                    "add",
                    "origin",
                    "https://token-user:secret-pass@github.com/google-deepmind/formal-conjectures.git",
                ],
                check=True,
            )
            subprocess.run(["git", "-C", str(root), "add", "."], check=True)
            subprocess.run(["git", "-C", str(root), "commit", "-q", "-m", "init"], check=True)
            head_sha = subprocess.check_output(
                ["git", "-C", str(root), "rev-parse", "HEAD"], text=True
            ).strip()

            records = indexer.index_repository(root)
            self.assertEqual(len(records), 1)
            self.assertEqual(
                records[0].source_repo,
                "https://github.com/google-deepmind/formal-conjectures.git",
            )
            self.assertEqual(records[0].source_commit, head_sha)

            summary = indexer.summarize(records)
            self.assertEqual(
                summary["source_repo"],
                "https://github.com/google-deepmind/formal-conjectures.git",
            )
            self.assertEqual(summary["source_commit"], head_sha)

            overridden = indexer.index_repository(
                root,
                source_repo="https://example.invalid/custom.git",
                source_commit="0123456789abcdef",
            )
            self.assertEqual(overridden[0].source_repo, "https://example.invalid/custom.git")
            self.assertEqual(overridden[0].source_commit, "0123456789abcdef")

            # Mutate the working tree without committing: default indexing reads git HEAD's tree,
            # while --working-tree reads disk and drops HEAD's source_commit.
            target.write_text(
                "namespace OeisA251758\n"
                "@[category research open, question, AMS 11]\n"
                "theorem localClaim : True := by sorry\n"
                "end OeisA251758\n",
                encoding="utf-8",
            )
            from_head = indexer.index_repository(root)
            self.assertEqual([r.declaration for r in from_head], ["OeisA251758.conjecture"])
            self.assertEqual(from_head[0].source_commit, head_sha)

            from_worktree = indexer.index_repository(root, working_tree=True)
            self.assertEqual([r.declaration for r in from_worktree], ["OeisA251758.localClaim"])
            self.assertIsNone(from_worktree[0].source_commit)


if __name__ == "__main__":
    unittest.main()
