import json
import shutil
import unittest
from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import MagicMock, patch

from frontier.__main__ import main
from frontier.lean_frontier import (
    LeanFrontier,
    _default_frontier_source,
    load_frontier,
    load_static_frontier,
)
from frontier.ranker import Evidence, Investigation, Literal
from tools.check_prior_art import PriorArtHit, PriorArtReport, VenueResult


LEAN_BUILD = Path(__file__).resolve().parents[1] / ".lake/build/lib/lean"


class LeanFrontierTest(unittest.TestCase):
    def test_rejects_a_misspelled_prerequisite(self):
        claim = Literal("Fixture.Claim")
        registry = LeanFrontier((claim.statement,), ())
        method = Investigation("prove-claim", claim, 1, frozenset({Literal("Fixture.Claimm")}))

        with self.assertRaises(ValueError):
            registry.rank((method,))

    @unittest.skipUnless(
        shutil.which("lake") and (LEAN_BUILD / "TruthMines/Frontier.olean").is_file(),
        "requires built TruthMines.Frontier",
    )
    def test_uses_checked_proofs_and_refutations_from_lean(self):
        registry = load_frontier("""
import TruthMines.Frontier

namespace Fixture

@[open_question] def Proved : Prop := True
@[open_question] def Refuted : Prop := False
@[open_question, search_keys "published name" "別名"] def Open : Prop := True
@[open_question] def HasSorry : Prop := True
@[open_question] def HasAxiom : Prop := True

theorem established : Proved := trivial
theorem disproved : ¬ Refuted := id
theorem incomplete : HasSorry := by sorry
axiom assumed : HasAxiom
theorem fromAssumption : HasAxiom := assumed

end Fixture
""")
        self.assertEqual(
            set(registry.claims),
            {"Fixture.Proved", "Fixture.Refuted", "Fixture.Open", "Fixture.HasSorry", "Fixture.HasAxiom"},
        )
        self.assertEqual(set(registry.evidence), {
            Evidence(Literal("Fixture.Proved"), "Fixture.established"),
            Evidence(Literal("Fixture.Refuted", False), "Fixture.disproved"),
        })
        self.assertEqual(registry.search_keys["Fixture.Open"], ("published name", "別名"))
        self.assertEqual(registry.search_keys["Fixture.Proved"], ())
        methods = (
            Investigation("revisit-refuted", Literal("Fixture.Refuted"), 1),
            Investigation(
                "refute-open", Literal("Fixture.Open", False), 2,
                frozenset({Literal("Fixture.Refuted", False)}),
            ),
            Investigation("prove-open", Literal("Fixture.Open"), 3),
        )
        frontier = registry.rank(methods)
        statuses = {status.question.name: status for status in frontier.questions}
        self.assertTrue(statuses["Fixture.Proved"].supported)
        self.assertTrue(statuses["Fixture.Refuted"].refuted)
        self.assertEqual(statuses["Fixture.Refuted"].refutations, (
            Evidence(Literal("Fixture.Refuted", False), "Fixture.disproved"),
        ))
        self.assertFalse(statuses["Fixture.Open"].supported or statuses["Fixture.Open"].refuted)
        self.assertEqual(tuple(item.investigation for item in frontier.candidates), methods[1:])
        self.assertEqual(frontier.candidates[0].would_complete, ("Fixture.Open",))

    def test_default_frontier_source_imports_all_leaf_modules(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "TruthMines" / "PkgA").mkdir(parents=True)
            (root / "TruthMines" / "PkgB").mkdir(parents=True)
            (root / "TruthMines" / "Frontier.lean").write_text("", encoding="utf-8")
            (root / "TruthMines" / "PkgA" / "Defs.lean").write_text("", encoding="utf-8")
            (root / "TruthMines" / "PkgA" / "Questions.lean").write_text(
                "/- header comment -/\nimport TruthMines.Frontier\npublic import TruthMines.PkgA.Defs\n"
                "\n/-- Mention `import TruthMines.PkgB.Main` in a docstring. -/\n"
                "theorem ok : True := trivial\n",
                encoding="utf-8",
            )
            (root / "TruthMines" / "PkgB" / "Main.lean").write_text("", encoding="utf-8")
            source = _default_frontier_source(root)
            self.assertEqual(
                source.splitlines(),
                [
                    "import TruthMines.Frontier",
                    "import TruthMines.PkgA.Questions",
                    "import TruthMines.PkgB.Main",
                ],
            )

    @unittest.skipUnless(
        shutil.which("lake") and (LEAN_BUILD / "TruthMines/AdjacentDivisors/Questions.olean").is_file(),
        "requires built TruthMines",
    )
    def test_loads_the_current_project_frontier(self):
        registry = load_frontier()
        claim = Literal("TruthMines.AdjacentDivisors.LeastPreimageEightPrimorialQuotient")
        proof = "TruthMines.AdjacentDivisors.leastPreimageEightPrimorialQuotient_proved"
        self.assertIn(claim.statement, registry.claims)
        self.assertIn(Evidence(claim, proof), registry.evidence)


class StaticFrontierTest(unittest.TestCase):
    def test_scans_namespaces_comments_search_keys_and_decl_kinds(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            pkg = root / "TruthMines" / "SamplePkg"
            pkg.mkdir(parents=True)
            (root / "TruthMines" / "Frontier.lean").write_text("", encoding="utf-8")
            (pkg / "Questions.lean").write_text(
                """
import TruthMines.Frontier

-- @[open_question] def FakeLineComment : Prop := True
/-
  @[open_question] def FakeBlockComment : Prop := True
  /- nested block comment with @[open_question] def FakeNested : Prop := True -/
  still inside outer block comment: @[open_question] def FakeAfterNested : Prop := True
-/
/--
  Docstring quoting `@[open_question] def FakeDocstring : Prop := True`
  and an unbalanced quote " inside a docstring.
-/
def quotedAttr : String := "@[open_question] def FakeInString : Prop := True"

namespace TruthMines.SamplePkg

@[open_question]
def PlainDef : Prop := True

@[open_question,
  search_keys
    "multi-line key"
    "escaped \\"quote\\" key"
    "別名"]
abbrev KeyedAbbrev : Prop := True

@[search_keys "stacked key"]
@[open_question]
structure StructClaim : Prop where
  ok : True

namespace Inner
section Helper
@[open_question] inductive IndClaim : Prop | intro
end Helper

@[open_question] theorem ThmClaim : Prop := True
end Inner

@[open_question] def AfterInner : Prop := True

end SamplePkg

@[open_question] def InTruthMinesOnly : Prop := True

end TruthMines

@[open_question] def TopLevelClaim : Prop := True
""",
                encoding="utf-8",
            )
            snapshot = load_static_frontier(root)
            self.assertTrue(snapshot.static)
            self.assertEqual(
                snapshot.claims,
                (
                    "TopLevelClaim",
                    "TruthMines.InTruthMinesOnly",
                    "TruthMines.SamplePkg.AfterInner",
                    "TruthMines.SamplePkg.Inner.IndClaim",
                    "TruthMines.SamplePkg.Inner.ThmClaim",
                    "TruthMines.SamplePkg.KeyedAbbrev",
                    "TruthMines.SamplePkg.PlainDef",
                    "TruthMines.SamplePkg.StructClaim",
                ),
            )
            self.assertEqual(snapshot.evidence, ())
            self.assertEqual(
                snapshot.search_keys["TruthMines.SamplePkg.KeyedAbbrev"],
                ("multi-line key", 'escaped "quote" key', "別名"),
            )
            self.assertEqual(snapshot.search_keys["TruthMines.SamplePkg.StructClaim"], ("stacked key",))
            self.assertEqual(snapshot.search_keys["TruthMines.SamplePkg.PlainDef"], ())

    def test_detects_proved_refuted_open_and_excludes_sorry_and_axioms(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            pkg = root / "TruthMines" / "DemoPkg"
            other = root / "TruthMines" / "OtherPkg"
            pkg.mkdir(parents=True)
            other.mkdir(parents=True)
            (root / "TruthMines" / "Frontier.lean").write_text("", encoding="utf-8")
            (pkg / "Questions.lean").write_text(
                """
import TruthMines.Frontier

namespace TruthMines.DemoPkg

@[open_question] def ProvedLocal : Prop := True
@[open_question] def ProvedQualified : Prop := True
@[open_question] def ProvedSeparateFile : Prop := True
@[open_question] def ProvedCrossPkg : Prop := True
@[open_question] def RefutedSymbol : Prop := False
@[open_question] def RefutedNot : Prop := False
@[open_question] def StillOpen : Prop := True
@[open_question] def HasSorry : Prop := True
@[open_question] def HasAdmit : Prop := True
@[open_question] def HasAxiom : Prop := True
@[open_question] def SorryInCommentOnly : Prop := True
@[open_question] def ParametrizedOnly : Prop := True
@[open_question] def ConflictingClaim : Prop := True

theorem provedLocal_ok : ProvedLocal := trivial
lemma provedQualified_ok : TruthMines.DemoPkg.ProvedQualified := trivial
theorem refutedSymbol_ok : ¬ RefutedSymbol := id
theorem refutedNot_ok : Not (TruthMines.DemoPkg.RefutedNot) := id

theorem incomplete_sorry : HasSorry := by
  sorry

theorem incomplete_admit : HasAdmit := by
  admit

axiom bogus : HasAxiom
theorem uses_axiom : HasAxiom := bogus

theorem clean_with_comment : SorryInCommentOnly := by
  -- sorry in a comment does not taint the proof
  /- axiom bogus in a block comment does not taint either -/
  exact trivial

theorem needs_arg (n : Nat) : ParametrizedOnly := trivial

theorem conflict_pos : ConflictingClaim := trivial
theorem conflict_neg : ¬ ConflictingClaim := id

end TruthMines.DemoPkg
""",
                encoding="utf-8",
            )
            (pkg / "Proofs.lean").write_text(
                """
namespace TruthMines.DemoPkg
theorem provedInOtherFile : ProvedSeparateFile := trivial
end TruthMines.DemoPkg
""",
                encoding="utf-8",
            )
            (other / "FollowUp.lean").write_text(
                """
import TruthMines.DemoPkg.Questions

namespace TruthMines.OtherPkg
theorem crossPkgProof : TruthMines.DemoPkg.ProvedCrossPkg := trivial
end TruthMines.OtherPkg
""",
                encoding="utf-8",
            )

            snapshot = load_static_frontier(root)
            self.assertTrue(snapshot.static)
            self.assertEqual(
                set(snapshot.evidence),
                {
                    Evidence(Literal("TruthMines.DemoPkg.ProvedLocal"), "TruthMines.DemoPkg.provedLocal_ok"),
                    Evidence(
                        Literal("TruthMines.DemoPkg.ProvedQualified"),
                        "TruthMines.DemoPkg.provedQualified_ok",
                    ),
                    Evidence(
                        Literal("TruthMines.DemoPkg.ProvedSeparateFile"),
                        "TruthMines.DemoPkg.provedInOtherFile",
                    ),
                    Evidence(
                        Literal("TruthMines.DemoPkg.ProvedCrossPkg"),
                        "TruthMines.OtherPkg.crossPkgProof",
                    ),
                    Evidence(
                        Literal("TruthMines.DemoPkg.RefutedSymbol", False),
                        "TruthMines.DemoPkg.refutedSymbol_ok",
                    ),
                    Evidence(
                        Literal("TruthMines.DemoPkg.RefutedNot", False),
                        "TruthMines.DemoPkg.refutedNot_ok",
                    ),
                    Evidence(
                        Literal("TruthMines.DemoPkg.SorryInCommentOnly"),
                        "TruthMines.DemoPkg.clean_with_comment",
                    ),
                },
            )
            # Conflicting evidence is dropped cleanly so ranking succeeds.
            frontier = snapshot.rank(())
            statuses = {status.question.name: status for status in frontier.questions}
            for open_name in (
                "TruthMines.DemoPkg.StillOpen",
                "TruthMines.DemoPkg.HasSorry",
                "TruthMines.DemoPkg.HasAdmit",
                "TruthMines.DemoPkg.HasAxiom",
                "TruthMines.DemoPkg.ParametrizedOnly",
                "TruthMines.DemoPkg.ConflictingClaim",
            ):
                self.assertFalse(statuses[open_name].supported or statuses[open_name].refuted, open_name)

    def test_load_frontier_static_fallback_respects_flag_and_olean_presence(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            pkg = root / "TruthMines" / "Pkg"
            pkg.mkdir(parents=True)
            (root / "TruthMines" / "Frontier.lean").write_text("", encoding="utf-8")
            (pkg / "Questions.lean").write_text(
                "import TruthMines.Frontier\n"
                "namespace TruthMines.Pkg\n"
                "@[open_question] def Q : Prop := True\n"
                "end TruthMines.Pkg\n",
                encoding="utf-8",
            )

            # With allow_static_fallback=True and missing .olean, never invokes lake.
            with (
                patch("frontier.lean_frontier._REPO_ROOT", root),
                patch("frontier.lean_frontier.subprocess.run") as mock_run,
            ):
                snap = load_frontier(allow_static_fallback=True)
                mock_run.assert_not_called()
            self.assertTrue(snap.static)
            self.assertEqual(snap.claims, ("TruthMines.Pkg.Q",))

            # With allow_static_fallback=False (default), invokes lake even when .olean is absent.
            fake_payload = json.dumps([{"claim": "TruthMines.Pkg.Q", "proofs": [], "search_keys": []}])
            fake_stdout = json.dumps({"severity": "information", "data": f"truth-mines-frontier {fake_payload}"})
            completed = MagicMock(returncode=0, stdout=fake_stdout, stderr="")
            with (
                patch("frontier.lean_frontier._REPO_ROOT", root),
                patch("frontier.lean_frontier.subprocess.run", return_value=completed) as mock_run,
            ):
                snap = load_frontier()
                mock_run.assert_called_once()
            self.assertFalse(snap.static)
            self.assertEqual(snap.claims, ("TruthMines.Pkg.Q",))

            # Once Frontier.olean and all leaf .olean files exist, allow_static_fallback=True uses lake.
            olean_root = root / ".lake" / "build" / "lib" / "lean" / "TruthMines"
            (olean_root / "Pkg").mkdir(parents=True)
            (olean_root / "Frontier.olean").write_bytes(b"")
            (olean_root / "Pkg" / "Questions.olean").write_bytes(b"")
            with (
                patch("frontier.lean_frontier._REPO_ROOT", root),
                patch("frontier.lean_frontier.subprocess.run", return_value=completed) as mock_run,
            ):
                snap = load_frontier(allow_static_fallback=True)
                mock_run.assert_called_once()
            self.assertFalse(snap.static)


class FrontierCliTest(unittest.TestCase):
    def test_shows_recorded_mentions_for_open_questions(self):
        open_claim = "Fixture.Open"
        proved = Literal("Fixture.Proved")
        snapshot = LeanFrontier(
            (open_claim, proved.statement, "Fixture.Unmatched"),
            (Evidence(proved, "Fixture.established"),),
            {
                open_claim: ("quadratic-mc-gap", "quadratic Boolean maps"),
                proved.statement: ("quadratic-mc-gap",),
                "Fixture.Unmatched": ("unknown",),
            },
        )
        with TemporaryDirectory() as directory:
            mentions = Path(directory) / "mentions.csv"
            for available in (True, False):
                with self.subTest(mentions_available=available):
                    if available:
                        mentions.write_text(
                            "key,where,title,date,link\n"
                            "quadratic-mc-gap,my-name-is-yu/math,circuit result,,https://example.com/a\n"
                            "quadratic Boolean maps,my-name-is-yu/math,circuit result,,https://example.com/a\n"
                            "quadratic-mc-gap,xennygrimmato/math,related result,,https://example.com/b\n"
                            "unrelated,other/math,unrelated result,,https://example.com/c\n",
                            encoding="utf-8",
                        )
                    else:
                        mentions.unlink()
                    output = StringIO()
                    with (
                        patch("sys.argv", ["frontier", "--lean"]),
                        patch("frontier.__main__.MENTIONS_CSV", mentions),
                        patch("frontier.__main__.load_frontier", return_value=snapshot),
                        redirect_stdout(output),
                    ):
                        self.assertEqual(main(), 0)
                    expected = ["open Fixture.Open"]
                    if available:
                        expected.append(
                            "  outside: 2 recorded mentions for quadratic-mc-gap, quadratic Boolean maps "
                            "(my-name-is-yu/math, xennygrimmato/math)"
                        )
                    expected.extend(["proved Fixture.Proved by Fixture.established", "open Fixture.Unmatched"])
                    self.assertEqual(output.getvalue().splitlines(), expected)

    def test_reports_hits_and_signals_incomplete_searches(self):
        claim = "Fixture.Claim"
        hit = PriorArtHit("github_code", claim, "Earlier proof", "https://example.com/proof")
        for status, exit_code in (("ok", 0), ("error", 2), ("skipped", 2)):
            with self.subTest(venue_status=status):
                report = PriorArtReport(
                    checked_at="2026-11-30T00:00:00Z",
                    upstream_repo="owner/repo",
                    queries=(),
                    declarations=(claim,),
                    constants=(),
                    excluded_repos=(),
                    status="hits_found",
                    venues=(
                        VenueResult("github_code", "ok", (claim,), (hit,)),
                        VenueResult("palomar", status, (claim,), ()),
                    ),
                )
                output = StringIO()
                with (
                    patch("sys.argv", ["frontier", "--prior-art", claim]),
                    patch("frontier.__main__.load_frontier", return_value=LeanFrontier((claim,), ())),
                    patch("frontier.__main__.run_prior_art_check", return_value=report),
                    redirect_stdout(output),
                ):
                    self.assertEqual(main(), exit_code)
                self.assertIn("[Earlier proof](https://example.com/proof)", output.getvalue())
                self.assertIn(f"| `palomar` | `{status}` |", output.getvalue())

    def test_emits_static_notice_on_stderr_and_keeps_stdout_clean(self):
        snapshot = LeanFrontier(
            ("Fixture.Open", "Fixture.Proved"),
            (Evidence(Literal("Fixture.Proved"), "Fixture.ok"),),
            static=True,
        )
        stdout = StringIO()
        stderr = StringIO()
        with (
            patch("sys.argv", ["frontier", "--lean"]),
            patch("frontier.__main__.load_frontier", return_value=snapshot) as mock_load,
            redirect_stdout(stdout),
            redirect_stderr(stderr),
        ):
            self.assertEqual(main(), 0)
        mock_load.assert_called_once_with(allow_static_fallback=True)
        self.assertEqual(
            stderr.getvalue().strip(),
            "# static scan (compiled .olean build incomplete; pass --checked to require kernel verification)",
        )
        self.assertEqual(
            stdout.getvalue().splitlines(),
            ["open Fixture.Open", "proved Fixture.Proved by Fixture.ok"],
        )

    def test_open_only_filters_out_proved_and_refuted_claims(self):
        snapshot = LeanFrontier(
            ("Fixture.Open", "Fixture.Proved", "Fixture.Refuted"),
            (
                Evidence(Literal("Fixture.Proved"), "Fixture.ok"),
                Evidence(Literal("Fixture.Refuted", False), "Fixture.nope"),
            ),
            {"Fixture.Open": ("shared-key",)},
            static=False,
        )
        with TemporaryDirectory() as directory:
            mentions = Path(directory) / "mentions.csv"
            mentions.write_text(
                "key,where,title,date,link\n"
                "shared-key,org/repo,related note,,https://example.com/1\n",
                encoding="utf-8",
            )
            stdout = StringIO()
            stderr = StringIO()
            with (
                patch("sys.argv", ["frontier", "--lean", "--open-only"]),
                patch("frontier.__main__.MENTIONS_CSV", mentions),
                patch("frontier.__main__.load_frontier", return_value=snapshot),
                redirect_stdout(stdout),
                redirect_stderr(stderr),
            ):
                self.assertEqual(main(), 0)
            self.assertEqual(stderr.getvalue(), "")
            self.assertEqual(
                stdout.getvalue().splitlines(),
                [
                    "open Fixture.Open",
                    "  outside: 1 recorded mention for shared-key (org/repo)",
                ],
            )

    def test_checked_disables_static_fallback_and_validates_modes(self):
        snapshot = LeanFrontier(("Fixture.Open",), (), static=False)
        stdout = StringIO()
        stderr = StringIO()
        with (
            patch("sys.argv", ["frontier", "--lean", "--checked"]),
            patch("frontier.__main__.load_frontier", return_value=snapshot) as mock_load,
            redirect_stdout(stdout),
            redirect_stderr(stderr),
        ):
            self.assertEqual(main(), 0)
        mock_load.assert_called_once_with(allow_static_fallback=False)
        self.assertEqual(stderr.getvalue(), "")
        self.assertEqual(stdout.getvalue().splitlines(), ["open Fixture.Open"])

        for bad_argv in (
            ["frontier", "--checked"],
            ["frontier", "--open-only"],
            ["frontier", "--prior-art", "Fixture.Open", "--open-only"],
        ):
            with self.subTest(argv=bad_argv):
                err = StringIO()
                with (
                    patch("sys.argv", bad_argv),
                    redirect_stderr(err),
                    self.assertRaises(SystemExit) as ctx,
                ):
                    main()
                self.assertNotEqual(ctx.exception.code, 0)


if __name__ == "__main__":
    unittest.main()
