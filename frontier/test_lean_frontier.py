import shutil
import unittest
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from frontier.__main__ import main
from frontier.lean_frontier import LeanFrontier, _default_frontier_source, load_frontier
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


if __name__ == "__main__":
    unittest.main()
