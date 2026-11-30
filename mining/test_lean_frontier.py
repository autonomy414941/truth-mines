import shutil
import unittest
from pathlib import Path

from mining.frontier import Evidence, Investigation, Literal
from mining.lean_frontier import LeanFrontier, load_frontier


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

    @unittest.skipUnless(
        shutil.which("lake") and (LEAN_BUILD / "TruthMines.olean").is_file(),
        "requires built TruthMines",
    )
    def test_loads_the_current_project_frontier(self):
        registry = load_frontier()
        claim = Literal("TruthMines.AdjacentDivisors.LeastPreimageEightPrimorialQuotient")
        proof = "TruthMines.AdjacentDivisors.leastPreimageEightPrimorialQuotient_proved"
        self.assertIn(claim.statement, registry.claims)
        self.assertIn(Evidence(claim, proof), registry.evidence)


if __name__ == "__main__":
    unittest.main()
