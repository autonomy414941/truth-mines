import TruthMines.Frontier
import TruthMines.ErdosGyarfasPowerTwoCycles.DyadicSubdivisionDensity

/-!
# Frontier Questions: The Erdős–Gyárfás Power-of-Two Cycle Conjecture

Registers the Erdős–Gyárfás Power-of-Two Cycle Conjecture (Erdős Problem #64, 1995):
every nonempty finite simple graph of minimum degree at least `3` contains a cycle whose
length is a power of two (`2 ^ k` for some `k ≥ 2`), together with the kernel-verified
small-order verification (`n < 10`) and the exact logical equivalence reducing the full
conjecture to ruling out counterexamples in the sub-double edge-density regime
`109 * |E(G)| + 290 ≤ 209 * n`.
-/

namespace TruthMines.ErdosGyarfasPowerTwoCycles

/-- **The Erdős–Gyárfás Conjecture (1995, Erdős Problem #64)**:
every nonempty finite simple graph `G` of minimum degree at least `3` contains a cycle whose
length is a power of two (`2 ^ k` for some `k ≥ 2`). -/
@[open_question, search_keys "Erdős–Gyárfás conjecture" "power of two" "Erdős Problem 64"]
def ErdosGyarfasConjecture : Prop :=
  ∀ (n : ℕ) (_ : 0 < n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (∀ v : Fin n, 3 ≤ G.degree v) → HasPowerOfTwoCycle G

/-- Unconditional verification of the Erdős–Gyárfás Conjecture for all graphs of order `1 ≤ n < 10`
(in fact producing a `4`-cycle). -/
theorem erdosGyarfas_holds_for_order_lt_ten {n : ℕ} (hpos : 0 < n) (hlt : n < 10)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmin : ∀ v : Fin n, 3 ≤ G.degree v) :
    HasPowerOfTwoCycle G := by
  have : Nonempty (Fin n) := ⟨⟨0, hpos⟩⟩
  by_contra hno
  have hno4 : ¬ HasFourCycle G := fun h4 => hno (hasFourCycle_imp_hasPowerOfTwoCycle h4)
  have h10 := cFourFree_minDegree_three_card_ge_ten hno4 hmin
  rw [Fintype.card_fin] at h10
  omega

/-- Exact logical equivalence between `ErdosGyarfasConjecture` and the non-existence of any
counterexample satisfying the sub-double edge-density bound `109 * |E(G)| + 290 ≤ 209 * n`
and the sharpened `C₄`-free degeneracy ceilings `|L₂| ≤ 2h - 5` (`h ≥ 6`) and `3h + 5 ≤ n`
(`h ≥ 6 ∨ n ≥ 20`). -/
theorem erdosGyarfasConjecture_iff_no_sub_double_counterexample :
    ErdosGyarfasConjecture ↔
    ¬ ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (inst : DecidableRel G.Adj),
        let _ : DecidableRel G.Adj := inst
        IsErdosGyarfasCounterexample G ∧
        10 ≤ n ∧
        109 * G.edgeFinset.card + 290 ≤ 209 * n ∧
        (6 ≤ (highDegVerts G).card →
          (lowDegTwo G).card ≤ 2 * (highDegVerts G).card - 5 ∧
          109 * G.edgeFinset.card + 483 ≤ 209 * n) ∧
        (6 ≤ (highDegVerts G).card ∨ 20 ≤ n →
          3 * (highDegVerts G).card + 5 ≤ n ∧
          2 * n + 5 ≤ 3 * (lowDegVerts G).card) :=
  erdosGyarfas_iff_no_sub_double_counterexample

end TruthMines.ErdosGyarfasPowerTwoCycles
