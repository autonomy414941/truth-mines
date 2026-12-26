module

public import TruthMines.Results.FourWellLaminateCompletion.Statement.Model

/-! Optimal support threshold for completion of finite laws with fixed-plane
corrections. All matrices are real, and all minors and both original row
means are prescribed. -/
@[expose] public noncomputable section
namespace TruthMines.Results.FourWellLaminateCompletion
namespace Claim

/-- Up to four labelled wells in any two-row matrix space: a nontrivial
completion of a law commuting with every minor exists precisely if there
is an eligible first pair; for at most three wells it always exists. -/
def fourWellCriterion : Prop :=
  ∀ (n k : ℕ) (A : Fin k → Mat n) (w : Fin k → ℝ) (q : Row n),
    1 ≤ k → k ≤ 4 → (∀ i, 0 < w i) →
    (∑ i, w i • A i 0) = 0 →
    (∑ i, w i • A i 1) = (∑ i, w i) • q →
    (∀ c d, ∑ i, w i * minor (A i 0) (A i 1) c d = 0) →
    (Completes A w q ↔ k ≤ 3 ∨ ∃ i j, i ≠ j ∧ Incident (A i 0) (A i 1) (A j 0) (A j 1))

end Claim
end TruthMines.Results.FourWellLaminateCompletion
end
