module
public import TruthMines.Core.Analysis.MetricMomentExtrapolation.Definitions

@[expose] public noncomputable section

namespace TruthMines.Results.UniversalMetricMomentExtrapolation

open scoped BigOperators
open TruthMines.Core.Analysis.MetricMomentExtrapolation

universe u

/-- Degree- and expansion-independent quantitative moment extrapolation
for arbitrary pseudometric targets and every positive real exponent.
In the range 0 < p ≤ 1, the two powers match the best-known powers in ADTT
Theorem 1.2 / Remark 1.3, answering Tomar open question (6). -/
def Claim.universalMetricMomentComparison : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (A : Fin n → Fin n → ℝ), ((∀ i j, 0 ≤ A i j) ∧ (∀ i j, A i j = A j i) ∧ ∀ i, ∑ j, A i j = 1) →
  ∀ (X : Type u) [PseudoMetricSpace X], ∀ p q : ℝ, 0 < p → p ≤ q →
  ∀ C : ℝ, 0 ≤ C →
    (Poincare A X q C → Poincare A X p (downBound p q C)) ∧
    (Poincare A X p C → Poincare A X q (upBound p q C))

end TruthMines.Results.UniversalMetricMomentExtrapolation
