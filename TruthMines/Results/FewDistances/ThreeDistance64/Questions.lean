module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Finset.Card

/-! # The sharp three-distance cardinality question in dimension three -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

universe u

/-- The cardinality part of Swanepoel's conjecture for three distances in dimension
three. The distance palette may contain unused entries. This definition states the
target proposition; it is neither a proof nor an assumption of the target. -/
def ThreeDistance64Statement : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (S : Finset E) (D : Finset ℝ),
    Module.finrank ℝ E = 3 → D.card ≤ 3 →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → dist x y ∈ D) →
      S.card ≤ 64

end TruthMines.FewDistances.ThreeDistance64
