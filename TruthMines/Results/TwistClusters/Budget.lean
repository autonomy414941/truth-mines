module

public import TruthMines.Results.TwistClusters.Statement

@[expose] public noncomputable section

namespace TruthMines.Results.TwistClusters

open HybridDensity Complex Finset MeasureTheory
open scoped Classical

variable {d : ℕ}

/-- The norm estimates apply to arbitrary finite selections from the family. -/
def Budget (F : Family d) (S : Finset Twist) (Q : ℝ) : Prop :=
  ∀ x ∈ S, x ∈ F.twists ∧ (x.q : ℝ) ≤ Q

end TruthMines.Results.TwistClusters
