module
public import TruthMines.Results.JointParityBarrier.Statement.Overlap

/-! Ensembles dominated by a single density operator, expressed as finite sums of squares. -/

@[expose] public section

open scoped Matrix InnerProductSpace
open Finset

namespace TruthMines.Results.JointParityBarrier
noncomputable section

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local notation "EndE" => E →L[ℂ] E

variable {I J : Type} [Fintype I] [Fintype J]

/-- A quadratic-form version of domination by the unnormalized covariance of X. -/
def dominated (X : I → E) (Y : Label n → Label n → J → E) : Prop :=
  ∀ s t, bit s t = 1 → ∀ A : E →L[ℂ] E,
    ∑ j, ‖A (Y s t j)‖^2 ≤ ∑ i, ‖A (X i)‖^2

def totalMass (Y : Label n → Label n → J → E) : ℝ :=
  ∑ s, ∑ t, if bit s t = 1 then ∑ j, ‖Y s t j‖^2 else 0

def totalCost (H : Label n → Label n → E →L[ℂ] E) (Y : Label n → Label n → J → E) : ℝ :=
  ∑ s, ∑ t, if bit s t = 1 then ∑ j, ray (H s t) (Y s t j) else 0

end
end TruthMines.Results.JointParityBarrier
