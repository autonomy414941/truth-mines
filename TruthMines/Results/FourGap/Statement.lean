module

public import TruthMines.Core.InformationTheory.SubsetSumPacking
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Statement for the 0.3994026-bit upper rate on binary four-subset-sum designs

Declares `Claim.four_design_rate`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.FourGap

open Real
open TruthMines.Core.InformationTheory.SubsetSum

/-- Distinguishing all four-element subsets by their ordinary coordinate sums
forces an asymptotic rate at most 0.3994026 bits per coordinate, strictly below 2/5. -/
def Claim.four_design_rate : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Type) [Fintype A] (f : A → Word n),
    Design 2 f → (Fintype.card A : ℝ) ≤ exp (n * (0.3994026 * log 2))

end TruthMines.Results.FourGap
