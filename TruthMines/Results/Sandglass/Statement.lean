module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic

/-!
# Statement: A bound of 2.209ⁿ for recovering pairs

Specification for `recovering_pair_bound` and `recovering_pair_bound_nat`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Sandglass

open Finset
open scoped Classical

variable {I : Type} [Fintype I]

/-- Over all pairs from the two families, each directed difference
determines the member of the family on its left. -/
def Recovering (A B : Finset (Finset I)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ∀ a' ∈ A, ∀ b' ∈ B,
    (a \ b = a' \ b' → a = a') ∧ (b \ a = b' \ a' → b = b')

end TruthMines.Sandglass

namespace TruthMines.Results.Sandglass

open Finset TruthMines.Sandglass

def Claim.recovering_pair_bound : Prop :=
  ∀ {I : Type} [Fintype I] {A B : Finset (Finset I)}, Recovering A B →
    (A.card : ℝ) * B.card ≤ (2.209 : ℝ) ^ Fintype.card I

/-- The same bound cleared of denominators, on the standard n-element set. -/
def Claim.recovering_pair_bound_nat : Prop :=
  ∀ {n : ℕ} {A B : Finset (Finset (Fin n))}, Recovering A B →
    A.card * B.card * 1000^n ≤ 2209^n

end TruthMines.Results.Sandglass
