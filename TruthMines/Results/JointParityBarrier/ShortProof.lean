module
public import TruthMines.Results.JointParityBarrier.WalshProduct
public import TruthMines.Results.JointParityBarrier.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! At least one family has very few masks of small support when its crossing matrix is Walsh. -/

open scoped Matrix InnerProductSpace
open Finset

namespace TruthMines.Results.JointParityBarrier
noncomputable section

public theorem short_masks_verified : Claim.short_masks := by
  intro n k σ _ _ S T X Y hx hy h
  have hu := walsh_product (restricted X S false) (restricted Y T true)
  rw [restricted_dot h] at hu
  have hp : ((S.card:ℝ)*T.card)^2 ≤ (2:ℝ)^n * (S.card * (3:ℝ)^k) * (T.card * (3:ℝ)^k) :=
    hu.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (restricted_bound hx false) (by positivity))
      (restricted_bound hy true) (by positivity) (by positivity))
  have hh : (S.card:ℝ)*T.card ≤ (2:ℝ)^n * 3^(2*k) := by
    rcases (show 0 ≤ (S.card:ℝ)*T.card by positivity).eq_or_lt with hz|hg
    · rw [← hz]; positivity
    apply le_of_mul_le_mul_right _ hg
    rw [mul_comm 2 k, pow_mul]
    linarith only [hp]
  exact_mod_cast hh

end
end TruthMines.Results.JointParityBarrier
