module
public import TruthMines.Results.JointParityBarrier.Statement.Plan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Explicit finite exponents for the cost of the doubling polynomial. -/

open scoped Matrix InnerProductSpace
open Finset

namespace TruthMines.Results.JointParityBarrier
noncomputable section

public theorem budget_large (k : ℕ) {c : ℝ} (hc : 0 ≤ c) (j : ℕ) :
    1 ≤ budget k c j := by
  cases j with
  | zero => rw [budget]; linarith
  | succ j => rw [budget]; exact le_add_of_nonneg_left (by positivity)

private theorem double_cost {B : ℝ} (hb : 1 ≤ B) (m : ℕ) :
    4 * (2 * 3^m * B^2 + 1) ≤ (4*B)^2 * 4^m := by
  have h₁ : (1:ℝ) ≤ 3^m := one_le_pow₀ (by norm_num)
  have h₂ : (1:ℝ) ≤ 3^m * B^2 := one_le_mul_of_one_le_of_one_le h₁ (one_le_pow₀ hb)
  have h₃ := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) (by norm_num : (3:ℝ) ≤ 4) m) (sq_nonneg B)
  linarith only [h₂, h₃]

public theorem budget_upper (k : ℕ) {w : ℕ} {c : ℝ} (hc : 0 ≤ c) (hw : c+2 ≤ 2^w) (j : ℕ) :
    4 * budget k c j ≤ 2^(2^j * (w+2+j*k)) := by
  induction j with
  | zero =>
    simp only [budget, pow_zero, zero_mul, add_zero, one_mul, pow_add]
    linarith only [hw]
  | succ j ih =>
    have hh := pow_le_pow_left₀
      (show 0 ≤ 4 * budget k c j from mul_nonneg (by norm_num)
        (zero_le_one.trans (budget_large k hc j))) ih 2
    rw [budget]
    refine (double_cost (budget_large k hc j) (2^j*k)).trans ?_
    refine (mul_le_mul_of_nonneg_right hh (by positivity : (0:ℝ) ≤ 4^(2^j*k))).trans_eq ?_
    rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    rw [pow_succ]
    ring

public theorem budget_small {k w n : ℕ} {c : ℝ} (hc : 0 ≤ c) (hw : c+2 ≤ 2^w)
    {j : ℕ} (hn : 2^(j+1) * (w+2+j*k) ≤ n) : budget k c j / Real.sqrt (2^n) ≤ 1/4 := by
  have hm : 0 < (2:ℝ)^n := by positivity
  have hb : 4 * budget k c j ≤ Real.sqrt ((2:ℝ)^n) := by
    refine (budget_upper k hc hw j).trans ?_
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hm.le, ← pow_mul]
    refine pow_le_pow_right₀ (by norm_num) ?_
    rwa [pow_succ, mul_right_comm (2^j) 2] at hn
  rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hm) (by norm_num : (0:ℝ) < 4)]
  linarith only [hb]

end
end TruthMines.Results.JointParityBarrier
