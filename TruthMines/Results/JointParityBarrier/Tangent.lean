module
public import TruthMines.Results.JointParityBarrier.Ray
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! An affine lower bound with equality at the completeness threshold. -/

open scoped Matrix InnerProductSpace
open Finset

namespace TruthMines.Results.JointParityBarrier
noncomputable section

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local notation "EndE" => E →L[ℂ] E
attribute [local instance] InnerProductSpace.complexToReal


@[expose] public def slope (δ : ℝ) : ℕ → ℝ
  | 0 => 1
  | j+1 => 4 * growth δ j * slope δ j

public theorem growth_ge {δ : ℝ} (h : 0 ≤ δ) (j : ℕ) : 1 ≤ growth δ j := by
  induction j with
  | zero => simpa only [growth, le_add_iff_nonneg_right]
  | succ j ih =>
    rw [growth]
    nlinarith only [ih]

public theorem slope_nonneg {δ : ℝ} (h : 0 ≤ δ) (j : ℕ) : 0 ≤ slope δ j := by
  induction j with
  | zero => rw [slope]; exact zero_le_one
  | succ j ih =>
    rw [slope]
    exact mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans (growth_ge h j))) ih

public theorem growth_quad (δ : ℝ) (j : ℕ) :
    1 + 4^j * δ ≤ growth δ j := by
  induction j with
  | zero => simp only [growth, pow_zero, one_mul, le_refl]
  | succ j ih =>
    rw [growth, pow_succ]
    linarith only [ih, sq_nonneg (growth δ j - 1)]

public theorem growth_power {δ : ℝ} (h : 0 ≤ δ) (j : ℕ) :
    (1 + δ)^(2^j : ℕ) ≤ growth δ j := by
  induction j with
  | zero => simp only [growth, pow_zero, pow_one, le_refl]
  | succ j ih =>
    rw [growth, pow_succ, pow_mul]
    have hm := pow_le_pow_left₀ (by positivity) ih 2
    nlinarith only [hm, growth_ge h j]

public theorem test_double {A : EndE} (h : star A = A) (b : ℝ) (j : ℕ) (x : E) :
    ray (test A b (j+1)) x = 2 * ‖test A b j x‖^2 - ‖x‖^2 := by
  rw [test, ray_real]
  simp only [add_apply, neg_apply, one_apply_eq_self, mul_apply_eq_comp, smul_apply,
    inner_add_right, inner_neg_right, real_inner_smul_right,
    ← move (test_self h b j) x (test A b j x), real_inner_self_eq_norm_sq]
  ring

omit [CompleteSpace E] in
private theorem tangent_sq (T : EndE) (x : E) (r : ℝ) :
    2*r * ray T x - r^2 * ‖x‖^2 ≤ ‖T x‖^2 := by
  have hr := sq_nonneg ‖r • x - T x‖
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left] at hr
  rw [ray_real]
  linarith only [hr]

public theorem test_support {A : EndE} (h : star A = A) {a b : ℝ} (hab : a ≤ b) (j : ℕ) (x : E) :
    growth (b-a) j * ‖x‖^2 + slope (b-a) j * (a * ‖x‖^2 - ray A x) ≤ ray (test A b j) x := by
  induction j with
  | zero => rw [growth, slope, test_zero]; exact le_of_eq (by ring)
  | succ j ih =>
    rw [growth, slope, test_double h]
    have hg := mul_le_mul_of_nonneg_left ih (zero_le_one.trans (growth_ge (sub_nonneg.mpr hab) j))
    linarith only [hg, tangent_sq (test A b j) x (growth (b-a) j)]

public theorem test_square_support {A : EndE} (h : star A = A)
    {a b : ℝ} (hab : a ≤ b) (j : ℕ) (x : E) :
    (1 + growth (b-a) (j+1)) * ‖x‖^2 + slope (b-a) (j+1) * (a * ‖x‖^2 - ray A x) ≤
      2 * ‖test A b j x‖^2 := by
  have hv := test_support h hab (j+1) x
  rw [test_double h] at hv
  linarith only [hv]

end
end TruthMines.Results.JointParityBarrier
