module

public import TruthMines.Core.InformationTheory.BinaryEntropy

/-!
# Curvature around the fair split

At exponent 1+p the sum of two powers is minimized at a
fair split. A quadratic lower estimate for the excess pays
for the cost of the prediction when the split is off center.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Pulse

open Finset Filter Real
open scoped Classical
private theorem linear_power {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) :
    x + p * (x * log x) ≤ x^(1+p) := by
  rcases hx.eq_or_lt with rfl|hx
  · simp [zero_rpow (by positivity : 1+p ≠ 0)]
  rw [rpow_add hx,rpow_one,rpow_def_of_pos hx]
  linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp (log x*p)) hx.le]

theorem power_estimate {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) :
    x-p ≤ x^(1+p) := by
  refine le_trans ?_ (linear_power hp hx)
  rcases hx.eq_or_lt with rfl|hx
  · simp [hp.le]
  have hh := log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [log_inv] at hh
  have he := mul_le_mul_of_nonneg_left hh hx.le
  rw [mul_sub,mul_inv_cancel₀ hx.ne',mul_one] at he
  linarith only [mul_le_mul_of_nonneg_left he hp.le, mul_nonneg hx.le hp.le]

private theorem centered {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) :
    x + p * (x * log x + x * log 2) ≤ (2:ℝ)^p * x^(1+p) := by
  have hh := linear_power hp (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hx)
  rw [mul_rpow (by norm_num) hx,rpow_add (by norm_num : (0:ℝ)<2),rpow_one] at hh
  rcases hx.eq_or_lt with rfl|hx
  · simp [zero_rpow (by positivity : 1+p ≠ 0)]
  rw [log_mul (by norm_num) hx.ne'] at hh
  linarith only [hh]

theorem curvature {p y : ℝ} (hp : 0 < p) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    1+p*(y-1/2)^2 ≤ (2:ℝ)^p * ((1-y)^(1+p)+y^(1+p)) := by
  have hh := Core.InformationTheory.binEntropy_tangent hy hy' (y := 1/2) (by norm_num) (by norm_num)
  rw [show (1:ℝ)-1/2=1/2 by norm_num,log_div one_ne_zero (by norm_num),log_one,
    binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog_def] at hh
  have he := mul_le_mul_of_nonneg_left hh hp.le
  linarith only [he,centered hp hy,centered hp (sub_nonneg.mpr hy')]


end TruthMines.BMC.Pulse
