module

public import TruthMines.ErasureMAC.Entropy

/-!
# Two draws on three symbols when no symbol has majority mass
-/

@[expose] public section

noncomputable section

namespace TruthMines.ErasureMAC

open Finset Function Real
open scoped Classical

/-- Output entropy for a binary law, in nats. -/
def binary (s : ℕ) (x : ℝ) :=
  negMulLog (1-(x^s+(1-x)^s)) + negMulLog (x^s) + negMulLog ((1-x)^s)

theorem fair_two : binary 2 (1/2) = 3/2 * log 2 := by
  unfold binary
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num,
    show (1:ℝ)-((1/2)^2+(1/2)^2) = 1/2 by norm_num]
  simp only [negMulLog_def,log_pow, one_div, log_inv]
  ring

theorem log_two_strict : 2/3 < log 2 := by
  have hh := le_log_one_add_of_nonneg (by norm_num : (0:ℝ) ≤ 1/3)
  have he := le_log_one_add_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)
  have hi := log_mul (show (1:ℝ)+1/3 ≠ 0 by norm_num) (show (1:ℝ)+1/2 ≠ 0 by norm_num)
  rw [show ((1:ℝ)+1/3)*(1+1/2) = 2 by norm_num] at hi
  linarith

variable {x y z : ℝ}

theorem three_cubes (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (he : x+y+z=1) :
    5*(x^2+y^2+z^2)-1 ≤ 6*(x^3+y^3+z^3) := by
  have h : 0 ≤ x*(y-x)*(z-x) + (z-y)^2*(z+y-x) := by
    have := sub_nonneg.mpr hxy
    have := sub_nonneg.mpr (hxy.trans hyz)
    have := show 0 ≤ z+y-x by linarith
    positivity
  linear_combination 2 * h + (1 + x + y + z - 4*(x^2+y^2+z^2) +
    2*(x*y+y*z+z*x)) * he

theorem cubic (hx : 0 < x) (hu : x ≤ 1/2) :
    negMulLog (x^2) + x^2*(1-log 2) ≤ x^2*(1+log 2) - 2*x^3 + x/2 := by
  have hh := quadratic (show 0 ≤ 2*x by positivity) (show 2*x ≤ 1 by linarith)
  rw [log_mul (by norm_num) hx.ne'] at hh
  simp only [negMulLog_def,log_pow]
  push_cast
  linarith [mul_le_mul_of_nonneg_left hh hx.le]

theorem triangle (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z) (hz : z ≤ 1/2)
    (he : x+y+z=1) :
    negMulLog (1-(x^2+y^2+z^2)) + negMulLog (x^2) + negMulLog (y^2) +
      negMulLog (z^2) < binary 2 (1/2) := by
  have hy := hx.trans_le hxy
  have hp := hy.trans_le hyz
  have hl : x < 1/2 := by linarith
  have hs : x^2+y^2+z^2 < 1/2 := by
    nlinarith [mul_lt_mul_of_pos_left hl hx, mul_le_mul_of_nonneg_left (hyz.trans hz) hy.le,
      mul_le_mul_of_nonneg_left hz hp.le]
  have ht := tangent (show 0 ≤ 1-(x^2+y^2+z^2) by linarith) (show (0:ℝ) < 1/2 by norm_num)
  rw [one_div,log_inv] at ht
  rw [fair_two]
  have hh := mul_pos (sub_pos.mpr log_two_strict) (sub_pos.mpr hs)
  linarith [cubic hx hl.le, cubic hy (hyz.trans hz), cubic hp hz,
    three_cubes hx.le hxy hyz he]

end TruthMines.ErasureMAC
