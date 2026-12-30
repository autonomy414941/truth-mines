module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Scalar comparisons for OverlapTransfer.md. No hypothesis about
Wilson heat traces is discharged here.
-/

namespace OverlapBudget

/-- On a probability space the integral of the truncated density
    is at least one half, since this pointwise inequality integrates
    against the second moment bound. -/
public theorem cut_tail {x b : ℝ} :
    2*b*(x - min x (2*b)) ≤ x^2 := by
  rcases le_total x (2*b) with h | h
  · rw [min_eq_left h]
    nlinarith only [sq_nonneg x]
  · rw [min_eq_right h]
    nlinarith only [sq_nonneg (x-b), sq_nonneg b]

/-- Product versus overlap for the two propagated truncated densities. -/
public theorem overlap_control {x y c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxc : x ≤ c) (hyc : y ≤ c) : x*y ≤ c*min x y := by
  rcases le_total x y with h | h
  · rw [min_eq_left h]
    linarith only [mul_le_mul_of_nonneg_left hyc hx]
  · rw [min_eq_right h]
    exact mul_le_mul_of_nonneg_right hxc hy

/-- The part of the real-time pairing contributed by the invariant
    projection and the error on its orthogonal complement. -/
public theorem long_time {m loss : ℝ} (hm : 1/2 ≤ m) (hl : loss ≤ 1/8) :
    1/8 ≤ m^2 - loss := by
  nlinarith only [hm, hl]

/-- The lower estimate when the neutral heat is at most five.
    The third-twist inequality is necessary in this branch. -/
public theorem small_heat {z x y w : ℝ} (hz : 1 ≤ z) (h : z ≤ 5)
    (hy : 1 ≤ y) (hw : 1 ≤ w) (h3 : 0 ≤ z-3*x+3*y-w) :
    (z+11)*(z+3*x+3*y+w) ≤ 6*(z+3)*(x+2*y+w) := by
  have a := mul_nonneg (sub_nonneg.mpr h) h3
  have b := mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hy)
  have c := mul_nonneg (show 0 ≤ z+3 by linarith only [hz]) (sub_nonneg.mpr hw)
  linarith only [a,b,c]

/-- The branch for a larger neutral heat. -/
public theorem large_heat {z x y w : ℝ} (hz : 5 ≤ z)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hw : 1 ≤ w) :
    4*(z+3*x+3*y+w) ≤ (z+7)*(x+2*y+w) := by
  have a := mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hx)
  have b := mul_nonneg (show 0 ≤ z+1 by linarith only [hz]) (sub_nonneg.mpr hy)
  have c := mul_nonneg (show 0 ≤ z+3 by linarith only [hz]) (sub_nonneg.mpr hw)
  linarith only [a,b,c]

public theorem margin :
    (1981/100000 : ℝ) < 4/(194+7) ∧ (4/(195+7) : ℝ) < 1981/100000 := by
  norm_num

end OverlapBudget
