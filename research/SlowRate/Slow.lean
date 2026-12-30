import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite algebra in the slowly varying coefficient argument. -/
namespace SlowRate

/-- The upward adjustment gives a relative sign margin. -/
theorem up {h p e : ℝ} (he : 0 < e) (hp : 2*p ≤ (1+e)*h^2) :
    (1+e)*(2*p) ≤ ((1+e)*h)^2 := by
  have a := mul_le_mul_of_nonneg_left hp (show 0 ≤ 1+e by linarith)
  linarith

/-- The unadjusted coefficient has the opposite sign margin. -/
theorem down {h p e : ℝ} (hp : (1+e)*h^2 < 2*p) :
    e*p < (1+e)*(p-h^2/2) := by
  linarith

/-- A common relative margin after the character adjustment.
The reciprocal bound on the ratio is u. -/
theorem margin {u e : ℝ} (hu : 0 ≤ u) (h : u ≤ 1)
    (he : 0 ≤ e) (hm : 100*e ≤ u) :
    (1+e)^2 ≤ (1-u/10)*(1+u) := by
  have a : e ≤ 1 := by linarith
  linarith [mul_le_mul_of_nonneg_left a he, mul_le_mul_of_nonneg_left h hu]

/-- The phase estimate for the output of a bilinear interaction. -/
theorem sum {a b u e c : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e)
    (hu : 0 ≤ u) (h : u ≤ 1) (hm : 100*e ≤ u)
    (hl : u*a ≤ b) (hc : c ≤ (1+e)*a) :
    (1+e)*c ≤ (1-u/10)*(a+b) := by
  have t := mul_le_mul_of_nonneg_right (margin hu h he hm) ha
  linarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ 1-u/10 by linarith),
    mul_le_mul_of_nonneg_left hc (show 0 ≤ 1+e by linarith)]

/-- The upper bound on the small-product term follows from the
boost in the lower coefficient squared. -/
theorem small {p u d a C : ℝ} (hu : 0 < u) (hc : 8*C < d)
    (hp : p*u ≤ C) (ha : d ≤ a^2*u) : 8*p < a^2 := by
  apply lt_of_mul_lt_mul_right _ hu.le
  linarith

/-- Exact interval on which the clipped argument is frozen
before the unit convolution. -/
theorem transition {s r : ℝ} (h : 3*r/4 ≤ s) (h' : s ≤ 9*r/4) :
    max (s/3) (min s (3*r/4)) = 3*r/4 := by
  rw [min_eq_right h, max_eq_right (by linarith : s/3 ≤ 3*r/4)]

/-- The positive continuation rate does increase while the target
stays below a power three halves of the old exponential. -/
theorem gain {e b : ℝ} (he : e < 1/10) (hb : 0 < b) :
    b < 6*b/5 ∧ (1+e)*(6*b/5) < 3*b/2 := by
  constructor
  · linarith
  · linarith [mul_lt_mul_of_pos_right he hb]

/-- A possible band error in the small-y range is absent. -/
theorem covered {B d p y e : ℝ}
    (hb : 0 ≤ B) (hp : 0 ≤ p) (he : 0 ≤ e)
    (hd : (1+e)*2*B*d ≤ e) (hy : y ≤ d*p) :
    (1+e)*2*B*y ≤ e*p := by
  have w : 0 ≤ (1+e)*2*B := mul_nonneg (by linarith) hb
  linarith [mul_le_mul_of_nonneg_left hy w, mul_le_mul_of_nonneg_right hd hp]

end SlowRate
