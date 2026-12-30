module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Scalar parts of NeutralHeat.md. The radial identity and the
Poincare comparison give the quarter-gap bound. The two last
lemmas check the exceptional weight alternatives. The Wilson
transfer and the angular sign traces are separate paper arguments.
-/

namespace ShiftBudget

/-- For two radii and the cosine of their relative angle, the
    angular double has this exact nonnegative slack. -/
public theorem double_angle {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (c : ℝ) :
    r^2+s^2-2*r*s*(2*c^2-1) ≤
      4*(r^2+s^2-2*r*s*c)-3*(r-s)^2 := by
  linarith only [mul_nonneg (mul_nonneg hr hs) (sq_nonneg (1-c))]

/-- q is the cost of a normalized complex pair of orthogonal
    real functions. a is the radial cost, d the angular double
    cost, v the radial variance and t the squared double mean. -/
public theorem quarter_gap {q g a d v t : ℝ}
    (hg : 0 ≤ g) (ht : t ≤ v)
    (hr : g*v ≤ a) (hd : g*(1-t) ≤ d)
    (hc : d ≤ 4*q-3*a) : g+2*g*v ≤ 4*q := by
  linarith only [hr, hd, hc, mul_le_mul_of_nonneg_left ht hg]

/-- The lower bound from a signed minimum of two normalized
    factors, each costing at most six percent of the neutral gap. -/
public theorem product_margin {a b m : ℝ}
    (ha : 0 ≤ a) (ha' : a^2 ≥ 94/100)
    (hb : b^2 ≤ 6/100) (hm : a-b ≤ m) :
    4*(12/100 : ℝ) < m^2 := by
  have hx : (96/100 : ℝ) ≤ a := by
    by_contra! h
    nlinarith only [ha,ha',h]
  have hy : b ≤ (25/100 : ℝ) := by
    by_contra! h
    nlinarith only [hb,h]
  have hz : (71/100 : ℝ) ≤ m := by linarith only [hx,hy,hm]
  nlinarith only [hz]

/-- A scalar shift envelope sufficient for a common submeasure
    of mass strictly above three quarters. -/
public theorem common_part {r p t : ℝ} (hr : r ≤ 306/100000)
    (halt : (p ≤ 5007/100000 ∧ t ≤ 8247/100000) ∨
            (p ≤ 2574/100000 ∧ t ≤ 13585/100000)) :
    1-(r+3*p+t) > 3/4+14/1000 := by
  rcases halt with h | h
  · linarith only [hr,h.1,h.2]
  · linarith only [hr,h.1,h.2]

/-- The full-time lower limit implied by the neutral heat cap. -/
public theorem full_time {x y : ℝ} (hx : 0 < x)
    (h : 1 ≤ 2*(1+x)*y) : 1/2-x/2 < y := by
  by_contra! z
  linarith only [h,mul_le_mul_of_nonneg_left z hx.le,z,mul_pos hx hx]

end ShiftBudget
