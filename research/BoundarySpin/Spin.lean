import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Scalar checks for the symmetry-adapted gauge and Komar period. -/
namespace BoundarySpin

/-- The split mean curvature gauge removes the time derivative of
the spatial divergence of a change of variables. -/
theorem gauge (t z d r : ℝ) : t*(2*d)/2-(t*d+r*z) = -r*z := by ring

/-- Weighted absorption after the triangular elliptic estimate. -/
theorem mean {M E δ : ℝ} (b : M^2 ≤ δ*(M^2+E^2)) (h : δ ≤ 1/2) :
    M^2 ≤ 2*δ*E^2 := by
  linarith only [b, mul_le_mul_of_nonneg_right h (sq_nonneg M)]

/-- Splitting a connection variation with one lower index fixed into
its symmetric and skew parts cancels the mixed products. -/
theorem split (x y a b : ℝ) :
    (x+a)*(y-b)+(x-a)*(y+b) = 2*(x*y-a*b) := by ring

/-- Curvature cancellation, before estimating the mixed and wave terms. -/
theorem quarter {R A B V W : ℝ}
    (vac : R + A - B = 0) (prod : 4*B = V+W) :
    R - V/4 = W/4 - A := by linarith

/-- Positivity with the equipartition error left explicit. -/
theorem sign {A B t x y : ℝ} (b : 0 ≤ B) (mixed : -B*t*x ≤ y) :
    (A-B)*(t^2+x^2)/4 + A*(t^2-x^2)/4 ≤ (A*t^2+y)/2 := by
  linarith only [mixed, mul_nonneg b (sq_nonneg (t-x))]

/-- A uniformly future timelike direction pays for the compact error. -/
theorem positive {c e d a F : ℝ} (lo : c*e^2 ≤ a)
    (flux : a-d ≤ F) (small : d ≤ c*e^2/2) :
    c*e^2/2 ≤ F := by linarith

/-- If the sign is wrong there can be no nonzero symmetry defect. -/
theorem vanish {c e F : ℝ} (hc : 0 < c)
    (lo : c*e^2/2 ≤ F) (s : F ≤ 0) : e = 0 := by
  have he : e^2 ≤ 0 := by
    apply le_of_mul_le_mul_left _ hc
    linarith
  nlinarith [sq_nonneg e]

end BoundarySpin
