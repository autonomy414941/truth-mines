import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Algebra used in the radial spectral test. The differential operators,
min-max principle and regularity argument are outside the scope of this file. -/
namespace CriticalSpectrum

/-- Cancellation in the form of the two squares. -/
theorem affine (r y h t : ℝ) :
    (r+y+t*h)^2 - (y+t*h)^2 = (r+y)^2 - y^2 + t*(2*r*h) := by
  ring

/-- Completing the square in the shifted radial derivative fixes the
leading sign in the speed derivative. -/
theorem sign {r n h p x : ℝ} (hp : n*h = -p*x) :
    2*(r-n)*h = 2*p*x + 2*r*h := by
  linarith

/-- The low-energy spectral comparison after a common shift. -/
theorem shift {a b r C d : ℝ} (hr : 0 ≤ r)
    (h : (1-r)*(a+C) ≤ b+C) (g : b+C ≤ (1+r)*(a+C))
    (ha : a ≤ d) :
    a - r*(d+C) ≤ b ∧ b ≤ a + r*(d+C) := by
  have z := mul_le_mul_of_nonneg_left ha hr
  constructor <;> linarith

/-- A uniform bound near zero at two speeds restricts their separation. -/
theorem width {a b u v z J : ℝ} (hu : -J ≤ u) (hv : v ≤ J)
    (h : u ≤ v-z*(b-a)) : z*(b-a) ≤ 2*J := by
  linarith

/-- A square-root increment bound with w the square root of the ratio
of the two arguments and z the square root of one plus that ratio. -/
theorem increment {w z r : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hz : z^2 = 1+w^2) (hr : r^2 = 2) (hr' : 1 ≤ r) :
    z ≤ 1 + (r-1)*w := by
  have h : 0 ≤ (r-1)*w := mul_nonneg (by linarith) hw
  have q : 0 ≤ (r-1)*w*(1-w) := mul_nonneg h (by linarith)
  have hs : z^2 ≤ (1 + (r-1)*w)^2 := by
    linarith [congrArg (fun a : ℝ => a*w^2) hr]
  by_contra! t
  linarith [mul_pos (sub_pos.mpr t) (show 0 < z + (1 + (r-1)*w) by linarith)]

/-- After clipping, the ratio of the smaller to the larger is at
least 4 nu. The increment is at most half the smaller. -/
theorem slack {a b c nu : ℝ} (h : 4*nu*a ≤ b) (hn : 0 ≤ nu)
    (h' : b ≤ a) (hc : c ≤ a + b/2) :
    c ≤ (1-nu)*(a+b) := by
  linarith [mul_le_mul_of_nonneg_left h' hn]

/-- Smoothing, followed by a small increase of amplitude, leaves
strict slack in the weight for a product. -/
theorem raising {u : ℝ} (h : 0 ≤ u) :
    (1+u/100)*(1+u/8)*(1-u) ≤ (1-u/4)*(1-u/100) := by
  have h3 : 0 ≤ u^3 := pow_nonneg h _
  linarith [sq_nonneg u]

/-- The surplus available for interpolation is strictly positive. -/
theorem exponent {k : ℝ} (h : 0 < k) (h' : k < 1) :
    1-k < 1-k/2 ∧ 1 < 2*(1-k/2) := by
  constructor <;> linarith

/-- A first-hit inequality for a norm at one. -/
theorem barrier {a b X : ℝ} (ha : a < 1/4) (hb : b < 1/4)
    (h : X = 1 → X ≤ a + b) : X ≠ 1 := by
  intro z
  linarith [h z]

end CriticalSpectrum
