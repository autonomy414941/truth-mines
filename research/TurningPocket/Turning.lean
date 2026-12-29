import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Checks for the angular divergence, the strip estimate, and separation on
the two inner switching annuli. The analytic arguments are on paper.
-/

namespace TurningPocket
noncomputable section

/-- The divergence correction cancels the weak cosine, even at real zeros. -/
theorem correct {a : ℝ} (ha : a ≠ 0) (b e u v s t : ℝ) (h : u^2 + s^2 = 1) :
    -a * ((-e/a*s*v)*s + (e/a*u*v - 2*e*b/a^2*t^2)*u)
    -b*(2*e/a*u*t)*t -a*(2*e/a*s*v)*s + e*v = 0 := by
  calc
    _ = e*v*(1 - u^2 - s^2) := by field_simp; ring
    _ = 0 := by rw [show 1-u^2-s^2 = 0 by linarith, mul_zero]

/-- Unit determinant ratio after a stationary rank-one correction. -/
theorem compensate {d x : ℝ} (hd : d ≠ 0) (hx : x ≠ 0) :
    d*(1+((d⁻¹-1)/x)*x) = 1 := by
  field_simp
  ring

/-- Real energy cancellation, writing v for the velocity and e for the
coefficient error after exponential conjugation. -/
theorem oscillator (m t d q u v e : ℝ) :
    2*v*(-m^2*t*(q*u+e)) + 2*m^2*(t+d)*q*u*v
    = -2*m^2*t*e*v + 2*m^2*d*q*u*v := by
  ring

/-- The Fourier derivative on the right can be shared between the two
factors with a correction for their frequency difference. -/
theorem halfOrder (n k : ℝ) :
    k^2 ≤ n^2 + |k^2-n^2| ∧ k^2 ≤ |n| * |k| + |k^2-n^2| := by
  constructor
  · linarith only [le_abs_self (k^2-n^2)]
  · rcases le_total |k| |n| with h|h
    · have hh := mul_le_mul_of_nonneg_right h (abs_nonneg k)
      rw [← sq, sq_abs] at hh
      exact hh.trans (le_add_of_nonneg_right (abs_nonneg _))
    · have hh := mul_le_mul_of_nonneg_left h (abs_nonneg n)
      rw [← sq, sq_abs] at hh
      linarith only [hh, le_abs_self (k^2-n^2)]

/-- A fixed fraction of the exponential gap survives on each annulus. -/
theorem innerMargins {x y η : ℝ} (he : 0 < η) (hs : η < 1/20)
    (hx : 1-η-η/8 ≤ x) (hy : y ≤ 1-5*η+η/8) :
    1-3*η + 3*η/2 ≤ (1-η/4)*x ∧
    (1+η/4)*y ≤ 1-3*η - 3*η/2 := by
  have hp : 0 ≤ 1-η/4 := by linarith
  have hq : 0 ≤ 1+η/4 := by linarith
  constructor
  · nlinarith only [he, sq_nonneg η, mul_le_mul_of_nonneg_left hx hp]
  · nlinarith only [he, sq_nonneg η, mul_le_mul_of_nonneg_left hy hq]

/-- The two mixed angular frequencies kill a constant rotation. -/
theorem noRotation {a b c d x y : ℝ} (h : a*d-b*c ≠ 0)
    (hp : (a+c)*x+(b+d)*y = 0) (hm : (a-c)*x+(b-d)*y = 0) :
    x = 0 ∧ y = 0 := by
  have hp₁ : a*x+b*y = 0 := by linarith
  have hp₂ : c*x+d*y = 0 := by linarith
  have hx : (a*d-b*c)*x = 0 := by
    linarith only [congrArg (fun q => q*d) hp₁, congrArg (fun q => q*b) hp₂]
  have hy : (a*d-b*c)*y = 0 := by
    linarith only [congrArg (fun q => q*a) hp₂, congrArg (fun q => q*c) hp₁]
  exact ⟨(mul_eq_zero.mp hx).resolve_left h, (mul_eq_zero.mp hy).resolve_left h⟩

end
end TurningPocket
