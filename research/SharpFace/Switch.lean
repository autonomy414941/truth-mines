import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Identities for the radial mode estimates, realization of a gradient
on the image of the field, and the scalar correction.
-/

open scoped RealInnerProductSpace

namespace SharpFace
noncomputable section

/-- Energy of a mode on its oscillatory side. -/
theorem energy {p b v : ℝ → ℝ} {x d : ℝ} (hp : HasDerivAt p d x)
    (hb : HasDerivAt b (v x) x) (hv : HasDerivAt v (-(p x)*b x) x) :
    HasDerivAt (fun t => v t ^ 2 + p t * b t ^ 2) (d*b x^2) x := by
  convert (hv.pow 2).fun_add (hp.fun_mul (hb.pow 2)) using 1
  simp only [Pi.pow_apply]
  ring

/-- The Wronskian compares the two time frequencies. -/
theorem wronskian {a b u v : ℝ → ℝ} {x q m : ℝ}
    (ha : HasDerivAt a (u x) x) (hu : HasDerivAt u (q*a x) x)
    (hb : HasDerivAt b (v x) x) (hv : HasDerivAt v ((q-(2*m+1))*b x) x) :
    HasDerivAt (fun t => a t*v t - b t*u t) (-(2*m+1)*a x*b x) x := by
  convert (ha.fun_mul hv).fun_sub (hb.fun_mul hu) using 1
  ring

/-- Convexity of the squared modulus on a complex line segment. -/
theorem convexity {a b u v : ℝ → ℝ} {x p q : ℝ}
    (ha : HasDerivAt a (u x) x) (hu : HasDerivAt u (p*a x-q*b x) x)
    (hb : HasDerivAt b (v x) x) (hv : HasDerivAt v (p*b x+q*a x) x) :
    HasDerivAt (fun t => a t*u t + b t*v t)
      (u x ^ 2 + v x ^ 2 + p * (a x ^ 2 + b x ^ 2)) x := by
  convert (ha.fun_mul hu).fun_add (hb.fun_mul hv) using 1
  ring

/-- Test the target potential against an arbitrary curve at a point of the image. -/
theorem compatible {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {z F U : ℝ → E} {z' F' U' : E} {h mask : ℝ → ℝ} {x m : ℝ}
    (hz : HasDerivAt z z' x) (hu : HasDerivAt U U' x)
    (hf : HasDerivAt F F' x) (hm : HasDerivAt mask m x)
    (hh : HasDerivAt h ⟪F x, U'⟫ x)
    (hit : z x = U x) (hmask : mask x = 1) :
    HasDerivAt (fun t => h t + mask t * ⟪F t, z t - U t⟫) ⟪F x, z'⟫ x := by
  have H := hh.fun_add (hm.fun_mul (HasDerivAt.inner ℝ hf (hz.fun_sub hu)))
  simp only [hit, hmask, sub_self, inner_zero_right, inner_sub_right,
    mul_zero, one_mul, zero_add, add_zero, add_sub_cancel] at H
  simpa only [inner_sub_right] using H

theorem dominant {m : ℝ} (hm : m ≠ 0) (s c l : ℝ) (h : s^2 + c^2 = 1) :
    (1 - l^2/m)*c*c + (l^2*c^2 + m*s^2)/m = 1 := by
  field_simp
  linarith only [congrArg (fun t => m*t) h]

/-- The corrected equation holds even when the real wave vanishes. -/
theorem correction (g r a e q k p b : ℝ) (h : r + a*g + 2*e*q = 0) :
    r + 2*(e*q + g*k) + (p+b)*g + (a-2*k-p-b)*g = 0 := by
  linarith only [h]

end
end SharpFace
