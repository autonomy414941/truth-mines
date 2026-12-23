/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.InfinityChart
public import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The differential Jacobian of a Weierstrass secant

The chord polynomial gives the signed ratio of vertical denominators for the
derivative of a translated abscissa. This field-generic calculation is shared
by the actual real and complex invariant-differential measures.
-/

@[expose] public section

set_option autoImplicit false

open Polynomial WeierstrassCurve
open TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction
open scoped Topology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean

/-- The squared vertical denominator on an affine point is the native
two-division polynomial evaluated at its abscissa. -/
theorem nativeAffineDen_sq_eq_twoDivision {K : Type*} [Field K]
    (W : WeierstrassCurve K) {x y : K} (h : W.toAffine.Equation x y) :
    affineGradientY W x y ^ 2 = W.Ψ₂Sq.eval x := by
  simpa [WeierstrassCurve.Ψ₂Sq, affineGradientY, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆] using (Affine.den_duplication_eq h).symm

variable {K : Type*} [NontriviallyNormedField K] [DecidableEq K]

private abbrev den (W : WeierstrassCurve K) (x y : K) : K := affineGradientY W x y

private abbrev num (W : WeierstrassCurve K) (x y : K) : K := -affineGradientX W x y

private theorem chord_derivative_at_source (W : WeierstrassCurve K) {x y r s : K}
    (hP : W.toAffine.Equation x y) (hQ : W.toAffine.Equation r s) (hx : x ≠ r) :
    let m := (y-s)/(x-r)
    num W x y - den W x y*m = (x-r)*(x-W.toAffine.addX x r m) := by
  let m := (y-s)/(x-r)
  change num W x y - den W x y*m = (x-r)*(x-W.toAffine.addX x r m)
  have hp := congrArg (fun p : K[X] ↦ p.eval x)
    (W.toAffine.derivative_addPolynomial_slope hP hQ (fun h ↦ hx h.1))
  rw [W.toAffine.slope_of_X_ne hx] at hp
  change ((W.toAffine.addPolynomial x y m).derivative).eval x =
    (-((X - C x) * (X - C r) + (X - C x) * (X - C (W.toAffine.addX x r m)) +
          (X - C r) * (X - C (W.toAffine.addX x r m)))).eval x at hp
  rw [Affine.addPolynomial_eq] at hp
  simp [Cubic.toPoly, Polynomial.derivative_mul, Polynomial.derivative_pow, num, den,
    affineGradientX, affineGradientY] at hp ⊢
  linear_combination -hp

/-- The signed ratio in the invariant differential, using Mathlib's actual affine addition. -/
theorem nativeAffineAddX_hasDerivAt (W : WeierstrassCurve K) (Y : K → K) {x r s : K}
    (hP : W.toAffine.Equation x (Y x)) (hQ : W.toAffine.Equation r s)
    (hx : x ≠ r) (hy : affineGradientY W x (Y x) ≠ 0)
    (hY : HasDerivAt Y ((-affineGradientX W x (Y x)) / affineGradientY W x (Y x)) x) :
    let M : K → K := fun t ↦ (Y t-s)/(t-r)
    let U := W.toAffine.addX x r (M x)
    let V := W.toAffine.addY x r (Y x) (M x)
    HasDerivAt (fun t ↦ W.toAffine.addX t r (M t)) (affineGradientY W U V / affineGradientY W x (Y x)) x := by
  let M : K → K := fun t ↦ (Y t-s)/(t-r)
  let U := W.toAffine.addX x r (M x)
  let V := W.toAffine.addY x r (Y x) (M x)
  change HasDerivAt (fun t ↦ W.toAffine.addX t r (M t)) (den W U V / den W x (Y x)) x
  have hxr : x-r ≠ 0 := sub_ne_zero.mpr hx
  have hC : num W x (Y x) - den W x (Y x)*M x = (x-r)*(x-U) :=
    chord_derivative_at_source W hP hQ hx
  have h0 : HasDerivAt M
      ((num W x (Y x) / den W x (Y x) * (x-r) - (Y x-s)*1) / (x-r)^2) x :=
    HasDerivAt.div (hY.sub_const s) ((hasDerivAt_id x).sub_const r) hxr
  have hMeq : (num W x (Y x) / den W x (Y x) * (x-r) - (Y x-s)*1) / (x-r)^2 =
      (x-U)/den W x (Y x) := by
    calc
      _ = (num W x (Y x) - den W x (Y x)*M x) / (den W x (Y x)*(x-r)) := by
        unfold M
        field_simp [hxr,hy]
      _ = _ := by rw [hC]; field_simp [hxr,hy]
  rw [hMeq] at h0
  have h2 : HasDerivAt (fun t ↦ M t^2) (2*M x*((x-U)/den W x (Y x))) x := by
    convert HasDerivAt.mul h0 h0 using 1
    · ext t; simp [pow_two]
    · ring
  have ha := HasDerivAt.const_mul W.a₁ h0
  have hU₁ := HasDerivAt.sub (HasDerivAt.add h2 ha) (hasDerivAt_const x W.a₂)
  have hU₂ := HasDerivAt.sub hU₁ (hasDerivAt_id x)
  have hU : HasDerivAt (fun t ↦ M t^2 + W.a₁*M t - W.a₂ - t - r)
      (2*M x*((x-U)/den W x (Y x)) + W.a₁*((x-U)/den W x (Y x)) - 1) x := by
    convert HasDerivAt.sub hU₂ (hasDerivAt_const x r) using 1
    · funext t; rfl
    · ring
  have hV : den W U V = (2*M x + W.a₁)*(x-U) - den W x (Y x) := by
    unfold den affineGradientY V
    simp only [Affine.addY,Affine.negY,Affine.negAddY]
    change 2 * (-(M x * (U-x) + Y x) - W.a₁ * U - W.a₃) + W.a₁ * U + W.a₃ = _
    ring
  have hvd : den W U V / den W x (Y x) =
      2*M x*((x-U)/den W x (Y x)) + W.a₁*((x-U)/den W x (Y x)) - 1 := by
    rw [hV]
    field_simp [hy]
  rw [hvd]
  exact hU

omit [DecidableEq K] in
/-- The derivative of an affine ordinate satisfying the equation near a
regular x-coordinate, with the existing Weierstrass partial derivatives. -/
theorem nativeAffineOrdinate_hasDerivAt_of_equation (W : WeierstrassCurve K)
    {Y : K → K} {x d : K} (hY : HasDerivAt Y d x)
    (hEq : ∀ᶠ t in 𝓝 x, W.toAffine.Equation t (Y t))
    (hD : affineGradientY W x (Y x) ≠ 0) :
    HasDerivAt Y ((-affineGradientX W x (Y x)) / affineGradientY W x (Y x)) x := by
  let F (t : K) := (Y t)^2 + W.a₁*t*Y t + W.a₃*Y t
  let G (t : K) := t^3+W.a₂*t^2+W.a₄*t+W.a₆
  have hf : HasDerivAt F (2 * Y x * d + W.a₁ * (Y x + x*d) + W.a₃*d) x := by
    have h := ((hY.pow 2).add (((hasDerivAt_id x).const_mul W.a₁).mul hY)).add
      (hY.const_mul W.a₃)
    convert h using 1
    · rfl
    · simp [id]
      ring
  have hg : HasDerivAt G (3*x^2+2*W.a₂*x+W.a₄) x := by
    have hi := hasDerivAt_id x
    have h := (((hi.pow 3).add ((hi.pow 2).const_mul W.a₂)).add
      (hi.const_mul W.a₄)).add_const W.a₆
    convert h using 1
    · rfl
    · simp [id]
      ring
  have he : G =ᶠ[𝓝 x] F := hEq.mono fun t ht ↦
    ((Affine.equation_iff t (Y t)).mp ht).symm
  have h := (hf.congr_of_eventuallyEq he).unique hg
  have hd : d = num W x (Y x) / den W x (Y x) := by
    apply (eq_div_iff hD).2
    change d * affineGradientY W x (Y x) = -affineGradientX W x (Y x)
    unfold affineGradientX affineGradientY
    linear_combination h
  rw [← hd]
  exact hY

end TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean
