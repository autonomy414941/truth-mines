module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Algebraic coordinates at infinity on a Weierstrass curve

The existing projective coordinates and chart equation, now over
an arbitrary field rather than requiring a complete normed field.
They are shared by the analytic identity-disc theory and the exact
short-model Vieta addition calculation.
-/

@[expose] public section

noncomputable section

open WeierstrassCurve

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction

variable {K : Type*} [Field K]

def fwLin (W : WeierstrassCurve K) (t : K) : K := W.a₁ * t + W.a₂ * t^2

def fwQuad (W : WeierstrassCurve K) (t : K) : K := W.a₃ + W.a₄ * t

def fw (W : WeierstrassCurve K) (t w : K) : K :=
  t^3 + fwLin W t * w + fwQuad W t * w^2 + W.a₆ * w^3

def fwJacobian (W : WeierstrassCurve K) (t w : K) : K :=
  1 - (fwLin W t + 2 * fwQuad W t * w + 3 * W.a₆ * w^2)

def nativeZ (W : WeierstrassCurve K) : W.toAffine.Point → K
  | .zero => 0
  | .some x y _ => -(x / y)

def nativeW (W : WeierstrassCurve K) : W.toAffine.Point → K
  | .zero => 0
  | .some _ y _ => -(y⁻¹)

@[simp] theorem nativeZ_zero (W : WeierstrassCurve K) :
    nativeZ W (0 : W.toAffine.Point) = 0 := rfl

@[simp] theorem nativeW_zero (W : WeierstrassCurve K) :
    nativeW W (0 : W.toAffine.Point) = 0 := rfl

/-- The usual local uniformizer in its equivalent quotient convention. -/
theorem nativeZ_some (W : WeierstrassCurve K) (x y : K) (h : W.toAffine.Nonsingular x y) :
    nativeZ W (.some x y h) = -x / y := by simp [nativeZ,neg_div]

/-- The auxiliary projective coordinate in its equivalent quotient convention. -/
theorem nativeW_some (W : WeierstrassCurve K) (x y : K) (h : W.toAffine.Nonsingular x y) :
    nativeW W (.some x y h) = -1 / y := by simp [nativeW,neg_div,one_div]

/-- The ordinary projective chart at infinity rewrites the affine
Weierstrass equation as the fixed-point equation in its coordinates. -/
theorem nativeEquation_chart_iff (W : WeierstrassCurve K) {t w : K} (hw : w ≠ 0) :
    W.toAffine.Equation (t/w) (-(w⁻¹)) ↔ fw W t w = w := by
  rw [Affine.equation_iff']
  have hmul : w^3 * ((-(w⁻¹))^2 + W.a₁*(t/w)*(-(w⁻¹)) + W.a₃*(-(w⁻¹)) -
      ((t/w)^3 + W.a₂*(t/w)^2 + W.a₄*(t/w)+ W.a₆)) = w - fw W t w := by
    unfold fw fwLin fwQuad
    field_simp [hw]; ring
  constructor
  · intro h
    have hh : w - fw W t w = 0 := by rw [← hmul,h,mul_zero]
    exact (sub_eq_zero.mp hh).symm
  · intro h
    exact (mul_eq_zero.mp (by rw [hmul,h,sub_self])).resolve_left (pow_ne_zero 3 hw)

theorem infinity_coords_recover {x y : K} (hy : y ≠ 0) :
    (-(x/y))/(-(y⁻¹))=x ∧ -((-(y⁻¹))⁻¹)=y := by
  constructor
  · field_simp [hy]
  · simp

def fwDifferenceDenom (W : WeierstrassCurve K) (t u v : K) : K :=
  1 - (fwLin W t + fwQuad W t * (u+v) + W.a₆ * (u^2+u*v+v^2))

def fwDifferenceNumer (W : WeierstrassCurve K) (s t u : K) : K :=
  s^2 + s*t + t^2 + W.a₁*u + W.a₂*(s+t)*u + W.a₄*u^2

theorem fwDifference_eq (W : WeierstrassCurve K) {s t u v : K}
    (hu : fw W s u = u) (hv : fw W t v = v) :
    (u-v) * fwDifferenceDenom W t u v = (s-t) * fwDifferenceNumer W s t u := by
  unfold fwDifferenceDenom fwDifferenceNumer fw fwLin fwQuad at *
  linear_combination -hu + hv

end TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction

end
