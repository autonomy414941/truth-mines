import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Formula
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace CasselsWeierstrassSecantDivisorScratch

open WeierstrassCurve Affine

variable {F : Type} [Field F] (W : WeierstrassCurve.Affine F)

/-- Cancellation in the genuine Weierstrass secant formula. With the
generic x and y of pole orders two and three, both displayed coordinate
differences have positive order at the origin. No derivative is assumed
nonzero in the identities. -/
theorem secant_coordinate_differences {a b x y : F}
    (hab : W.Equation a b) (hxy : W.Equation x y) (hne : x ≠ a) :
    let s := (y - b) / (x - a)
    let A := 2 * b + W.a₁ * a + W.a₃
    let B := 3 * a ^ 2 + 2 * W.a₂ * a + W.a₄ - W.a₁ * b
    let u := W.addX a x s - a
    let v := W.addY a x b s - b
    u = (B - A * s) / (x - a) ∧
      v = (A * (u + W.a₂ + 3 * a) - B * (s + W.a₁)) / (x - a) := by
  let s := (y-b)/(x-a)
  let A := 2*b+W.a₁*a+W.a₃
  let B := 3*a^2+2*W.a₂*a+W.a₄-W.a₁*b
  let u := W.addX a x s-a
  let v := W.addY a x b s-b
  have h₁ : u = (B-A*s)/(x-a) := by
    rw [Affine.equation_iff'] at hab hxy
    dsimp [u,B,A,s,Affine.addX]
    field_simp [sub_ne_zero.mpr hne]
    linear_combination hxy - hab
  have h₂ : v = -(s+W.a₁)*u-A := by
    dsimp [v,u,A,Affine.addY,Affine.negAddY,Affine.negY]
    ring
  have h₃ : u+W.a₂+3*a+(x-a)=s^2+W.a₁*s := by
    dsimp [u,Affine.addX]
    ring
  have h₁' := (eq_div_iff (sub_ne_zero.mpr hne)).mp h₁
  refine ⟨h₁,(eq_div_iff (sub_ne_zero.mpr hne)).mpr ?_⟩
  change v * (x-a) = A * (u+W.a₂+3*a) - B * (s+W.a₁)
  rw [h₂]
  linear_combination -(s+W.a₁)*h₁' - A*h₃

#print axioms secant_coordinate_differences

end CasselsWeierstrassSecantDivisorScratch
