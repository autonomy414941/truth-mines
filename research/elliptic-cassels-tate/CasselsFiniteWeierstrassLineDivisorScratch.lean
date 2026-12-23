import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.RingTheory.ClassGroup.Basic
import CasselsWeierstrassAnyTranslationScratch

set_option autoImplicit false
noncomputable section

namespace CasselsFiniteWeierstrassLineDivisorScratch

open WeierstrassCurve Affine CoordinateRing FractionalIdeal
open scoped Classical Polynomial.Bivariate nonZeroDivisors

variable {F : Type} [Field F] (W : WeierstrassCurve.Affine F) [W.IsElliptic]
local notation "R" => W.CoordinateRing
local notation "L" => W.FunctionField
local notation "I" => (FractionalIdeal R⁰ L)ˣ

def pointIdeal : W.Point → I
  | .zero => 1
  | .some _ _ h => CoordinateRing.XYIdeal' h

def coordUnit (z : R) (hz : z ≠ 0) : Lˣ :=
  Units.mk0 (algebraMap R L z) (fun h => hz ((IsFractionRing.injective R L) (by rwa [map_zero])))

private theorem principal_coordUnit (z : R) (hz : z ≠ 0) :
    ((toPrincipalIdeal R L (coordUnit W z hz)) : FractionalIdeal R⁰ L) =
      (Ideal.span {z} : FractionalIdeal R⁰ L) := by
  rw [coe_toPrincipalIdeal,coeIdeal_span_singleton]
  rfl

/-- The actual secant or tangent divided by the vertical line
through the sum; in the inverse-pair case use the vertical line. -/
def lineUnit : W.Point → W.Point → Lˣ
  | .zero, _ => 1
  | _, .zero => 1
  | .some x₁ y₁ _, .some x₂ y₂ _ =>
    if x₁ = x₂ ∧ y₁ = W.negY x₂ y₂ then
      coordUnit W (XClass W x₂) (XClass_ne_zero x₂)
    else
      let s := W.slope x₁ x₂ y₁ y₂
      let ℓ := linePolynomial x₁ y₁ s
      let x := W.addX x₁ x₂ s
      coordUnit W (YClass W ℓ) (YClass_ne_zero ℓ) /
        coordUnit W (XClass W x) (XClass_ne_zero x)

/-- The affine fractional-ideal identity of the geometric line
function holds over the given field, before algebraic closure. -/
theorem lineUnit_principal (P Q : W.Point) :
    toPrincipalIdeal R L (lineUnit W P Q) =
      pointIdeal W P * pointIdeal W Q / pointIdeal W (P+Q) := by
  cases P with
  | zero =>
    change toPrincipalIdeal R L 1 = 1 * pointIdeal W Q / pointIdeal W ((0 : W.Point) + Q)
    rw [zero_add,map_one,one_mul,div_self']
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero =>
      let P := Point.some x₁ y₁ h₁
      change toPrincipalIdeal R L 1 = pointIdeal W P * 1 / pointIdeal W (P + 0)
      rw [add_zero,map_one,mul_one,div_self']
    | some x₂ y₂ h₂ =>
      by_cases hxy : x₁ = x₂ ∧ y₁ = W.negY x₂ y₂
      · obtain ⟨hx,hy⟩ := hxy
        subst x₁
        subst y₁
        simp only [lineUnit,if_pos (show x₂ = x₂ ∧ W.negY x₂ y₂ = W.negY x₂ y₂ from ⟨rfl,rfl⟩)]
        rw [Point.add_of_Y_eq rfl rfl]
        change toPrincipalIdeal R L (coordUnit W (XClass W x₂) (XClass_ne_zero x₂)) =
          XYIdeal' h₁ * XYIdeal' h₂ / 1
        rw [_root_.div_one]
        apply Units.ext
        rw [principal_coordUnit,Units.val_mul,XYIdeal'_eq,XYIdeal'_eq,← coeIdeal_mul,XYIdeal_neg_mul h₂]
        rfl
      · let s := W.slope x₁ x₂ y₁ y₂
        let x := W.addX x₁ x₂ s
        let y := W.addY x₁ x₂ y₁ s
        let ℓ := linePolynomial x₁ y₁ s
        let u := coordUnit W (YClass W ℓ) (YClass_ne_zero ℓ)
        let v := coordUnit W (XClass W x) (XClass_ne_zero x)
        simp only [lineUnit,if_neg hxy]
        rw [Point.add_some hxy,map_div]
        let J₁ := XYIdeal' h₁
        let J₂ := XYIdeal' h₂
        let J₃ := XYIdeal' (nonsingular_add h₁ h₂ hxy)
        change toPrincipalIdeal R L u / toPrincipalIdeal R L v = J₁*J₂/J₃
        apply div_eq_div_iff_mul_eq_mul.mpr
        symm
        rw [mul_comm (J₁*J₂)]
        apply Units.ext
        change ((toPrincipalIdeal R L v : I) : FractionalIdeal R⁰ L) *
            (((J₁*J₂ : I)) : FractionalIdeal R⁰ L) =
          ((toPrincipalIdeal R L u : I) : FractionalIdeal R⁰ L) * (J₃ : FractionalIdeal R⁰ L)
        rw [show v = coordUnit W (XClass W x) (XClass_ne_zero x) from rfl,
          show u = coordUnit W (YClass W ℓ) (YClass_ne_zero ℓ) from rfl,
          principal_coordUnit,principal_coordUnit,Units.val_mul]
        change (XIdeal W x : FractionalIdeal R⁰ L) *
          ((XYIdeal W x₁ (Polynomial.C y₁) : FractionalIdeal R⁰ L) *
            (XYIdeal W x₂ (Polynomial.C y₂) : FractionalIdeal R⁰ L)) =
            (YIdeal W ℓ : FractionalIdeal R⁰ L) *
              (XYIdeal W x (Polynomial.C y) : FractionalIdeal R⁰ L)
        rw [← coeIdeal_mul,← coeIdeal_mul,← coeIdeal_mul]
        exact congrArg (fun J : Ideal R => (J : FractionalIdeal R⁰ L))
          (XYIdeal_mul_XYIdeal h₁.left h₂.left hxy)

theorem exists_line_principal (P Q : W.Point) :
    ∃ f : Lˣ, toPrincipalIdeal R L f =
      pointIdeal W P * pointIdeal W Q / pointIdeal W (P+Q) :=
  ⟨lineUnit W P Q,lineUnit_principal W P Q⟩

/-- A rational degree-zero relation with equal point sums is realized
by a genuine rational unit, even over a non-algebraically-closed
finite field of definition. -/
theorem exists_fourPoint_principal (P Q R₁ R₂ : W.Point) (h : P+Q = R₁+R₂) :
    ∃ f : Lˣ, toPrincipalIdeal R L f =
      pointIdeal W P * pointIdeal W Q / (pointIdeal W R₁ * pointIdeal W R₂) := by
  obtain ⟨p,hp⟩ := exists_line_principal W P Q
  obtain ⟨q,hq⟩ := exists_line_principal W R₁ R₂
  refine ⟨p/q,?_⟩
  rw [map_div,hp,hq,h,div_div_div_cancel_right]

#print axioms exists_line_principal
#print axioms exists_fourPoint_principal

end CasselsFiniteWeierstrassLineDivisorScratch
