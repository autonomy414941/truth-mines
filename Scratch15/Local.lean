import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.LocalEulerMass
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
noncomputable section
namespace Projection

open WeierstrassCurve
open TruthMines.Core.NumberTheory.EllipticArithmetic.RationalEuler
open scoped Classical

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)

def linearPart (a b : R) := b * (W.a₁ * a + W.a₃ * b)
def cubicPart (a b : R) :=
  b * (a ^ 3 + W.a₂ * a ^ 2 * b + W.a₄ * a * b ^ 2 + W.a₆ * b ^ 3)
def disc (a b : R) :=
  b * (4 * a ^ 3 + W.b₂ * a ^ 2 * b + 2 * W.b₄ * a * b ^ 2 + W.b₆ * b ^ 3)
def residual (a b y : R) :=
  y ^ 2 + linearPart W a b * y - cubicPart W a b

theorem completeSquare (a b y : R) :
    (2 * y + linearPart W a b) ^ 2 - disc W a b = 4 * residual W a b y := by
  simp only [residual, disc, linearPart, cubicPart, b₂, b₄, b₆]
  ring

theorem affine (a y : R) :
    residual W a 1 y = 0 ↔ W.toAffine.Equation a y := by
  rw [residual, sub_eq_zero, Affine.equation_iff]
  simp only [linearPart, cubicPart, toAffine, one_pow, mul_one, one_mul, add_mul,
    mul_assoc, add_assoc]

theorem rescale (u a b y : R) :
    residual W (u*a) (u*b) (u^2*y) = u^4 * residual W a b y := by
  simp only [residual, linearPart, cubicPart]
  ring

variable {K : Type*} [Field K] (E : WeierstrassCurve K) [E.IsElliptic]

def Cone (E : WeierstrassCurve K) :=
  {v : K × K × K // (v.1 ≠ 0 ∨ v.2.1 ≠ 0) ∧ residual E v.1 v.2.1 v.2.2 = 0}

abbrev Fib (E : WeierstrassCurve K) :=
  {v : K × K // E.toAffine.Equation v.1 v.2}

def scalePoint (E : WeierstrassCurve K) : Kˣ × Option (Fib E) → Cone E
  | (u, none) => ⟨(u,0,0),Or.inl u.ne_zero,by simp [residual, linearPart, cubicPart]⟩
  | (u, some P) =>
      ⟨(u*P.val.1,(u : K), (u : K)^2 * P.val.2),Or.inr u.ne_zero,by
        have h := rescale E u P.val.1 1 P.val.2
        rw [(affine ..).mpr P.property, mul_one, mul_zero] at h
        exact h⟩

theorem scalePoint_bijective (E : WeierstrassCurve K) :
    Function.Bijective (scalePoint E) := by
  constructor
  · rintro ⟨u, _|⟨⟨a,b⟩,h⟩⟩ ⟨v, _|⟨⟨c,d⟩,k⟩⟩ he
    · have ha := congrArg (fun t : Cone E ↦ t.val.1) he
      have hu : u = v := Units.ext ha
      rw [hu]
    · exact (v.ne_zero (congrArg (fun t : Cone E ↦ t.val.2.1) he.symm)).elim
    · exact (u.ne_zero (congrArg (fun t : Cone E ↦ t.val.2.1) he)).elim
    · have hu : u = v := Units.ext (congrArg (fun t : Cone E ↦ t.val.2.1) he)
      subst v
      have ha : a = c := mul_left_cancel₀ u.ne_zero (congrArg (fun t : Cone E ↦ t.val.1) he)
      have hb : b = d :=
        mul_left_cancel₀ (pow_ne_zero 2 u.ne_zero) (congrArg (fun t : Cone E ↦ t.val.2.2) he)
      subst c d
      rfl
  · rintro ⟨⟨a,b,y⟩,hab,h⟩
    change a ≠ 0 ∨ b ≠ 0 at hab
    change residual E a b y = 0 at h
    by_cases hb : b = 0
    · subst b
      have ha := hab.resolve_right (not_not.mpr rfl)
      have hy : y = 0 := by simpa [residual, linearPart, cubicPart] using h
      subst y
      exact ⟨(Units.mk0 a ha, none), rfl⟩
    · have hmul : b * (a/b) = a := mul_div_cancel₀ _ hb
      have hmul' : b^2 * (y/b^2) = y := mul_div_cancel₀ _ (pow_ne_zero _ hb)
      have hxy : E.toAffine.Equation (a/b) (y/b^2) := by
        rw [← affine]
        apply (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 4 hb)
        rw [← rescale, hmul, hmul', mul_one]
        exact h
      refine ⟨(Units.mk0 b hb, some ⟨(a/b,y/b^2),hxy⟩), Subtype.ext ?_⟩
      change (b * (a/b), b, b^2 * (y/b^2)) = (a,b,y)
      rw [hmul, hmul']

theorem card_cone :
    Nat.card (Cone E) = (Nat.card K - 1) * Nat.card E.toAffine.Point := by
  let e : Kˣ × Option (Fib E) ≃ Cone E := Equiv.ofBijective _ (scalePoint_bijective E)
  rw [← Nat.card_congr e, Nat.card_prod, Nat.card_units, Nat.card_congr (Affine.pointEquiv E)]
  rfl

end Projection
