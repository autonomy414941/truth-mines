/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.AffinePointChange
public import Mathlib.Algebra.Algebra.Hom.Rat

/-!
# Functorial maps on integral short Weierstrass models

A field homomorphism preserves the actual nonsingular affine point
group of an integral short Weierstrass model. In characteristic zero
the maps are the native Mathlib point maps on the rational base-changed
curve, transported to the concrete short models. They preserve the
affine coordinates, are injective, and respect identity and composition.
-/

@[expose] public noncomputable section

open WeierstrassCurve WeierstrassCurve.Affine

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

theorem shortNonsingular_map {F₁ F₂ : Type*} [Field F₁] [Field F₂] {A B : ℤ}
    (f : F₁ →+* F₂) {x y : F₁}
    (hns : (shortWeierstrassCurve (A : F₁) (B : F₁)).toAffine.Nonsingular x y) :
    (shortWeierstrassCurve (A : F₂) (B : F₂)).toAffine.Nonsingular (f x) (f y) := by
  have hW : (shortWeierstrassCurve (A : F₁) (B : F₁)).toAffine.map f =
      (shortWeierstrassCurve (A : F₂) (B : F₂)).toAffine := by
    ext <;> simp [shortWeierstrassCurve]
  rw [← hW]
  exact ((shortWeierstrassCurve (A : F₁) (B : F₁)).toAffine.map_nonsingular
    (f := f) f.injective x y).mpr hns

/-- Functorial group homomorphism on short Weierstrass points induced by any ring homomorphism
`f : F₁ →+* F₂` between characteristic-zero fields. -/
def mapShortPointRingHom {F₁ F₂ : Type*} [Field F₁] [CharZero F₁] [DecidableEq F₁]
    [Field F₂] [CharZero F₂] [DecidableEq F₂] (A B : ℤ) (f : F₁ →+* F₂) :
    (shortWeierstrassCurve (A : F₁) (B : F₁)).toAffine.Point →+
      (shortWeierstrassCurve (A : F₂) (B : F₂)).toAffine.Point :=
  (affineCurveEqPointEquiv (by
    ext <;> simp [Affine.baseChange, shortWeierstrassCurve] :
      Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine F₂ =
        (shortWeierstrassCurve (A : F₂) (B : F₂)).toAffine)).toAddMonoidHom.comp
    ((Affine.Point.map (W' := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine) f.toRatAlgHom).comp
      (affineCurveEqPointEquiv (by
        ext <;> simp [Affine.baseChange, shortWeierstrassCurve] :
          Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine F₁ =
            (shortWeierstrassCurve (A : F₁) (B : F₁)).toAffine)).symm.toAddMonoidHom)

theorem mapShortPointRingHom_some {F₁ F₂ : Type*} [Field F₁] [CharZero F₁] [DecidableEq F₁]
    [Field F₂] [CharZero F₂] [DecidableEq F₂] (A B : ℤ) (f : F₁ →+* F₂) (x y : F₁)
    (hns : (shortWeierstrassCurve (A : F₁) (B : F₁)).toAffine.Nonsingular x y) :
    mapShortPointRingHom A B f (Point.some x y hns) =
      Point.some (f x) (f y) (shortNonsingular_map f hns) := by
  have h1 : (affineCurveEqPointEquiv (by
      ext <;> simp [Affine.baseChange, shortWeierstrassCurve] :
        Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine F₁ =
          (shortWeierstrassCurve (A : F₁) (B : F₁)).toAffine)).symm (Point.some x y hns) =
      Point.some x y (by
        have h : Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine F₁ =
            (shortWeierstrassCurve (A : F₁) (B : F₁)).toAffine := by
          ext <;> simp [Affine.baseChange, shortWeierstrassCurve]
        rwa [h]) := rfl
  dsimp only [mapShortPointRingHom, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  rw [h1, Affine.Point.map_some]
  rfl

theorem mapShortPointRingHom_injective {F₁ F₂ : Type*} [Field F₁] [CharZero F₁] [DecidableEq F₁]
    [Field F₂] [CharZero F₂] [DecidableEq F₂] (A B : ℤ) (f : F₁ →+* F₂) :
    Function.Injective (mapShortPointRingHom A B f) := by
  have e₁ : Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine F₁ =
      (shortWeierstrassCurve (A : F₁) (B : F₁)).toAffine := by
    ext <;> simp [Affine.baseChange, shortWeierstrassCurve]
  have e₂ : Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine F₂ =
      (shortWeierstrassCurve (A : F₂) (B : F₂)).toAffine := by
    ext <;> simp [Affine.baseChange, shortWeierstrassCurve]
  exact (affineCurveEqPointEquiv e₂).injective.comp
    ((Point.map_injective (W' := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine)
      f.toRatAlgHom).comp (affineCurveEqPointEquiv e₁).symm.injective)

theorem mapShortPointRingHom_id
    {F : Type*} [Field F] [CharZero F] [DecidableEq F]
    (A B : ℤ) (P : (shortWeierstrassCurve (A : F) (B : F)).toAffine.Point) :
    mapShortPointRingHom A B (RingHom.id F) P = P := by
  cases P with
  | zero => exact map_zero _
  | @some x y hns => exact mapShortPointRingHom_some A B (RingHom.id F) x y hns

theorem mapShortPointRingHom_comp
    {F₁ F₂ F₃ : Type*} [Field F₁] [CharZero F₁] [DecidableEq F₁]
    [Field F₂] [CharZero F₂] [DecidableEq F₂] [Field F₃] [CharZero F₃] [DecidableEq F₃]
    (A B : ℤ) (f : F₁ →+* F₂) (g : F₂ →+* F₃)
    (P : (shortWeierstrassCurve (A : F₁) (B : F₁)).toAffine.Point) :
    mapShortPointRingHom A B (g.comp f) P =
      mapShortPointRingHom A B g (mapShortPointRingHom A B f P) := by
  cases P with
  | zero =>
    exact (map_zero (mapShortPointRingHom A B (g.comp f))).trans
      ((congrArg (mapShortPointRingHom A B g) (map_zero (mapShortPointRingHom A B f))).trans
        (map_zero (mapShortPointRingHom A B g))).symm
  | @some x y hns =>
    rw [mapShortPointRingHom_some, mapShortPointRingHom_some, mapShortPointRingHom_some]
    rfl

end TruthMines.Core.NumberTheory.EllipticArithmetic
