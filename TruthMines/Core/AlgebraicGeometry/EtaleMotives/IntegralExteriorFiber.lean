/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ExteriorCoefficient
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FlatPullCycles
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowRelationCycles

/-! # A vertical exterior product has exactly the length of the closed fibre

At codimension one over a divisor, the pulled-back component is generic:
its local ring has finite length by flat base change. This argument does not
assume that fibres or products are reduced or irreducible.
-/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Order Module IsLocalRing
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {K : Type u} [Field K] {X Y : Scheme.{u}}

/-- The identity presentation of an integral scheme in itself. -/
private theorem whole_product_square [IsIntegral Y] (f : X ⟶ Spec (.of K)) (g : Y ⟶ Spec (.of K))
    (A : IntegralSubscheme X) :
    IsPullback (subschemeProductInclusion f g A (.whole Y))
      (pullback.fst (A.inclusion ≫ f) ((IntegralSubscheme.whole Y).inclusion ≫ g))
      (pullback.fst f g) A.inclusion := by
  let I := subschemeProductInclusion f g A (.whole Y)
  let r := pullback.fst (A.inclusion ≫ f) ((IntegralSubscheme.whole Y).inclusion ≫ g)
  let s := pullback.snd (A.inclusion ≫ f) ((IntegralSubscheme.whole Y).inclusion ≫ g)
  have h₁ : I ≫ pullback.fst f g = r ≫ A.inclusion := pullback.lift_fst ..
  have h₂ : I ≫ pullback.snd f g = s := (pullback.lift_snd ..).trans (Category.comp_id _)
  apply IsPullback.of_right (h₁₂ := pullback.snd f g) _ h₁ (IsPullback.of_hasPullback f g).flip
  rw [h₂]
  have e : (IntegralSubscheme.whole Y).inclusion ≫ g = g := Category.id_comp g
  exact (congrArg (fun k ↦ IsPullback s r k (A.inclusion ≫ f)) e).mp
    (IsPullback.of_hasPullback _ _).flip

/-- Coefficient over the generic point of any integral closed image, in all codimensions. -/
theorem integralExteriorCycle_whole_fiberLength [IsIntegral Y]
    (f : X ⟶ Spec (.of K)) (g : Y ⟶ Spec (.of K)) [_root_.AlgebraicGeometry.IsNoetherian (pullback f g)]
    (A : IntegralSubscheme X) (z : (pullback f g : Scheme.{u}))
    (hx : pullback.fst f g z = A.inclusion (genericPoint A.carrier))
    :
    integralExteriorCycle f g A (.whole Y) z =
      ((length ((pullback f g : Scheme.{u}).presheaf.stalk z)
        ((pullback f g : Scheme.{u}).presheaf.stalk z ⧸
          (maximalIdeal (X.presheaf.stalk (pullback.fst f g z))).map ((pullback.fst f g).stalkMap z).hom)).toNat : ℤ) := by
  let B := IntegralSubscheme.whole Y
  let I := subschemeProductInclusion f g A B
  let r := pullback.fst (A.inclusion ≫ f) (B.inclusion ≫ g)
  let j := pullback.fst f g
  have sq := whole_product_square f g A
  have hr : z ∈ Set.range I := by
    rw [show Set.range I = _ from Scheme.Pullback.range_map (A.inclusion ≫ f) (B.inclusion ≫ g) f g A.inclusion B.inclusion (𝟙 _) (Category.comp_id _) (Category.comp_id _)]
    exact ⟨⟨_,hx.symm⟩,⟨pullback.snd f g z,rfl⟩⟩
  obtain ⟨t,rfl⟩ := hr
  have hrt : r t = genericPoint A.carrier := A.inclusion.isClosedEmbedding.injective
    ((congrArg (fun b ↦ (b : pullback (A.inclusion ≫ f) (B.inclusion ≫ g) ⟶ X) t) sq.w).symm.trans hx)
  have hℓ := inverseImage_stalk_length_over_generic sq t hrt
  letI := productSubschemeNoetherian f g A B
  change integralExteriorCycle f g A B (I t) = _
  rw [integralExteriorCycle_coefficient f g A B t,← fundamentalCycle_apply,fundamentalCycle_length]
  exact congrArg (fun z : ℕ∞ ↦ (z.toNat : ℤ)) hℓ

/-- Coefficient at a vertical divisor of the inverse image of its integral
base divisor, expressed by the *real* closed-fibre length. -/
theorem vertical_integralExteriorCycle_eq_fiberLength [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian X]
    (f : X ⟶ Spec (.of K)) (g : Y ⟶ Spec (.of K)) [_root_.AlgebraicGeometry.IsNoetherian (pullback f g)]
    (A : IntegralSubscheme X) (z : (pullback f g : Scheme.{u}))
    (hx : pullback.fst f g z = A.inclusion (genericPoint A.carrier))
    (hz : coheight z = 1) (hv : coheight (pullback.fst f g z) = 1) :
    integralExteriorCycle f g A (.whole Y) z =
      ((length ((pullback f g : Scheme.{u}).presheaf.stalk z)
        ((pullback f g : Scheme.{u}).presheaf.stalk z ⧸
          (maximalIdeal (X.presheaf.stalk (pullback.fst f g z))).map ((pullback.fst f g).stalkMap z).hom)).toNat : ℤ) :=
  integralExteriorCycle_whole_fiberLength f g A z hx

/-- Multiplication by a full integral second factor involves no auxiliary
choice of presentation of its generic point. -/
theorem exteriorCycle_fundamental_apply [IsIntegral Y] [_root_.AlgebraicGeometry.IsNoetherian Y]
    [CompactSpace X] (f : X ⟶ Spec (.of K)) (g : Y ⟶ Spec (.of K))
    [_root_.AlgebraicGeometry.IsNoetherian (pullback f g)] (a : AlgebraicCycle X ℤ) (z : (pullback f g : Scheme.{u})) :
    exteriorCycle f g a (fundamentalCycle Y) z = a (pullback.fst f g z) *
      integralExteriorCycle f g (pointClosure X (pullback.fst f g z)) (.whole Y) z := by
  let A := pointClosure X (pullback.fst f g z)
  let B := IntegralSubscheme.whole Y
  have h : integralExteriorCycle f g A B = integralExteriorCycle f g A (pointClosure Y (genericPoint Y)) :=
    integralExteriorCycle_congr f g A A B _ (Iso.refl _) (pointClosureIso B) (Category.id_comp _) (pointClosureIso_over B)
  rw [exteriorCycle_apply, fundamentalCycle_of_integral]
  by_cases hy : pullback.snd f g z = genericPoint Y
  · rw [ite_eq_left hy,hy,mul_one,← h]
  · rw [ite_eq_right hy,mul_zero,zero_mul]
    have hn : integralExteriorCycle f g A B z = 0 := Classical.byContradiction
      (fun he ↦ hy (integralExteriorCycle_factors_of_ne_zero f g A B z he).2)
    exact (mul_eq_zero_of_right _ hn).symm

/-- For an integral second factor the exterior product with its fundamental
cycle agrees, including every nonreduced fibre coefficient, with flat
pullback along the first projection. -/
theorem fiberPullCycle_eq_exterior_fundamental [IsIntegral Y] [_root_.AlgebraicGeometry.IsNoetherian Y]
    [CompactSpace X] (f : X ⟶ Spec (.of K)) (g : Y ⟶ Spec (.of K))
    [LocallyOfFiniteType g] [QuasiCompact g] [_root_.AlgebraicGeometry.IsNoetherian (pullback f g)]
    (a : AlgebraicCycle X ℤ) :
    fiberPullCycle (pullback.fst f g) a = exteriorCycle f g a (fundamentalCycle Y) := by
  ext z
  rw [fiberPullCycle_stalk,exteriorCycle_fundamental_apply]
  rw [integralExteriorCycle_whole_fiberLength f g _ _ (pointClosure_generic _).symm]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
