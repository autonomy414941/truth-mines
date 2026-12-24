/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.ExteriorCoefficient
public import TruthMines.Core.Geometry.EtaleMotives.ProductFiberMultiplicity

/-! # A vertical exterior product has exactly the length of the closed fibre

At codimension one over a divisor, the pulled-back component is generic:
its local ring has finite length by flat base change. This argument does not
assume that fibres or products are reduced or irreducible.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Order Module IsLocalRing
open scoped Classical
namespace TruthMines.Core.Geometry.EtaleMotives
universe u
variable {K : Type u} [Field K] {X Y : Scheme.{u}}

/-- The identity presentation of an integral scheme in itself. -/
def IntegralSubscheme.whole (T : Scheme.{u}) [IsIntegral T] : IntegralSubscheme T where
  carrier := T
  inclusion := 𝟙 _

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

/-- Finite local length detects a component generic point without a
reducedness assumption. -/
theorem generic_of_stalk_length_finite {T : Scheme.{u}} (t : T)
    (h : length (T.presheaf.stalk t) (T.presheaf.stalk t) ≠ ⊤) : t ∈ genericPoints T := by
  have hA := (isFiniteLength_iff_isNoetherian_isArtinian.mp (Module.length_ne_top_iff.mp h)).2
  have hdim := Ring.krullDimLE_iff.mp (isArtinianRing_iff_krullDimLE_zero.mp hA)
  rw [ringKrullDim_stalk_eq_coheight] at hdim
  apply (mem_genericPoints_iff_coheight_zero t).mpr
  apply le_antisymm _ bot_le
  exact_mod_cast hdim

/-- Coefficient at a vertical divisor of the inverse image of its integral
base divisor, expressed by the *real* closed-fibre length. -/
theorem vertical_integralExteriorCycle_eq_fiberLength [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian X]
    (f : X ⟶ Spec (.of K)) (g : Y ⟶ Spec (.of K)) [AlgebraicGeometry.IsNoetherian (pullback f g)]
    (A : IntegralSubscheme X) (z : (pullback f g : Scheme.{u}))
    (hx : pullback.fst f g z = A.inclusion (genericPoint A.carrier))
    (hz : coheight z = 1) (hv : coheight (pullback.fst f g z) = 1) :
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
  let U := X.presheaf.stalk (j (I t))
  let V := (pullback f g : Scheme.{u}).presheaf.stalk (I t)
  let φ := (j.stalkMap (I t)).hom
  let := φ.toAlgebra
  let : Module.Flat U V := AlgebraicGeometry.Flat.stalkMap j (I t)
  let : Ring.KrullDimLE 1 V := krullDimLE_of_coheight_le hz.le
  have hm : maximalIdeal U ≠ ⊥ := by
    intro h
    have hd := ringKrullDim_stalk_eq_coheight (j (I t))
    rw [hv] at hd
    exact zero_ne_one ((ringKrullDim_eq_zero_of_isField (isField_iff_maximalIdeal_eq.mpr h)).symm.trans hd)
  have hf := closedFiber_length_lt_top U V hm
  have ht := generic_of_stalk_length_finite t ((le_of_eq hℓ).trans_lt hf).ne
  change integralExteriorCycle f g A B (I t) = _
  rw [integralExteriorCycle_coefficient f g A B t,ite_eq_left ht]
  exact congrArg (fun z : ℕ∞ ↦ (z.toNat : ℤ)) hℓ

/-- Multiplication by a full integral second factor involves no auxiliary
choice of presentation of its generic point. -/
theorem exteriorCycle_fundamental_apply [IsIntegral Y] [AlgebraicGeometry.IsNoetherian Y]
    [CompactSpace X] (f : X ⟶ Spec (.of K)) (g : Y ⟶ Spec (.of K))
    [AlgebraicGeometry.IsNoetherian (pullback f g)] (a : AlgebraicCycle X ℤ) (z : (pullback f g : Scheme.{u})) :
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

end TruthMines.Core.Geometry.EtaleMotives
