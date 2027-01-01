/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ExteriorCycle
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.StalkComponents

/-! # Independence of presentations in exterior products

The scheme-theoretic cycles of two isomorphic closed presentations in an
ambient scheme agree, including over nonperfect fields where local lengths
are essential. This permits using a given subscheme rather than rebuilding
its reduced closure from a chosen generic point.
-/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {X Y S V W : Scheme.{u}}

/-- An isomorphism transports every local length and every component of the
full fundamental cycle. -/
theorem fundamentalCycle_iso_apply [_root_.AlgebraicGeometry.IsNoetherian V]
    [_root_.AlgebraicGeometry.IsNoetherian W] (e : V ≅ W) (v : V) :
    fundamentalCycle W (e.hom v) = fundamentalCycle V v := by
  have hg : e.hom v ∈ genericPoints W ↔ v ∈ genericPoints V := by
    rw [mem_genericPoints_iff_coheight_zero,mem_genericPoints_iff_coheight_zero,
      coheight_zero_image_iff e.hom]
  have hℓ := length_of_ringEquiv (asIso (e.hom.stalkMap v)).commRingCatIsoToRingEquiv
  simp only [fundamentalCycle_apply,hg,genericMultiplicity,hℓ]

/-- Equality of the pushed fundamental cycles of isomorphic closed presentations. -/
theorem cycleExtend_fundamental_iso [_root_.AlgebraicGeometry.IsNoetherian X]
    (i : V ⟶ X) (j : W ⟶ X) [IsClosedImmersion i] [IsClosedImmersion j] (e : V ≅ W)
    (he : e.hom ≫ j = i) :
    letI := noetherian_of_immersion i
    letI := noetherian_of_immersion j
    cycleExtend (X := V) (Y := X) ⟨i,i.isClosedEmbedding.injective⟩ (fundamentalCycle V) =
      cycleExtend (X := W) (Y := X) ⟨j,j.isClosedEmbedding.injective⟩ (fundamentalCycle W) := by
  let := noetherian_of_immersion i
  let := noetherian_of_immersion j
  ext x
  have hpoint (v : V) : j (e.hom v) = i v := congrArg (fun g : V ⟶ X ↦ g v) he
  have hr : Set.range i = Set.range j := by
    rw [← he]
    change Set.range (j ∘ e.hom) = Set.range j
    have hs : Function.Surjective e.hom := e.hom.homeomorph.surjective
    rw [Set.range_comp,Set.range_eq_univ.mpr hs,Set.image_univ]
  by_cases h : x ∈ Set.range i
  · obtain ⟨v,rfl⟩ := h
    calc _ = fundamentalCycle V v := cycleExtend_apply_image (X := V) (Y := X)
                            ⟨i,i.isClosedEmbedding.injective⟩ _ v
         _ = fundamentalCycle W (e.hom v) := (fundamentalCycle_iso_apply e v).symm
         _ = _ := by
           rw [← hpoint v]
           exact (cycleExtend_apply_image (X := W) (Y := X)
             ⟨j,j.isClosedEmbedding.injective⟩ _ (e.hom v)).symm
  · rw [cycleExtend_apply_outside _ _ h, cycleExtend_apply_outside _ _ (hr ▸ h)]

/-- The cycle of an exterior product depends only on the isomorphism classes
of both closed presentations over their respective ambient factors. -/
theorem integralExteriorCycle_congr (f : X ⟶ S) (g : Y ⟶ S)
    [_root_.AlgebraicGeometry.IsNoetherian (pullback f g)]
    (A A' : IntegralSubscheme X) (B B' : IntegralSubscheme Y)
    (a : A.carrier ≅ A'.carrier) (b : B.carrier ≅ B'.carrier)
    (ha : a.hom ≫ A'.inclusion = A.inclusion) (hb : b.hom ≫ B'.inclusion = B.inclusion) :
    integralExteriorCycle f g A B = integralExteriorCycle f g A' B' := by
  let t := pullback.map (A.inclusion ≫ f) (B.inclusion ≫ g) (A'.inclusion ≫ f) (B'.inclusion ≫ g)
    a.hom b.hom (𝟙 S) (by simp [← Category.assoc,ha]) (by simp [← Category.assoc,hb])
  apply cycleExtend_fundamental_iso _ _ (asIso t)
  apply pullback.hom_ext
  · simp [t,subschemeProductInclusion,pullback.map,Category.assoc,← ha]
  · simp [t,subschemeProductInclusion,pullback.map,Category.assoc,← hb]

/-- In particular we can replace both canonical point closures by arbitrary
integral closed representatives, without any birational/normal hypotheses. -/
theorem integralExteriorCycle_eq_point_pair (f : X ⟶ S) (g : Y ⟶ S)
    [_root_.AlgebraicGeometry.IsNoetherian (pullback f g)] (A : IntegralSubscheme X) (B : IntegralSubscheme Y) :
    integralExteriorCycle f g A B = integralExteriorCycle f g
      (pointClosure X (A.inclusion (genericPoint A.carrier)))
      (pointClosure Y (B.inclusion (genericPoint B.carrier))) :=
  integralExteriorCycle_congr f g _ _ _ _ (pointClosureIso A) (pointClosureIso B)
    (pointClosureIso_over A) (pointClosureIso_over B)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
