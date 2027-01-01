/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.ChangeAmbient
/-! # Deformation to the normal cone under change of ambient scheme
The comparison with the ordinary fiber product is a closed immersion for
every morphism and an isomorphism for flat morphisms. Both statements are
on actual schemes glued on simultaneous affine charts. -/

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.ChangeAmbient
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {X Y : Scheme.{u}} (f : Y ⟶ X) (I : X.IdealSheafData)
abbrev affineTarget (A : Pair f) := pullback (Spec.map (scalar A)) (toOriginal (I.ideal (tgt A)))
abbrev target := pullback f (globalToOriginal I)

def affineTargetChart (A : Pair f) : affineTarget f I A ⟶ target f I :=
  pullback.lift (pullback.fst _ _ ≫ (src A).property.fromSpec)
    (pullback.snd _ _ ≫ (gluing I).cover.f (tgt A)) (by
      rw [Category.assoc,Category.assoc,chartOriginal,
        ←IsAffineOpen.SpecMap_appLE_fromSpec f (tgt A).property (src A).property A.property]
      exact pullback.condition_assoc (f := Spec.map (scalar A)) (g := toOriginal (I.ideal (tgt A))) _)

theorem chartSpecCartesian {T : Scheme.{u}} (J : T.IdealSheafData) (U : T.affineOpens) :
    IsPullback ((gluing J).cover.f U) (toOriginal (J.ideal U))
      (globalToOriginal J) U.property.fromSpec := by
  apply (chartIsPullback J U).flip.of_iso (.refl _) (.refl _) U.property.isoSpec (.refl _)
  · simp
  · simp
  · simp
  · simp

theorem affineTargetChartCartesian (A : Pair f) :
    IsPullback (affineTargetChart f I A) (pullback.fst _ _) (pullback.fst f (globalToOriginal I))
      (src A).property.fromSpec := by
  apply IsPullback.of_right _ (pullback.lift_fst ..) ((IsPullback.of_hasPullback f (globalToOriginal I)).flip)
  rw [pullback.lift_snd,
    ←IsAffineOpen.SpecMap_appLE_fromSpec f (tgt A).property (src A).property A.property]
  exact ((IsPullback.of_hasPullback (Spec.map (scalar A)) (toOriginal (I.ideal (tgt A)))).flip).paste_horiz
    (chartSpecCartesian I (tgt A))

def affineComparison (A : Pair f) :
    deformationScheme ((I.comap f).ideal (src A)) ⟶ affineTarget f I A :=
  pullback.lift (toOriginal _) (changeChart I A) (morphism_toOriginal ..).symm

private theorem affineClosed_of_map {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    (J : Ideal R) (K : Ideal S) (e : J.map φ = K) :
    IsClosedImmersion (pullback.lift (toOriginal K) (NormalDeformation.morphism φ J K e.le)
      (morphism_toOriginal φ J K e.le).symm) := by
  subst K
  let := φ.toAlgebra
  have h : pullback.lift (toOriginal (J.map φ)) (NormalDeformation.morphism φ J (J.map φ) le_rfl)
       (morphism_toOriginal φ J (J.map φ) le_rfl).symm = deformationBaseComparison (S := S) J := by
    apply pullback.hom_ext
    · exact (pullback.lift_fst ..).trans (deformationBaseComparison_fst (S := S) J).symm
    · exact (pullback.lift_snd ..).trans (deformationBaseComparison_snd (S := S) J).symm
  rw [h]
  infer_instance

instance (A : Pair f) : IsClosedImmersion (affineComparison f I A) :=
  affineClosed_of_map (scalar A).hom (I.ideal (tgt A)) ((I.comap f).ideal (src A))
    (ideal_comap_chart f I _ _ A.property).symm

theorem affineComparison_over (A : Pair f) :
    (gluing (I.comap f)).cover.f (src A) ≫ comparison f I =
      affineComparison f I A ≫ affineTargetChart f I A := by
  apply pullback.hom_ext
  · simpa only [Category.assoc,comparison_fst,affineTargetChart,pullback.lift_fst,
      affineComparison,pullback.lift_fst_assoc] using chartOriginal (I.comap f) (src A)
  · simpa only [Category.assoc,comparison_snd,affineTargetChart,pullback.lift_snd,
      affineComparison,pullback.lift_snd_assoc] using morphism_on_chart f I A

theorem affineComparisonCartesian (A : Pair f) :
    IsPullback ((gluing (I.comap f)).cover.f (src A)) (affineComparison f I A)
      (comparison f I) (affineTargetChart f I A) := by
  apply IsPullback.of_bot _ (affineComparison_over f I A) (affineTargetChartCartesian f I A)
  rw [show affineComparison f I A ≫ pullback.fst _ _ = _ from pullback.lift_fst ..,comparison_fst]
  exact chartSpecCartesian (I.comap f) (src A)

instance (A : Pair f) : IsOpenImmersion (affineTargetChart f I A) :=
  MorphismProperty.of_isPullback (affineTargetChartCartesian f I A).flip
    (inferInstance : IsOpenImmersion (src A).property.fromSpec)

def targetCover : (target f I).OpenCover where
  I₀ := Pair f
  X := affineTarget f I
  f := affineTargetChart f I
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x ↦ ?_,inferInstance⟩
    let p := pullback.fst f (globalToOriginal I)
    obtain ⟨A,hx,_,_⟩ := RelativeAffinePair.exists_pair f _ (affineBasis X) (p x)
      (TopologicalSpace.Opens.mem_top _) (TopologicalSpace.Opens.mem_top _)
    have hy : p x ∈ Set.range (src A).property.fromSpec := by
      rw [IsAffineOpen.range_fromSpec]
      exact hx
    obtain ⟨v,hv⟩ := (Scheme.Pullback.range_fst (f := p) (g := (src A).property.fromSpec)).ge hy
    let h := affineTargetChartCartesian f I A
    refine ⟨A,⟨h.isoPullback.inv v,?_⟩⟩
    exact (congrArg (fun t ↦ t v) h.isoPullback_inv_fst).trans hv

instance : IsClosedImmersion (comparison f I) := by
  apply (IsZariskiLocalAtTarget.iff_of_openCover (P := @IsClosedImmersion) (targetCover f I)).mpr
  intro A
  change IsClosedImmersion (pullback.snd (comparison f I) (affineTargetChart f I A))
  rw [← (affineComparisonCartesian f I A).isoPullback_inv_snd]
  infer_instance

private theorem affineIso_of_map {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (hφ : φ.Flat)
    (J : Ideal R) (K : Ideal S) (e : J.map φ = K) :
    IsIso (pullback.lift (toOriginal K) (NormalDeformation.morphism φ J K e.le)
      (morphism_toOriginal φ J K e.le).symm) := by
  subst K
  let := φ.toAlgebra
  let : Module.Flat R S := hφ
  exact (affineCartesian (S := S) J).isoPullback.isIso_hom

instance [Flat f] (A : Pair f) : IsIso (affineComparison f I A) :=
  affineIso_of_map (scalar A).hom (Scheme.Hom.flat_appLE f (tgt A).property (src A).property A.property)
    (I.ideal (tgt A)) _ (ideal_comap_chart f I _ _ A.property).symm

instance [Flat f] : IsIso (comparison f I) := by
  apply (IsZariskiLocalAtTarget.iff_of_openCover (P := MorphismProperty.isomorphisms Scheme)
    (targetCover f I)).mpr
  intro A
  change IsIso (pullback.snd (comparison f I) (affineTargetChart f I A))
  rw [← (affineComparisonCartesian f I A).isoPullback_inv_snd]
  infer_instance

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.ChangeAmbient