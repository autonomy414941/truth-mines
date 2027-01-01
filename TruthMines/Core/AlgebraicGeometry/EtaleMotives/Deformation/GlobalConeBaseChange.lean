/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.GlobalDeformationBaseChange
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.GlobalNormalCone
/-! # The intrinsic normal cone under arbitrary base change
For arbitrary schemes and an arbitrary morphism, the cone of the inverse-image centre embeds as
a closed subscheme of the pullback of the old cone over the old centre;
the embedding is an isomorphism for flat base change. Both projections
are identified, and no regularity or reducedness is assumed. -/

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.ChangeAmbient
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {X Y : Scheme.{u}} (f : Y ⟶ X) (I : X.IdealSheafData)
variable {k : Type u} [CommRing k] (s : X ⟶ Spec (CommRingCat.of k))

theorem respectScalars (A : Pair f) (a : k) :
    (scalar A).hom (scalarRestriction s (tgt A) a) = scalarRestriction (f ≫ s) (src A) a := by
  unfold scalarRestriction scalar
  change ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ s.appLE ⊤ (tgt A).val (by simp) ≫
    f.appLE (tgt A).val (src A).val A.property) a = _
  rw [Scheme.Hom.appLE_comp_appLE]

theorem changeChart_time (A : Pair f) :
    changeChart I A ≫ chartTime s I (tgt A) = chartTime (f ≫ s) (I.comap f) (src A) := by
  let _ := (scalarRestriction s (tgt A)).toAlgebra
  let _ := (scalarRestriction (f ≫ s) (src A)).toAlgebra
  let hf := (ideal_comap_chart f I _ _ A.property).symm.le
  change Spec.map (CommRingCat.ofHom (map (scalar A).hom _ _ hf)) ≫
    Spec.map (CommRingCat.ofHom (baseParameter k (I.ideal (tgt A)))) =
      Spec.map (CommRingCat.ofHom (baseParameter k ((I.comap f).ideal (src A))))
  rw [← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (Polynomial.ringHom_ext (fun a ↦ ?_) ?_)
  · change (map _ _ _ hf) (baseParameter k _ (Polynomial.C a)) = _
    rw [baseParameter_C,map_constant]
    change algebraMap _ _ ((scalar A).hom (scalarRestriction s (tgt A) a)) =
      baseParameter k _ (Polynomial.C a)
    rw [respectScalars,baseParameter_C]
    rfl
  · change (map _ _ _ hf) (baseParameter k _ Polynomial.X) = baseParameter k _ Polynomial.X
    rw [baseParameter_X,baseParameter_X,map_parameter]

@[reassoc] theorem morphism_time :
    morphism f I ≫ globalTime s I = globalTime (f ≫ s) (I.comap f) := by
  apply (pullCover f I).hom_ext
  intro A
  apply (cancel_epi (sourceIso f I A).hom).mp
  have he : (sourceIso f I A).hom ≫ (pullCover f I).f A = (gluing (I.comap f)).cover.f (src A) :=
    IsPullback.isoPullback_hom_fst _
  simp only [reassoc_of% he,morphism_on_chart_assoc,chart_globalTime,changeChart_time]

/-- The actual map on normal cones, independent of any affine base for X. -/
def coneMap : globalNormalCone (I.comap f) ⟶ globalNormalCone I :=
  (normalConeOriginCartesian I X.toSpecΓ).lift
    (globalConeInclusion (I.comap f) ≫ morphism f I)
    (normalConeToOrigin (I.comap f) (f ≫ X.toSpecΓ)) (by
      rw [Category.assoc,morphism_time]
      exact (normalConeOriginCartesian (I.comap f) (f ≫ X.toSpecΓ)).w)

@[reassoc (attr := simp)] theorem coneMap_inclusion :
    coneMap f I ≫ globalConeInclusion I = globalConeInclusion (I.comap f) ≫ morphism f I :=
  (normalConeOriginCartesian I X.toSpecΓ).lift_fst ..

@[reassoc (attr := simp)] theorem coneMap_origin :
    coneMap f I ≫ normalConeToOrigin I s = normalConeToOrigin (I.comap f) (f ≫ s) := by
  let b := (normalConeOriginCartesian I s).lift
    (globalConeInclusion (I.comap f) ≫ morphism f I)
    (normalConeToOrigin (I.comap f) (f ≫ s)) (by
      rw [Category.assoc,morphism_time]
      exact (normalConeOriginCartesian (I.comap f) (f ≫ s)).w)
  have e : coneMap f I = b := by
    apply (cancel_mono (globalConeInclusion I)).mp
    rw [coneMap_inclusion]
    exact ((normalConeOriginCartesian I s).lift_fst ..).symm
  rw [e]
  exact (normalConeOriginCartesian I s).lift_snd ..

theorem coneMapCartesian :
    IsPullback (coneMap f I) (globalConeInclusion (I.comap f)) (globalConeInclusion I) (morphism f I) := by
  apply IsPullback.of_right _ (coneMap_inclusion f I) (normalConeOriginCartesian I X.toSpecΓ).flip
  rw [coneMap_origin,morphism_time]
  exact (normalConeOriginCartesian (I.comap f) (f ≫ X.toSpecΓ)).flip

def coneAmbientComparison : globalNormalCone (I.comap f) ⟶
    pullback f (globalConeInclusion I ≫ globalToOriginal I) :=
  pullback.lift (globalConeInclusion (I.comap f) ≫ globalToOriginal (I.comap f)) (coneMap f I) (by
    rw [Category.assoc,coneMap_inclusion_assoc,morphism_over])

abbrev coneAmbientTarget := pullback f (globalConeInclusion I ≫ globalToOriginal I)
def oldConeToTarget : coneAmbientTarget f I ⟶ target f I :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ globalConeInclusion I) (by
    rw [Category.assoc,pullback.condition])

theorem oldConeToTargetCartesian :
    IsPullback (pullback.snd f (globalConeInclusion I ≫ globalToOriginal I)) (oldConeToTarget f I)
      (globalConeInclusion I) (pullback.snd f (globalToOriginal I)) := by
  apply IsPullback.of_bot _ (pullback.lift_snd ..).symm (IsPullback.of_hasPullback f (globalToOriginal I)).flip
  rw [pullback.lift_fst]
  exact (IsPullback.of_hasPullback f _).flip

theorem coneComparisonCartesian :
    IsPullback (globalConeInclusion (I.comap f)) (coneAmbientComparison f I)
      (comparison f I) (oldConeToTarget f I) := by
  apply IsPullback.of_bot _ _ (oldConeToTargetCartesian f I).flip
  · rw [show coneAmbientComparison f I ≫ pullback.snd _ _ = _ from pullback.lift_snd ..,comparison_snd]
    exact (coneMapCartesian f I).flip
  · apply pullback.hom_ext
    · simp [oldConeToTarget,coneAmbientComparison,Category.assoc]
    · simp [oldConeToTarget,coneAmbientComparison,Category.assoc]

instance : IsClosedImmersion (coneAmbientComparison f I) :=
  MorphismProperty.of_isPullback (coneComparisonCartesian f I) (inferInstance : IsClosedImmersion (comparison f I))

instance [Flat f] : IsIso (coneAmbientComparison f I) :=
  (coneComparisonCartesian f I).isIso_snd_of_isIso

abbrev coneCenterTarget := pullback (centerMap f I) (normalConeToCenter I)

theorem coneCenterTargetCartesian : IsPullback
    (pullback.fst (centerMap f I) (normalConeToCenter I) ≫ (I.comap f).subschemeι)
    (pullback.snd (centerMap f I) (normalConeToCenter I)) f (globalConeInclusion I ≫ globalToOriginal I) := by
  have h := ((IsPullback.of_hasPullback (centerMap f I) (normalConeToCenter I)).flip).paste_vert
    (centerCartesian f I).flip
  rw [normalConeToCenter_ambient] at h
  exact h.flip

def coneCenterTargetIso : coneCenterTarget f I ≅ coneAmbientTarget f I :=
  (coneCenterTargetCartesian f I).isoPullback

def coneCenterComparison : globalNormalCone (I.comap f) ⟶ coneCenterTarget f I :=
  coneAmbientComparison f I ≫ (coneCenterTargetIso f I).inv

instance : IsClosedImmersion (coneCenterComparison f I) := by
  unfold coneCenterComparison
  infer_instance

instance [Flat f] : IsIso (coneCenterComparison f I) := by
  unfold coneCenterComparison
  infer_instance

@[reassoc (attr := simp)] theorem coneCenterComparison_center :
    coneCenterComparison f I ≫ pullback.fst (centerMap f I) (normalConeToCenter I) =
      normalConeToCenter (I.comap f) := by
  apply (cancel_mono (I.comap f).subschemeι).mp
  rw [normalConeToCenter_ambient,Category.assoc]
  unfold coneCenterComparison coneCenterTargetIso
  rw [Category.assoc,(coneCenterTargetCartesian f I).isoPullback_inv_fst]
  exact pullback.lift_fst ..

@[reassoc (attr := simp)] theorem coneCenterComparison_cone :
    coneCenterComparison f I ≫ pullback.snd (centerMap f I) (normalConeToCenter I) = coneMap f I := by
  unfold coneCenterComparison coneCenterTargetIso
  rw [Category.assoc,(coneCenterTargetCartesian f I).isoPullback_inv_snd]
  exact pullback.lift_snd ..


end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.ChangeAmbient