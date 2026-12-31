/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.Blowup.ExceptionalChange
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.ExceptionalMarkedSection

/-! # The morphism of polarized completed normal cones -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
namespace TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
universe u
variable {X : Scheme.{u}} (I : X.IdealSheafData)
local notation "J" => I.map (infinitySection X)
local notation "K" => I.map (axisZero X)
local notation "u0" => infinityChart X
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem isIso_pullback_of_lift_mono {A B C D : Scheme.{u}} {i : A ⟶ B} {j : A ⟶ C}
    {g : B ⟶ D} {q : C ⟶ D} [Mono q] (H : IsPullback i j g q)
    (v : B ⟶ C) (e : v ≫ q = g) : IsIso i := by
  let z := H.lift (𝟙 B) v (by simp [e])
  have hz : z ≫ i = 𝟙 B := H.lift_fst ..
  have hj : z ≫ j = v := H.lift_snd ..
  refine ⟨⟨z,?_,hz⟩⟩
  apply H.hom_ext
  · simp [Category.assoc,hz]
  · apply (cancel_mono q).mp
    simp only [Category.assoc,hj,Category.id_comp,←H.w,e]

def affineExceptionalChange : exceptional K ⟶ exceptional J :=
  (eqToIso (congrArg exceptional (infinityCenter_chart I).symm)).hom ≫ exceptionalChange J u0

instance affineExceptionalChange_isIso : IsIso (affineExceptionalChange I) := by
  let b := baseChangeMap J u0
  have : IsOpenImmersion b :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) (flat_base_change J u0).flip inferInstance
  let t := (eqToIso (congrArg scheme (infinityCenter_chart I).symm)).hom
  have h : (exceptionalToAffineTimeBlowup I ≫ t) ≫ b = divisorInBlowup J :=
    (Category.assoc ..).trans (exceptionalToAffineTimeBlowup_over I)
  have : IsIso (exceptionalChange J u0) := isIso_pullback_of_lift_mono
    (exceptionalChange_cartesian J u0) _ h
  unfold affineExceptionalChange
  infer_instance

def affineExceptionalIso : exceptional K ≅ exceptional J := asIso (affineExceptionalChange I)

@[reassoc] theorem affineExceptional_inBlowup :
    affineExceptionalChange I ≫ divisorInBlowup J = divisorInBlowup K ≫ affineBlowupInInfinity I := by
  unfold affineExceptionalChange affineBlowupInInfinity
  rw [Category.assoc,exceptionalChange_inBlowup,←Category.assoc,exceptionalTransport_inBlowup,Category.assoc]
  exact (infinityCenter_chart I).symm

@[reassoc] theorem affineExceptional_inAffineTime :
    affineExceptionalChange I ≫ exceptionalToAffineTimeBlowup I = divisorInBlowup K := by
  apply (cancel_mono (affineBlowupInInfinity I)).mp
  rw [Category.assoc,exceptionalToAffineTimeBlowup_over,affineExceptional_inBlowup]

abbrev affineSegreLine := (Scheme.Modules.pullback (divisorInBlowup K)).obj (reesTwist K 1)

def affineExceptional_polarization :
    (Scheme.Modules.pullback (affineExceptionalChange I)).obj (completionHyperplane I) ≅ affineSegreLine I :=
  (Scheme.Modules.pullback (affineExceptionalChange I)).mapIso (positiveLine_affineTimeRestriction I).symm ≪≫
    (Scheme.Modules.pullbackComp (affineExceptionalChange I) (exceptionalToAffineTimeBlowup I)).app _ ≪≫
    (Scheme.Modules.pullbackCongr (affineExceptional_inAffineTime I)).app _

abbrev affineSegreProjection : exceptional K ⟶ I.subscheme :=
  divisorOverCenter K ≫ (asIso (I.subschemeι ≫ axisZero X).toImage).inv

theorem affineSegreProjection_over :
    divisorInBlowup K ≫ projection K = affineSegreProjection I ≫ I.subschemeι ≫ axisZero X := by
  let p := I.subschemeι ≫ axisZero X
  have ev : (asIso p.toImage).inv ≫ p = p.imageι := by
    calc
      _ = (asIso p.toImage).inv ≫ (p.toImage ≫ p.imageι) := congrArg ((asIso p.toImage).inv ≫ ·) p.toImage_imageι.symm
      _ = p.imageι := IsIso.inv_hom_id_assoc ..
  change _ = (divisorOverCenter K ≫ (asIso p.toImage).inv) ≫ p
  rw [Category.assoc,ev]
  exact pullback.condition

@[reassoc] theorem affineExceptional_overCenter :
    affineExceptionalChange I ≫ exceptionalToOldCenter I = affineSegreProjection I := by
  apply (cancel_mono (I.subschemeι ≫ infinitySection X)).mp
  rw [Category.assoc,←exceptionalToOldCenter_over,←Category.assoc,affineExceptional_inBlowup,Category.assoc,
    affineTimeBlowup_over,←Category.assoc,affineSegreProjection_over]
  simp only [infinitySection,Category.assoc]

variable {Y : Scheme.{u}} (f : Y ⟶ X)
set_option quotPrecheck false
local notation "K'" => (I.comap f).map (axisZero Y)
abbrev affineTimeMap (f : Y ⟶ X) := AffineSpace.map PUnit.{u+1} f
local notation "v" => affineTimeMap f
local notation "eqK" => (axisCenter_baseChange I f).symm

def affineTimeBlowupMap : scheme K' ⟶ scheme K :=
  (eqToIso (congrArg scheme eqK)).hom ≫ baseChangeMap K v

def affineSegreMap : exceptional K' ⟶ exceptional K :=
  (eqToIso (congrArg exceptional eqK)).hom ≫ exceptionalChange K v

@[reassoc] theorem affineSegreMap_inBlowup :
    affineSegreMap I f ≫ divisorInBlowup K = divisorInBlowup K' ≫ affineTimeBlowupMap I f := by
  unfold affineSegreMap affineTimeBlowupMap
  rw [Category.assoc,exceptionalChange_inBlowup,←Category.assoc,exceptionalTransport_inBlowup eqK,Category.assoc]

@[reassoc] theorem affineTimeBlowupMap_projection :
    affineTimeBlowupMap I f ≫ projection K = projection K' ≫ v := by
  unfold affineTimeBlowupMap
  rw [Category.assoc,baseChangeMap_projection,←Category.assoc,transport_projection eqK]

@[reassoc] theorem affineSegreMap_overCenter :
    affineSegreMap I f ≫ affineSegreProjection I =
      affineSegreProjection (I.comap f) ≫ ChangeAmbient.centerMap f I := by
  apply (cancel_mono (I.subschemeι ≫ axisZero X)).mp
  rw [Category.assoc,←affineSegreProjection_over,←Category.assoc,affineSegreMap_inBlowup,
    Category.assoc,affineTimeBlowupMap_projection,←Category.assoc,affineSegreProjection_over]
  simp only [Category.assoc,axisZero_natural]
  simpa only [Category.assoc] using congrArg (fun u ↦ affineSegreProjection (I.comap f) ≫ u)
    ((ChangeAmbient.centerCartesian f I).w_assoc (axisZero X))

def line_transport {T : Scheme.{u}} {A B : T.IdealSheafData} (q : A = B) :
    (Scheme.Modules.pullback (eqToIso (congrArg scheme q)).hom).obj (reesTwist B 1) ≅ reesTwist A 1 := by
  subst B
  exact (Scheme.Modules.pullbackId _).app _

def affineTimeBlowupMap_line :
    (Scheme.Modules.pullback (affineTimeBlowupMap I f)).obj (reesTwist K 1) ≅ reesTwist K' 1 :=
  ((Scheme.Modules.pullbackComp _ _).app _).symm ≪≫
    (Scheme.Modules.pullback _).mapIso (baseChangeReesLine K v) ≪≫ line_transport eqK

def affineSegreMap_line : (Scheme.Modules.pullback (affineSegreMap I f)).obj (affineSegreLine I) ≅
    affineSegreLine (I.comap f) :=
  (Scheme.Modules.pullbackComp _ _).app _ ≪≫
    (Scheme.Modules.pullbackCongr (affineSegreMap_inBlowup I f)).app _ ≪≫
    ((Scheme.Modules.pullbackComp _ _).app _).symm ≪≫
    (Scheme.Modules.pullback _).mapIso (affineTimeBlowupMap_line I f)

def affineCenterIso : (K).subscheme ≅ I.subscheme := (asIso (I.subschemeι ≫ axisZero X).toImage).symm

@[reassoc] theorem affineCenterIso_over : (affineCenterIso I).hom ≫ I.subschemeι ≫ axisZero X = (K).subschemeι := by
  let p := I.subschemeι ≫ axisZero X
  change (asIso p.toImage).inv ≫ p = p.imageι
  calc
    _ = (asIso p.toImage).inv ≫ (p.toImage ≫ p.imageι) := congrArg ((asIso p.toImage).inv ≫ ·) p.toImage_imageι.symm
    _ = p.imageι := IsIso.inv_hom_id_assoc ..

theorem transportedAxisCenter_over :
    ((eqToIso (congrArg Scheme.IdealSheafData.subscheme eqK)).hom ≫ ChangeAmbient.centerMap v K) ≫ (affineCenterIso I).hom =
      (affineCenterIso (I.comap f)).hom ≫ ChangeAmbient.centerMap f I := by
  apply (cancel_mono (I.subschemeι ≫ axisZero X)).mp
  rw [Category.assoc,affineCenterIso_over,transportedCenter_over K v eqK,
    Category.assoc,←(ChangeAmbient.centerCartesian f I).w_assoc,
    ←axisZero_natural]
  simpa only [Category.assoc] using congrArg (fun t ↦ t ≫ v) (affineCenterIso_over (I.comap f)).symm

theorem affineSegreMap_cartesian [Flat f] : IsPullback (affineSegreMap I f)
    (affineSegreProjection (I.comap f)) (affineSegreProjection I) (ChangeAmbient.centerMap f I) := by
  have : Flat v := MorphismProperty.of_isPullback (P := @_root_.AlgebraicGeometry.Flat)
    (AffineSpace.isPullback_map (n := PUnit.{u+1}) f).flip inferInstance
  have S := exceptionalChangeFlatTransport K v eqK
  apply S.of_iso (.refl _) (.refl _) (affineCenterIso (I.comap f)) (affineCenterIso I)
  · simp [affineSegreMap]
  · simp [affineSegreProjection,affineCenterIso]
  · simp [affineSegreProjection,affineCenterIso]
  · exact transportedAxisCenter_over I f

def segreCompletionMap : exceptional ((I.comap f).map (infinitySection Y)) ⟶ exceptional J :=
  (affineExceptionalIso (I.comap f)).inv ≫ affineSegreMap I f ≫ (affineExceptionalIso I).hom

@[reassoc] theorem segreCompletionMap_over :
    segreCompletionMap I f ≫ exceptionalToOldCenter I =
      exceptionalToOldCenter (I.comap f) ≫ ChangeAmbient.centerMap f I := by
  apply (cancel_epi (affineExceptionalIso (I.comap f)).hom).mp
  simp only [segreCompletionMap, Category.assoc, Iso.hom_inv_id_assoc]
  simp only [affineExceptionalIso, asIso_hom, affineExceptional_overCenter,
    affineSegreMap_overCenter, affineExceptional_overCenter_assoc, affineSegreProjection, Category.assoc]

theorem segreCompletionMap_cartesian [Flat f] : IsPullback (segreCompletionMap I f)
    (exceptionalToOldCenter (I.comap f)) (exceptionalToOldCenter I) (ChangeAmbient.centerMap f I) := by
  apply (affineSegreMap_cartesian I f).of_iso (affineExceptionalIso (I.comap f)) (affineExceptionalIso I)
    (Iso.refl _) (Iso.refl _)
  · simp [segreCompletionMap]
  · simpa [affineExceptionalIso] using (affineExceptional_overCenter (I.comap f)).symm
  · simpa [affineExceptionalIso] using (affineExceptional_overCenter I).symm
  · simp

def lineOverComp {A B C : Scheme.{u}} (j : A ⟶ B) (i : B ⟶ C)
    {L : A.Modules} {M : B.Modules} {N : C.Modules}
    (h : (Scheme.Modules.pullback j).obj M ≅ L) (k : (Scheme.Modules.pullback i).obj N ≅ M) :
    (Scheme.Modules.pullback (j ≫ i)).obj N ≅ L :=
  ((Scheme.Modules.pullbackComp j i).app N).symm ≪≫ (Scheme.Modules.pullback j).mapIso k ≪≫ h

def lineOverInv {A B : Scheme.{u}} (e : A ≅ B) {L : A.Modules} {M : B.Modules}
    (h : (Scheme.Modules.pullback e.hom).obj M ≅ L) : (Scheme.Modules.pullback e.inv).obj L ≅ M :=
  (Scheme.Modules.pullback e.inv).mapIso h.symm ≪≫ (Scheme.Modules.pullbackComp e.inv e.hom).app M ≪≫
    (Scheme.Modules.pullbackCongr e.inv_hom_id).app M ≪≫ (Scheme.Modules.pullbackId B).app M

/-- The O(1) on the true projective completion is preserved by *arbitrary*
base change along the induced morphism of completed cones. -/
def segreCompletionMap_line : (Scheme.Modules.pullback (segreCompletionMap I f)).obj (completionHyperplane I) ≅
    completionHyperplane (I.comap f) :=
  lineOverComp _ _ (lineOverInv (affineExceptionalIso (I.comap f)) (affineExceptional_polarization (I.comap f)))
    (lineOverComp _ _ (affineSegreMap_line I f) (affineExceptional_polarization I))

end TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
end
