/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.CompletionFiniteOpen
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.FiniteConeCartesian
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.RegularFiniteComparison

/-! # Restriction of the completed cone embedding to the true normal bundle

The affine chart in the projective comparison gives the closed embedding
of the test cone used to define the refined intersection pullback. The
test morphism itself need not be flat or proper. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TruthMines.Core.AlgebraicGeometry.EtaleMotives Projectivization NormalDeformation
namespace TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : Scheme.{u}} (f : Y ⟶ X) (I : X.IdealSheafData) (c : ℕ)
  (h : LocallyRegularSequence I c)
local notation "J" => I.comap f
local notation "g" => ChangeAmbient.centerMap f I
local notation "E" => conormalModule I
local notation "hE" => he I c h
local notation "F" => pulledConormal f I
local notation "hF" => pulledFrames f I c h
local notation "s" => VectorTotalSpace.ChangeBase.baseChangeMap (f:=g) hE
local notation "m" => completionBaseMap g E c hE
local notation "o" => VectorTotalSpace.affineEmbedding E c hE
local notation "π" => VectorTotalSpace.completionProjection F c hF
local notation "uF" => pulledFiniteOpen g E c hE
local notation "e" => ConeSegre.regularCompletedBundleIso I c h

@[reassoc] theorem refinedConeEmbedding_original :
    refinedConeEmbedding f I c h ≫ s = ChangeAmbient.coneMap f I ≫ regularConeMap I c h := by
  unfold refinedConeEmbedding pulledConeIsoBundle
  simp only [Iso.trans_hom,Category.assoc,Iso.symm_hom,
    (VectorTotalSpace.ChangeBase.isPullback (f:=g) hE).flip.isoPullback_inv_snd]
  change ChangeAmbient.coneCenterComparison f I ≫
    (pullback.lift _ _ _ ≫ pullback.snd _ _) = _
  rw [pullback.lift_snd,←Category.assoc,ChangeAmbient.coneCenterComparison_cone]
  rfl

@[reassoc] theorem completedRefinedCone_finite :
    coneInExceptional J ≫ completedRefinedCone f I c h = refinedConeEmbedding f I c h ≫ uF := by
  apply (completionBaseMap_cartesian g E c hE).hom_ext
  · rw [Category.assoc,Category.assoc,completedRefinedCone_toOriginal,pulledFiniteOpen_old,
      ←Category.assoc,completionMap_onCone,Category.assoc,ConeSegre.regularConeInCompletion,
      ←refinedConeEmbedding_original_assoc]
  · rw [Category.assoc,Category.assoc,completedRefinedCone_toCenter,pulledFiniteOpen_base,
      coneInExceptional_overCenter,refinedConeEmbedding_over]

/-- The distinguished affine open of the completed comparison is exactly
the genuine refined normal cone of the test, including its scheme structure. -/
theorem completedRefinedCone_finite_cartesian :
    IsPullback (refinedConeEmbedding f I c h) (coneInExceptional J) uF (completedRefinedCone f I c h) := by
  apply IsOpenImmersion.isPullback _ _ _ _ (completedRefinedCone_finite f I c h)
  apply TopologicalSpace.Opens.ext
  ext x
  change completedRefinedCone f I c h x ∈ Set.range uF ↔ x ∈ Set.range (coneInExceptional J)
  rw [range_of_pullback_square (pulledFiniteOpen_cartesian g E c hE).flip,
    range_of_pullback_square (completionMap_onCone_cartesian I f).flip]
  change m (completedRefinedCone f I c h x) ∈ Set.range o ↔ segreCompletionMap I f x ∈ Set.range (coneInExceptional I)
  have ex := square_apply (completedRefinedCone_toOriginal f I c h) x
  rw [ex]
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨a,rfl⟩ := (regularConeIso I c h).hom.surjective v
    refine ⟨a,(e).hom.injective ?_⟩
    exact (square_apply (ConeSegre.regularConeInCompletion I c h) a).trans hv
  · rintro ⟨a,ha⟩
    exact ⟨regularConeMap I c h a,(square_apply (ConeSegre.regularConeInCompletion I c h) a).symm.trans (congrArg (e).hom ha)⟩
end TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
end
