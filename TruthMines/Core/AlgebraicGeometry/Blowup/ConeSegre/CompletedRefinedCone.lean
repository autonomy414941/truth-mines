/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.CompletedConeChange
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.RegularSegrePolarization
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.RefinedConeEmbedding
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowChernSheafIsomorphism

/-! # The projective completion of the refined cone embedding

A test morphism need not be flat. We only base change the **bundle**:
the normal cone of the test maps into it by its intrinsic map, without
identifying this cone with the pullback of the ambient normal cone. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
open NormalDeformation Projectivization Projectivization.Relative
namespace TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
  preservesBinaryBiproducts_of_preservesBinaryCoproducts
set_option quotPrecheck false
section Base
variable {X Y : Scheme.{u}} (f : Y ⟶ X) (E : X.Modules) (r : ℕ) (he : HasLocalFrames E r)
local notation "E₁" => (Scheme.Modules.pullback f).obj E
local notation "h₁" => HasLocalFrames.pullback f he
local notation "A" => VectorTotalSpace.augmented E
local notation "hA" => VectorTotalSpace.augmented_hasLocalFrames E r he
local notation "hB" => VectorTotalSpace.augmented_hasLocalFrames E₁ r h₁
local notation "hP" => HasLocalFrames.pullback f hA

/-- The scalar summand of the completion is the structure sheaf after
pullback, not an independently chosen line. -/
def augmentedPullIso : (Scheme.Modules.pullback f).obj A ≅ VectorTotalSpace.augmented E₁ := by
  let F := Scheme.Modules.pullback f
  have : F.IsLeftAdjoint := (Scheme.Modules.pullbackPushforwardAdjunction f).isLeftAdjoint
  exact Functor.mapBiprod F E (SheafOfModules.unit X.ringCatSheaf) ≪≫
    biprod.mapIso (Iso.refl _) (schemeUnitPullback f)

abbrev completedPullChartIso := Projectivization.Quotient.ofIso hP hB (augmentedPullIso f E)

/-- Projective morphism on the completed finite locally free bundle V(E). -/
def completionBaseMap : VectorTotalSpace.completion E₁ r h₁ ⟶ VectorTotalSpace.completion E r he :=
  (completedPullChartIso f E r he).hom ≫ Projectivization.ChangeBase.map f A (r+1) hA

@[reassoc] theorem completionBaseMap_over :
    completionBaseMap f E r he ≫ VectorTotalSpace.completionProjection E r he =
      VectorTotalSpace.completionProjection E₁ r h₁ ≫ f := by
  unfold completionBaseMap
  rw [Category.assoc,(Projectivization.ChangeBase.cartesian f A (r+1) hA).w,←Category.assoc]
  exact congrArg (· ≫ f) (Projectivization.Quotient.map_over hP hB (augmentedPullIso f E).hom)

theorem completionBaseMap_cartesian :
    IsPullback (completionBaseMap f E r he) (VectorTotalSpace.completionProjection E₁ r h₁)
      (VectorTotalSpace.completionProjection E r he) f := by
  apply (Projectivization.ChangeBase.cartesian f A (r+1) hA).of_iso
    (completedPullChartIso f E r he).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · simp [completionBaseMap]
  · simp only [Iso.refl_hom,Iso.symm_hom,Category.comp_id]
    exact (Projectivization.Quotient.map_over hB hP (augmentedPullIso f E).inv).symm
  · simp
  · simp

/-- The projective comparison identifies the actual quotient line O(1). -/
def completionBaseMap_line [IsAffineHom (pullback.diagonal (terminal.from X))]
    [IsAffineHom (pullback.diagonal (terminal.from Y))] :
    (Scheme.Modules.pullback (completionBaseMap f E r he)).obj (twist A (r+1) hA 1) ≅
      twist (VectorTotalSpace.augmented E₁) (r+1) hB 1 :=
  lineOverComp _ _ (Projectivization.Quotient.twistIso hP hB (augmentedPullIso f E).hom)
    (Projectivization.ChangeBase.positiveTwistIso f A (r+1) hA)

end Base

section Refined
variable {X Y : Scheme.{u}} (f : Y ⟶ X) (I : X.IdealSheafData) (c : ℕ)
  (h : LocallyRegularSequence I c)
variable [IsAffineHom (pullback.diagonal (terminal.from I.subscheme))]
local notation "J" => I.comap f
local notation "g" => ChangeAmbient.centerMap f I
local notation "E" => conormalModule I
local notation "he" => NormalDeformation.he I c h
local notation "F" => pulledConormal f I
local notation "hF" => pulledFrames f I c h
local notation "m" => completionBaseMap g E c he
local notation "π" => VectorTotalSpace.completionProjection E c he
local notation "πF" => VectorTotalSpace.completionProjection F c hF

omit [IsAffineHom (pullback.diagonal (terminal.from I.subscheme))] in
theorem square_to_completed_normal :
    (segreCompletionMap I f ≫ (ConeSegre.regularCompletedBundleIso I c h).hom) ≫ π =
      exceptionalToOldCenter J ≫ g := by
  rw [Category.assoc,ConeSegre.regularCompletedBundleIso_over,segreCompletionMap_over]

/-- The actual completion of the test cone maps to P(f^*N ⊕ O) over the
test centre. Only the ambient immersion is regular; its inverse image is
an unrestricted closed subscheme. -/
def completedRefinedCone :
    exceptional ((J).map (infinitySection Y)) ⟶ VectorTotalSpace.completion F c hF :=
  (completionBaseMap_cartesian g E c he).lift
    (segreCompletionMap I f ≫ (ConeSegre.regularCompletedBundleIso I c h).hom)
    (exceptionalToOldCenter J) (square_to_completed_normal f I c h)

omit [IsAffineHom (pullback.diagonal (terminal.from I.subscheme))] in
@[reassoc] theorem completedRefinedCone_toOriginal :
    completedRefinedCone f I c h ≫ m = segreCompletionMap I f ≫ (ConeSegre.regularCompletedBundleIso I c h).hom :=
  (completionBaseMap_cartesian g E c he).lift_fst ..

omit [IsAffineHom (pullback.diagonal (terminal.from I.subscheme))] in
@[reassoc] theorem completedRefinedCone_toCenter :
    completedRefinedCone f I c h ≫ πF = exceptionalToOldCenter J :=
  (completionBaseMap_cartesian g E c he).lift_snd ..

/-- The hyperplane used in the definition of the test's Segre class is the
pullback of the distinguished hyperplane on the ambient normal bundle
completion, also for a nonflat test. -/
def completedRefinedCone_hyperplane [IsAffineHom (pullback.diagonal (terminal.from (I.comap f).subscheme))] :
    (Scheme.Modules.pullback (completedRefinedCone f I c h)).obj
      (twist (VectorTotalSpace.augmented F) (c+1) (VectorTotalSpace.augmented_hasLocalFrames F c hF) 1) ≅
    completionHyperplane J :=
  (Scheme.Modules.pullback _).mapIso (completionBaseMap_line g E c he).symm ≪≫
    (Scheme.Modules.pullbackComp _ _).app _ ≪≫
    (Scheme.Modules.pullbackCongr (completedRefinedCone_toOriginal f I c h)).app _ ≪≫
    lineOverComp _ _ (segreCompletionMap_line I f) (ConeSegre.regularSegrePolarization I c h)

omit [IsAffineHom (pullback.diagonal (terminal.from I.subscheme))] in
/-- Despite the fact that the test Y → X can be nonproper, the
completed normal-cone comparison is proper over its own centre. -/
theorem completedRefinedCone_proper {K : Type u} [Field K] (s : Y ⟶ Spec (.of K))
    [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s] :
    IsProper (completedRefinedCone f I c h) := by
  let := noetherianOverField s
  let base := (J).subschemeι ≫ s
  let A := VectorTotalSpace.augmented F
  let hA := VectorTotalSpace.augmented_hasLocalFrames F c hF
  let H := isPolarizedBundle A c hA base
  let : ((J).subscheme).IsSeparated := ⟨by rw [←terminal.comp_from base]; infer_instance⟩
  let : IsProper πF := (H.proper_flat _ _ _ _ _).1
  let := completionProper J
  have good : IsProper (completedRefinedCone f I c h ≫ πF) := by
    rw [completedRefinedCone_toCenter]; infer_instance
  exact MorphismProperty.of_postcomp (W := @IsProper) (W' := @IsSeparated)
    (completedRefinedCone f I c h) πF inferInstance good

end Refined

end TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
