/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.MarkedSectionTransport
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.MarkedClosedCoordinate
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.RegularTargetMark
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.MarkedBundleTimeChart
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.CompletedPolarizationChart
/-! # Both geometric lines with their prescribed section on a common chart -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TruthMines.Core.AlgebraicGeometry.EtaleMotives NormalDeformation Projectivization
open TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
namespace TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre
universe u
variable {X : Scheme.{u}} (I : X.IdealSheafData) (c : ℕ) (h : LocallyRegularSequence I c)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] completionRing
section
variable (U : X.affineOpens)
set_option quotPrecheck false
local notation "K" => I.ideal U
local notation "L" => center K
local notation "Jt" => I.map (axisZero X)
local notation "e" => (projectiveCompletionIso K).inv
local notation "z" => exceptionalEmbedding L
local notation "j" => completedConeChart I U
local notation "k" => exceptionalToAffineTimeBlowup I
local notation "a" => affineTimeReesChart I U
def exceptionalMark_onChart : MarkIso (pullModuleSection j _ ⊤ (exceptionalMarkedTime I)) (completedTimeSection K) := by
  let m := positiveTimeSection I
  let g : MarkIso (pullModuleSection k _ ⊤ m) (exceptionalMarkedTime I) :=
    ⟨positiveLine_affineTimeRestriction I,rfl⟩
  let zs := (reesAffineMarked_exists I U).choose
  let t : MarkIso (pullModuleSection a _ ⊤ m) (reesTimeSection K) :=
    ⟨zs,(reesAffineMarked_exists I U).choose_spec⟩
  let b : MarkIso (pullModuleSection z _ ⊤ (reesTimeSection K)) (normalTimeSection K) :=
    ⟨reesTwistOnExceptional L 1,reesTimeSection_to_normal K⟩
  let d : MarkIso (pullModuleSection e _ ⊤ (normalTimeSection K)) (completedTimeSection K) :=
    ⟨completionCoordinateTwist I U,normalTimeSection_to_completed K⟩
  let u := MarkIso.path j k (e ≫ z) a (completedChart_toAffineTime I U) (reesTwist Jt 1) m
  let v₁ := (MarkIso.pull j g.symm).trans u
  let v₂ := v₁.trans (MarkIso.pull (e ≫ z) t)
  let v₃ := v₂.trans (MarkIso.comp e z _ (reesTimeSection K)).symm
  exact (v₃.trans (MarkIso.pull e b)).trans d
end
section
set_option quotPrecheck false
variable (U : FramedAmbient I c)
variable [IsAffineHom (pullback.diagonal (terminal.from I.subscheme))]
local notation "E" => conormalModule I
local notation "K" => I.ideal U.val
local notation "A" => VectorTotalSpace.augmented E
local notation "H" => VectorTotalSpace.augmented_hasLocalFrames E c (he I c h)
local notation "V" => VectorTotalSpace.augmentOpen E c (frameU I c U.val U.property.some)
local notation "e" => (regularCompletionChartIso I c h U).hom
local notation "j" => completedConeChart I U.val
local notation "k" => (regularCompletedBundleIso I c h).hom
local notation "v" => Relative.chartIn A (c+1) H V
local notation "tau" => tautologicalTime E c (he I c h)
def tautologicalMark_onChart :
    MarkIso (pullModuleSection j _ ⊤ (pullModuleSection k _ ⊤ tau)) (completedTimeSection K) := by
  let p := MarkIso.path j k e v (regularCompletedMap_chart I c h U) _ tau
  let m := (VectorTotalSpace.augmentedSections E (centerOpen I U.val)).symm (0,1)
  let t := Relative.rawSection A (c+1) H V ⊤ m
  let a : MarkIso (pullModuleSection v _ ⊤ tau) t :=
    ⟨Relative.twistOnChart A (c+1) H 1 V,tautologicalTime_on_chart E c (he I c h) V⟩
  let b : MarkIso (pullModuleSection e _ ⊤ t) (completedTimeSection K) :=
    ⟨regularSymmetricTwist I c h U,regularSymmetricTwist_time I c h U⟩
  exact (p.trans (MarkIso.pull e a)).trans b
end
end TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre
end
