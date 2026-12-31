/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.CompletedConeChange
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.TimeCoordinateNaturality

/-! # The map of projective cones restricts to the intrinsic cone map

The argument uses that time remains a nonzerodivisor on the deformation
of the *test* scheme. Consequently the universal property of the blowup
can be used without imposing flatness on the map of ambient schemes. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TruthMines.Core.AlgebraicGeometry.EtaleMotives NormalDeformation
namespace TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : Scheme.{u}} (I : X.IdealSheafData) (f : Y ⟶ X)
local notation "J" => I.comap f

theorem deformation_relativeTime_natural :
    ChangeAmbient.morphism f I ≫ relativeTime I = relativeTime J ≫ affineTimeMap f := by
  apply AffineSpace.hom_ext
  · rw [Category.assoc,relativeTime_over,ChangeAmbient.morphism_over,Category.assoc,
      AffineSpace.map_over,←Category.assoc,relativeTime_over]
  · rintro ⟨⟩
    simp only [Scheme.Hom.comp_appTop,CommRingCat.comp_apply,relativeTime_coord,
      AffineSpace.map_appTop_coord,ChangeAmbient.morphism_timeSection]

@[reassoc] theorem deformation_open_natural :
    toZeroTimeBlowup J ≫ affineTimeBlowupMap I f =
      ChangeAmbient.morphism f I ≫ toZeroTimeBlowup I := by
  let p := relativeTime J ≫ affineTimeMap f
  have hp : IsEffectiveCartierIdeal ((I.map (axisZero X)).comap p) := by
    dsimp only [p]
    rw [Scheme.IdealSheafData.comap_comp,axisCenter_baseChange]
    exact inverseCenter_effective J
  apply (lift_unique _ p hp).unique
  · rw [Category.assoc,affineTimeBlowupMap_projection,←Category.assoc,toZeroTimeBlowup_over]
  · rw [Category.assoc,toZeroTimeBlowup_over,deformation_relativeTime_natural]

@[reassoc] theorem cone_affineTimeChart :
    coneInExceptional I ≫ exceptionalToAffineTimeBlowup I = globalConeInclusion I ≫ toZeroTimeBlowup I := by
  apply (cancel_mono (affineBlowupInInfinity I)).mp
  simp only [Category.assoc,exceptionalToAffineTimeBlowup_over,coneInExceptional_over,
    extendedDeformationInInfinity]

@[reassoc] theorem inverseAffineExceptional_inBlowup :
    (affineExceptionalIso I).inv ≫ divisorInBlowup (I.map (axisZero X)) =
      exceptionalToAffineTimeBlowup I := by
  apply (cancel_epi (affineExceptionalIso I).hom).mp
  simp only [Iso.hom_inv_id_assoc]
  exact (affineExceptional_inAffineTime I).symm

/-- The dense finite chart of the projective morphism used for Segre classes
is exactly the genuine morphism of intrinsic normal cones. -/
@[reassoc] theorem completionMap_onCone :
    coneInExceptional J ≫ segreCompletionMap I f = ChangeAmbient.coneMap f I ≫ coneInExceptional I := by
  let : Mono (exceptionalToAffineTimeBlowup I) := mono_of_mono_fac (exceptionalToAffineTimeBlowup_over I)
  apply (cancel_mono (exceptionalToAffineTimeBlowup I)).mp
  rw [Category.assoc,Category.assoc,cone_affineTimeChart]
  unfold segreCompletionMap
  simp only [Category.assoc,affineExceptionalIso,asIso_hom,affineExceptional_inAffineTime,
    affineSegreMap_inBlowup]
  rw [←Category.assoc _ (divisorInBlowup _),show (asIso (affineExceptionalChange J)).inv ≫ divisorInBlowup _ =
    exceptionalToAffineTimeBlowup J from inverseAffineExceptional_inBlowup J,
    ←Category.assoc,cone_affineTimeChart,Category.assoc,deformation_open_natural]
  exact (ChangeAmbient.coneMap_inclusion_assoc f I _).symm

end TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
