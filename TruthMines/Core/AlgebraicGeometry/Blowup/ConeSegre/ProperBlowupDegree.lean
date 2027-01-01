/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.AffineTimeDegree
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.CompletedConeChange
/-! # Proper projections and change of ambient in affine time -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
namespace TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
open ChowPush NormalDeformation
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {X Y : Scheme.{u}}
theorem noetherianProjectionProper {T : Scheme.{u}} [IsLocallyNoetherian T] (J : T.IdealSheafData) :
    IsProper (projection J) := projection_proper _ fun U ↦ by
  let := IsLocallyNoetherian.component_noetherian U
  exact Ideal.fg_of_isNoetherianRing _
variable (I : X.IdealSheafData) (f : Y ⟶ X) [IsProper f]
local notation "L" => I.map (axisZero X)
local notation "L'" => (I.comap f).map (axisZero Y)
local notation "F" => affineTimeBlowupMap I f
instance affineTimeMap_proper : IsProper (affineTimeMap f) :=
  MorphismProperty.of_isPullback (AffineSpace.isPullback_map (n := PUnit.{u+1}) f).flip inferInstance

theorem affineTimeBlowupMap_proper [IsLocallyNoetherian X] [IsLocallyNoetherian Y] : IsProper F := by
  let : IsLocallyNoetherian 𝔸(PUnit.{u+1}; X) := LocallyOfFiniteType.isLocallyNoetherian (𝔸(PUnit.{u+1}; X) ↘ X)
  let : IsLocallyNoetherian 𝔸(PUnit.{u+1}; Y) := LocallyOfFiniteType.isLocallyNoetherian (𝔸(PUnit.{u+1}; Y) ↘ Y)
  let := noetherianProjectionProper L
  let := noetherianProjectionProper L'
  have he : IsProper (F ≫ projection L) := by rw [affineTimeBlowupMap_projection]; infer_instance
  exact MorphismProperty.of_postcomp (W := @IsProper) (W' := @IsSeparated) F (projection L) inferInstance he

end TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
end
