/- SPDX-License-Identifier: MIT -/
module
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.GlobalConeBaseChange
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.GlobalDeformationBaseChange

/-! # Proper, closed and flat changes of the geometric deformation and the intrinsic cone -/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.ChangeAmbient
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {X Y : Scheme.{u}} (f : Y ⟶ X) (I : X.IdealSheafData)

theorem morphism_closed_of_closed [IsClosedImmersion f] : IsClosedImmersion (morphism f I) := by
  rw [←comparison_snd]
  infer_instance
theorem morphism_proper_of_proper [IsProper f] : IsProper (morphism f I) := by
  rw [←comparison_snd]
  infer_instance
theorem morphism_flat_of_flat [Flat f] : Flat (morphism f I) := by
  rw [←comparison_snd]
  infer_instance

theorem coneMap_closed_of_closed [IsClosedImmersion f] : IsClosedImmersion (coneMap f I) :=
  MorphismProperty.of_isPullback (coneMapCartesian f I).flip (morphism_closed_of_closed f I)
theorem coneMap_proper_of_proper [IsProper f] : IsProper (coneMap f I) :=
  MorphismProperty.of_isPullback (coneMapCartesian f I).flip (morphism_proper_of_proper f I)
theorem coneMap_flat_of_flat [Flat f] : Flat (coneMap f I) :=
  MorphismProperty.of_isPullback (coneMapCartesian f I).flip (morphism_flat_of_flat f I)
end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.ChangeAmbient
