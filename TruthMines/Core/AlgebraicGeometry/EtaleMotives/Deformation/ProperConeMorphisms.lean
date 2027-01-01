/- SPDX-License-Identifier: MIT -/
module
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.GlobalConeBaseChange
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.GlobalDeformationBaseChange

/-! # Proper changes of the geometric deformation and the intrinsic cone -/
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.ChangeAmbient
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {X Y : Scheme.{u}} (f : Y ⟶ X) (I : X.IdealSheafData)

theorem morphism_proper_of_proper [IsProper f] : IsProper (morphism f I) := by
  rw [←comparison_snd]
  infer_instance

theorem coneMap_proper_of_proper [IsProper f] : IsProper (coneMap f I) :=
  MorphismProperty.of_isPullback (coneMapCartesian f I).flip (morphism_proper_of_proper f I)

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.ChangeAmbient
