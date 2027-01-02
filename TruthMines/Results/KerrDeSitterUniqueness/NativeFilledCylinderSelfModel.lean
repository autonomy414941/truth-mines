/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeSelfModelChart
public import TruthMines.Results.KerrDeSitterUniqueness.NativeFilledCylinderPolarDifferential
import Mathlib.Tactic

/-! # The filled cylinder in a genuine Euclidean four-dimensional model

The actual filled cylinder's original product model and tangent bundle
are retained. The second charted space is obtained by the proved
boundaryless-model recharting with a genuine real linear equivalence
to Euclidean four-space. The original and new models are related by
the proved identity diffeomorphism. No metric, completeness, or
curvature comparison is asserted here. -/

@[expose] public noncomputable section
open Set
open scoped ContDiff Manifold Topology
open TruthMines.Results.KerrDeSitterUniqueness.NativeSelfModel
namespace TruthMines.Results.KerrDeSitterUniqueness.FilledSphere
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

abbrev CylinderSelfModel:=EuclideanSpace ℝ (Fin 4)
local notation "IX" => filledCylinderModel
local notation "IE" => 𝓘(ℝ,CylinderSelfModel)

/-- A real continuous linear equivalence of the actual vector models.
In particular the product norm on the old model has not been
identified with the Euclidean inner-product norm of the new model. -/
def cylinderSelfModelEquiv:CylinderModel≃L[ℝ]CylinderSelfModel:=
  ContinuousLinearEquiv.ofFinrankEq (by simp [CylinderModel,CylinderSelfModel,Module.finrank_prod])

/-- Explicit second atlas for the same topological filled cylinder. -/
@[instance_reducible] def filledCylinderSelfChartedSpace:ChartedSpace CylinderSelfModel FilledCylinder:=
  selfChartedSpace (M:=FilledCylinder) IX cylinderSelfModelEquiv

theorem filledCylinderSelf_isManifold:
    letI:=filledCylinderSelfChartedSpace
    IsManifold IE ∞ FilledCylinder:=
  self_isManifold (M:=FilledCylinder) IX cylinderSelfModelEquiv

/-- A true diffeomorphism, on the same points, between the original
smooth product model and the new smooth Euclidean model. -/
def filledCylinderSelfDiffeomorph:
    letI:=filledCylinderSelfChartedSpace
    FilledCylinder ≃ₘ⟮IX,IE⟯ FilledCylinder:=
  selfModelDiffeomorph (M:=FilledCylinder) IX cylinderSelfModelEquiv

theorem filledCylinderSelfDiffeomorph_apply (p:FilledCylinder):
    letI:=filledCylinderSelfChartedSpace
    filledCylinderSelfDiffeomorph p=p:=rfl

theorem filledCylinderSelfDiffeomorph_symm_apply (p:FilledCylinder):
    letI:=filledCylinderSelfChartedSpace
    filledCylinderSelfDiffeomorph.symm p=p:=rfl

theorem filledCylinderSelf_extChartAt (p q:FilledCylinder):
    letI:=filledCylinderSelfChartedSpace
    extChartAt IE p q=cylinderSelfModelEquiv (extChartAt IX p q):=rfl

theorem filledCylinderSelf_extChartAt_symm (p:FilledCylinder)(z:CylinderSelfModel):
    letI:=filledCylinderSelfChartedSpace
    (extChartAt IE p).symm z=(extChartAt IX p).symm (cylinderSelfModelEquiv.symm z):=rfl

/-- The actual tangent map of the identity diffeomorphism is the
chosen real model equivalence. -/
theorem filledCylinderSelf_mfderiv (p:FilledCylinder):
    letI:=filledCylinderSelfChartedSpace
    mfderiv IX IE (id:FilledCylinder→FilledCylinder) p=cylinderSelfModelEquiv.toContinuousLinearMap:=
  self_identity_mfderiv IX cylinderSelfModelEquiv p

theorem filledCylinderSelf_symm_mfderiv (p:FilledCylinder):
    letI:=filledCylinderSelfChartedSpace
    mfderiv IE IX (id:FilledCylinder→FilledCylinder) p=cylinderSelfModelEquiv.symm.toContinuousLinearMap:=
  self_identity_symm_mfderiv IX cylinderSelfModelEquiv p

end TruthMines.Results.KerrDeSitterUniqueness.FilledSphere
