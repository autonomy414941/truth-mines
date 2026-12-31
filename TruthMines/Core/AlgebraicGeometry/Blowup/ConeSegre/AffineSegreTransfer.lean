/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.ProperBlowupDegree
/-! # The Cartesian exceptional subscheme in affine time -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
namespace TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
open ChowPush NormalDeformation
universe u
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : Scheme.{u}} (I : X.IdealSheafData) (f : Y ⟶ X)
local notation "L" => I.map (axisZero X)
local notation "L'" => (I.comap f).map (axisZero Y)
local notation "G" => affineSegreMap I f
local notation "F" => affineTimeBlowupMap I f
private theorem exceptionalTransportCartesian {A B : Scheme.{u}} (J : A.IdealSheafData)
    (v : B ⟶ A) (T : B.IdealSheafData) (e : T = J.comap v) :
    IsPullback (divisorInBlowup T) ((eqToIso (congrArg exceptional e)).hom ≫ exceptionalChange J v)
      ((eqToIso (congrArg scheme e)).hom ≫ baseChangeMap J v) (divisorInBlowup J) := by
  subst T
  simpa using (exceptionalChange_cartesian J v).flip

theorem affineSegreMap_cartesianInBlowup :
    IsPullback (divisorInBlowup L') G F (divisorInBlowup L) :=
  exceptionalTransportCartesian L _ L' (axisCenter_baseChange I f).symm

end TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
end
