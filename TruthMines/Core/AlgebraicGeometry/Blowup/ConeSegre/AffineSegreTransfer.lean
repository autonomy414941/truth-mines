/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.ProperBlowupDegree
public import TruthMines.Core.Geometry.EtaleMotives.ProperCycleParts
/-! # The genuine proper transfer of the exceptional divisor's fundamental cycle -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TruthMines.Core.Geometry.EtaleMotives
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

variable [IsProper f] [IsIntegral X] [IsIntegral Y] [IsDominant f]
variable {k : Type u} [Field k] (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s]
abbrev affineTimeBase (T : Scheme.{u}) := 𝔸(PUnit.{u+1}; T) ↘ T
local notation "aX" => affineTimeBase X
local notation "aY" => affineTimeBase Y
local notation "tX" => projection L ≫ aX ≫ s
local notation "tY" => projection L' ≫ aY ≫ f ≫ s

/-- The proper (usually nonflat) comparison on the inverse-image center has
the original residue degree on the full fundamental cycles of the two
exceptional schemes, with every generic length retained. -/
theorem affine_exceptional_push_integral :
    letI := noetherianOverField s
    letI := noetherianOverField (f ≫ s)
    letI := noetherianOverField (aX ≫ s)
    letI := noetherianOverField (aY ≫ f ≫ s)
    letI := noetherianProjectionProper L
    letI := noetherianProjectionProper L'
    letI := noetherianOverField tX
    letI := noetherianOverField tY
    letI := noetherian_of_immersion (divisorInBlowup L)
    letI := noetherian_of_immersion (divisorInBlowup L')
    letI := affineTimeBlowupMap_proper I f
    letI : IsProper G := MorphismProperty.of_isPullback (affineSegreMap_cartesianInBlowup I f) inferInstance
    overPush G (divisorInBlowup L ≫ tX) (fundamentalCycle _) =
      f.residueDegree (genericPoint Y) • fundamentalCycle _ := by
  let := noetherianOverField s
  let := noetherianOverField (f ≫ s)
  let := noetherianOverField (aX ≫ s)
  let := noetherianOverField (aY ≫ f ≫ s)
  let := noetherianProjectionProper L
  let := noetherianProjectionProper L'
  let := noetherianOverField tX
  let := noetherianOverField tY
  let := integral_of_generic_outside L (generic_outside_axis_center I)
  let := integral_of_generic_outside L' (generic_outside_axis_center (I.comap f))
  let := affineTimeBlowupMap_proper I f
  have : IsDominant F := ⟨fun x ↦ ((genericPoint_spec (scheme L)).specializes (Set.mem_univ x)).mem_closed
    isClosed_closure (subset_closure ⟨_,affineTimeBlowupMap_generic I f⟩)⟩
  have hI : IsEffectiveCartierIdeal (divisorInBlowup L).ker := by
    rw [divisorInBlowup_ker]; exact exceptional_ideal_effective L
  have H := closed_cartier_transfer F (divisorInBlowup L) (divisorInBlowup L') G
    (affineSegreMap_cartesianInBlowup I f) tX hI
  simpa only [affineTimeBlowupMap_generic_degree I f s] using H
end TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
end
