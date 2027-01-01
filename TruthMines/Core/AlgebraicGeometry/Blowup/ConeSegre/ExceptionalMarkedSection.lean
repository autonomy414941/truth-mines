/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.MarkedTimeLift
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.SegreMoment
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ModuleSectionPullback

/-! # A distinguished section on the completed cone

The exceptional component lies entirely over the affine time patch. Its
marked section is the *pullback of the ideal-valued* time coordinate, not
the restriction as a regular function (which would give zero). -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
open TruthMines.Core.AlgebraicGeometry.EtaleMotives NormalDeformation
namespace TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{u}} (I : X.IdealSheafData)
local notation "J" => I.map (infinitySection X)
local notation "K" => I.map (axisZero X)
local notation "o" => affineBlowupInInfinity I
local notation "D" => divisorInBlowup J

@[reassoc] theorem affineTimeBlowup_over :
    o ≫ projection J = projection K ≫ infinityChart X := by
  rw [affineBlowupInInfinity,Category.assoc,baseChangeMap_projection,←Category.assoc,transport_projection]
  all_goals exact (infinityCenter_chart I).symm

theorem centre_commutes :
    D ≫ projection J = (exceptionalToOldCenter I ≫ I.subschemeι ≫ axisZero X) ≫ infinityChart X := by
  rw [exceptionalToOldCenter_over]
  simp only [infinitySection,Category.assoc]

/-- The entire exceptional scheme, not just its set of points, factors
through the affine-time blowup. -/
def exceptionalToAffineTimeBlowup : exceptional J ⟶ scheme K :=
  (flat_base_change J (infinityChart X)).lift D _ (centre_commutes I) ≫
    (eqToIso (congrArg scheme (infinityCenter_chart I).symm)).inv

@[reassoc] theorem exceptionalToAffineTimeBlowup_over :
    exceptionalToAffineTimeBlowup I ≫ o = D := by
  let f := (flat_base_change J (infinityChart X)).lift D _ (centre_commutes I)
  let e := eqToIso (congrArg scheme (infinityCenter_chart I).symm)
  change (f ≫ e.inv) ≫ (e.hom ≫ baseChangeMap J (infinityChart X)) = D
  rw [Category.assoc,Iso.inv_hom_id_assoc]
  exact (flat_base_change J (infinityChart X)).lift_fst ..

theorem affineExceptionalKer :
    (D).ker.comap o = (divisorInBlowup K).ker := by
  rw [divisorInBlowup_ker,←Scheme.IdealSheafData.comap_comp,affineTimeBlowup_over,
    Scheme.IdealSheafData.comap_comp,infinityCenter_chart,divisorInBlowup_ker]

def reesPositiveLine_onAffineTime :
    (Scheme.Modules.pullback o).obj (reesTwist J 1) ≅ reesTwist K 1 :=
  (Scheme.Modules.pullback o).mapIso (exceptionalIdealLineIso J) ≪≫
    openPulledIdealIso (D).ker o ≪≫ eqToIso (congrArg ambientIdealModule (affineExceptionalKer I)) ≪≫
    (exceptionalIdealLineIso K).symm

def positiveLine_affineTimeRestriction :
    (Scheme.Modules.pullback (exceptionalToAffineTimeBlowup I)).obj (reesTwist K 1) ≅
      completionHyperplane I :=
  (Scheme.Modules.pullback (exceptionalToAffineTimeBlowup I)).mapIso (reesPositiveLine_onAffineTime I).symm ≪≫
    (Scheme.Modules.pullbackComp (exceptionalToAffineTimeBlowup I) o).app _ ≪≫
    (Scheme.Modules.pullbackCongr (exceptionalToAffineTimeBlowup_over I)).app _

/-- Distinguished time section on the whole exceptional component. -/
def exceptionalMarkedTime : Γ(completionHyperplane I,⊤) :=
  (positiveLine_affineTimeRestriction I).hom.app ⊤
    (pullModuleSection (exceptionalToAffineTimeBlowup I) (reesTwist K 1) ⊤ (positiveTimeSection I))

end TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
end
