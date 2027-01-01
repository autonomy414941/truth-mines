/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity.InfinityFamily
public import TruthMines.Core.AlgebraicGeometry.Blowup.ExceptionalTwistDescent

/-! # Lifting the time coordinate to the exceptional line

The pullback of time to the closed component vanishes as a function. Its
lift to the exceptional ideal, regarded as a line, is the section which
later gives the hyperplane of the completed cone. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry Opposite
open TruthMines.Core.AlgebraicGeometry.SchemeModuleSections
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
namespace TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{u}} (I : X.IdealSheafData)
set_option quotPrecheck false
local notation "J" => I.map (axisZero X)
local notation "D" => divisorInBlowup J
local notation "W" => scheme J
abbrev localTimeCoordinate (X : Scheme.{u}) := AffineSpace.coord X (PUnit.unit : PUnit.{u+1})
local notation "t" => localTimeCoordinate X

def timeOnAffineBlowup : Γ(W,⊤) := (projection J).appTop t

theorem exceptional_time_zero : (D).appTop (timeOnAffineBlowup I) = 0 := by
  let f := I.subschemeι ≫ axisZero X
  let back := (asIso f.toImage).inv
  have h : back ≫ f = f.imageι := by
    calc back ≫ f = back ≫ f.toImage ≫ f.imageι := congrArg (back ≫ ·) f.toImage_imageι.symm
         _ = f.imageι := IsIso.inv_hom_id_assoc ..
  have h' : (D ≫ projection J) = (divisorOverCenter J ≫ back ≫ I.subschemeι) ≫ axisZero X := by
    rw [Category.assoc,Category.assoc]
    exact (pullback.condition (f := projection J) (g := (J).subschemeι)).trans (congrArg (divisorOverCenter J ≫ ·) h.symm)
  change (D ≫ projection J).appTop t = 0
  rw [h']
  change (divisorOverCenter J ≫ back ≫ I.subschemeι).appTop ((axisZero X).appTop t) = 0
  rw [axisZero_coordinate,map_zero]

/-- Lifting an actual global function, with the scheme-theoretic vanishing
condition, to an actual section of the geometric exceptional ideal. -/
def markedTimeInIdeal : Γ(ambientIdealModule (D).ker,⊤) := by
  let F := sectionEval W ⊤
  let e := F.mapIso (ambientIdealIsKernel D) ≪≫ moduleKernelSections (idealRestriction D) ⊤
  exact e.inv ⟨timeOnAffineBlowup I,exceptional_time_zero I⟩

/-- The corresponding section of the positive Rees line, before restricting
the module to the exceptional divisor. -/
def positiveTimeSection : Γ(reesTwist J 1,⊤) :=
  (Scheme.Modules.Hom.app (X := W) (exceptionalIdealLineIso J).inv ⊤) (markedTimeInIdeal I)

end TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
end
