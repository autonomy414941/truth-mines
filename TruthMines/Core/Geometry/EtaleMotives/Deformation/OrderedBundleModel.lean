/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.RefinedPairTower
/-! # A Cartesian model for the bundle tower in the order in which Gysin is applied -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
open ChangeAmbient
@[expose] public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {X Y S : Scheme.{u}} (f : S ⟶ X) (I : X.IdealSheafData)
  (r : ℕ) (hr : LocallyRegularSequence I r) (g : S ⟶ Y) (J : Y.IdealSheafData)
  (d : ℕ) (hd : LocallyRegularSequence J d)
local notation "iA" => (I.comap f).subschemeι
local notation "iB" => (J.comap g).subschemeι
local notation "pA" => pulledNormalProjection f I r hr
local notation "pB" => pulledNormalProjection g J d hd
local notation "nA" => refinedNormalOver f I r hr
local notation "nB" => refinedNormalOver g J d hd
local notation "fB" => iB ≫ f
local notation "fN" => pB ≫ fB
local notation "j" => (I.comap fN).subschemeι
local notation "π" => pulledNormalProjection fN I r hr
local notation "w" => testCenterMap pB fB I
local notation "u" => testBundleMap pB fB I r hr
local notation "v" => testBundleMap iB f I r hr
local notation "o" => orderedCenterToCommon f I g J
local notation "P" => refinedPairProjection f I r hr g J d hd
/-- A pasted rectangle: the middle edge belongs to the normal bundle over B,
not to the intrinsic normal cone of its inverse-image centre. -/
theorem orderedBundle_cartesian :
    IsPullback (u ≫ v) (π ≫ j) nA nB :=
  (testBundleOver_cartesian pB fB I r hr).paste_horiz
    (testBundleOver_cartesian iB f I r hr)
def orderedBundleModel :
    pulledNormalBundle fN I r hr ≅ refinedBundlePair f I r hr g J d hd :=
  (orderedBundle_cartesian f I r hr g J d hd).isoPullback
local notation "e" => orderedBundleModel f I r hr g J d hd
@[reassoc (attr := simp)] theorem orderedBundleModel_fst :
    (e).hom ≫ pullback.fst nA nB = u ≫ v :=
  (orderedBundle_cartesian f I r hr g J d hd).isoPullback_hom_fst
@[reassoc (attr := simp)] theorem orderedBundleModel_snd :
    (e).hom ≫ pullback.snd nA nB = π ≫ j :=
  (orderedBundle_cartesian f I r hr g J d hd).isoPullback_hom_snd
theorem orderedBundle_center_square :
    IsPullback (e).hom (π ≫ w) P (o).hom := by
  apply IsPullback.of_horiz_isIso
  constructor
  apply pullback.hom_ext
  · simp only [Category.assoc,refinedPairProjection_fst,orderedBundleModel_fst_assoc,
      orderedCenterToCommon_fst,testBundle_projection,testBundle_projection_assoc]
  · simp only [Category.assoc,refinedPairProjection_snd,orderedBundleModel_snd_assoc,
      orderedCenterToCommon_snd,testCenter_ambient]
end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
