/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.RefinedTestBundlePair
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.OrderedRefinedIntersection
/-! # Put both normal bundles over the actual common centre -/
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
local notation "a" => I.comap f
local notation "b" => J.comap g
local notation "iA" => (a).subschemeι
local notation "iB" => (b).subschemeι
local notation "pB" => pulledNormalProjection g J d hd
local notation "pA" => pulledNormalProjection f I r hr
local notation "nA" => refinedNormalOver f I r hr
local notation "nB" => refinedNormalOver g J d hd
/-- Over the actual fibre product of the inverse-image centres. -/
def refinedPairProjection : refinedBundlePair f I r hr g J d hd ⟶ pullback iA iB :=
  pullback.lift (pullback.fst nA nB ≫ pA) (pullback.snd nA nB ≫ pB)
    (by simpa only [Category.assoc,refinedNormalOver] using (pullback.condition (f:=nA) (g:=nB)))
@[reassoc (attr := simp)] theorem refinedPairProjection_fst :
    refinedPairProjection f I r hr g J d hd ≫ pullback.fst iA iB = pullback.fst nA nB ≫ pA :=
  pullback.lift_fst ..
@[reassoc (attr := simp)] theorem refinedPairProjection_snd :
    refinedPairProjection f I r hr g J d hd ≫ pullback.snd iA iB = pullback.snd nA nB ≫ pB :=
  pullback.lift_snd ..
@[reassoc] theorem refinedPairProjection_swap :
    refinedPairProjection f I r hr g J d hd ≫ (pullbackSymmetry iA iB).hom =
      (pullbackSymmetry nA nB).hom ≫ refinedPairProjection g J d hd f I r hr := by
  apply pullback.hom_ext <;> simp [Category.assoc]
local notation "z" => I.comap (nB ≫ f)
local notation "j" => (z).subschemeι
local notation "π" => pulledNormalProjection (nB ≫ f) I r hr
local notation "e" => testBundleOverIso nB f I r hr
def firstNormalCenterProjection : (z).subscheme ⟶ pullback iA iB :=
  pullback.lift (testCenterMap nB f I) (j ≫ pB)
    (by rw [testCenter_ambient,Category.assoc]; rfl)
@[reassoc] theorem secondBundle_comp_toCommon :
    (e).hom ≫ refinedPairProjection f I r hr g J d hd =
    π ≫ firstNormalCenterProjection f I g J d hd := by
  apply pullback.hom_ext
  · simp only [Category.assoc,refinedPairProjection_fst,testBundleOverIso_fst_assoc,
      testBundle_projection,firstNormalCenterProjection,pullback.lift_fst]
  · simp only [Category.assoc,refinedPairProjection_snd,testBundleOverIso_snd_assoc,
      firstNormalCenterProjection,pullback.lift_snd]
end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
