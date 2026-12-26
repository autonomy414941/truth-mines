/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.GradedRefinedGysin
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.FlatRefinedGysin

/-! # Genuine common support for two ordered refined Gysin operations -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
open ChangeAmbient ChowPush
@[expose] public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {S X Y : Scheme.{u}}
variable (f : S ⟶ X) (I : X.IdealSheafData) (g : S ⟶ Y) (J : Y.IdealSheafData)
local notation "a" => I.comap f
local notation "b" => J.comap g
local notation "iA" => (I.comap f).subschemeι
local notation "iB" => (J.comap g).subschemeι
local notation "v" => (I.comap (iB ≫ f)).subschemeι
/-- Both orders are transported to a single scheme-theoretic intersection;
using only its set-theoretic support here would lose multiplicities. -/
def orderedCenterToCommon :
    (I.comap (iB ≫ f)).subscheme ≅ pullback iA iB :=
  (testCenter_cartesian iB f I).flip.isoPullback
@[reassoc (attr := simp)] theorem orderedCenterToCommon_fst :
    (orderedCenterToCommon f I g J).hom ≫ pullback.fst iA iB = testCenterMap iB f I :=
  (testCenter_cartesian iB f I).flip.isoPullback_hom_fst
@[reassoc (attr := simp)] theorem orderedCenterToCommon_snd :
    (orderedCenterToCommon f I g J).hom ≫ pullback.snd iA iB = v :=
  (testCenter_cartesian iB f I).flip.isoPullback_hom_snd
@[reassoc] theorem orderedCenterToCommon_over :
    (orderedCenterToCommon f I g J).hom ≫ pullback.fst iA iB ≫ iA = v ≫ iB := by
  rw [orderedCenterToCommon_fst_assoc,testCenter_ambient]

attribute [local instance] NormalDeformation.centerNoetherian NormalDeformation.bundleNoetherian
variable (s : S ⟶ Spec (.of k)) [AlgebraicGeometry.IsNoetherian S]
  [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
local instance : AlgebraicGeometry.IsNoetherian (pullback iA iB) :=
  noetherian_of_immersion (pullback.fst iA iB)
local notation "sO" => (v) ≫ iB ≫ s
local notation "sT" => pullback.fst iA iB ≫ iA ≫ s
theorem orderedCenterToCommon_field :
    (orderedCenterToCommon f I g J).hom ≫ (sT) = (sO) := by
  rw [orderedCenterToCommon_over_assoc]

/-- Apply the two genuine Gysin operations and express the result on their
common fibre product over the arbitrary test scheme S (Fulton, Thm. 6.4). -/
def orderedRefinedIntersection (r : ℕ) (hr : LocallyRegularSequence I r)
    (d : ℕ) (hd : LocallyRegularSequence J d) (p n : ℤ) (hn : n=p+r+d) :
    ChowGroup (.ofField s) n →+ ChowGroup (.ofField (sT)) p :=
  (properChowPushOver (orderedCenterToCommon f I g J).hom (sT) (sO)
      (orderedCenterToCommon_field f I g J s) p).comp
    ((refinedGysin (iB ≫ f) I r hr (iB ≫ s) p).comp
      (gysinOnAt g J _ rfl d hd s (p+r) n hn))

end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
