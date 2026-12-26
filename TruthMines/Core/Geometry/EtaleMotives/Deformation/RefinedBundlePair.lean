/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.VistoliInterchange
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.FlatRefinedGysin

/-! # The closed map of the Vistoli corner into both pulled normal bundles -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
open Vistoli ChangeAmbient
@[expose] public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {S X Y : Scheme.{u}} (f : S ⟶ X) (I : X.IdealSheafData)
  (r : ℕ) (hi : LocallyRegularSequence I r)
  (g : S ⟶ Y) (J : Y.IdealSheafData) (d : ℕ) (hj : LocallyRegularSequence J d)
abbrev refinedNormalOver := pulledNormalProjection f I r hi ≫ (I.comap f).subschemeι
@[reassoc] theorem refinedConeEmbedding_ambient :
    refinedConeEmbedding f I r hi ≫ refinedNormalOver f I r hi =
      globalConeInclusion (I.comap f) ≫ globalToOriginal (I.comap f) := by
  rw [refinedNormalOver,refinedConeEmbedding_over_assoc,normalConeToCenter_ambient]

local notation "a" => I.comap f
local notation "b" => J.comap g
local notation "qA" => globalConeInclusion (a) ≫ globalToOriginal (a)
local notation "qB" => globalConeInclusion (b) ≫ globalToOriginal (b)
local notation "nA" => refinedNormalOver f I r hi
local notation "nB" => refinedNormalOver g J d hj
local notation "eA" => refinedConeEmbedding f I r hi
local notation "eB" => refinedConeEmbedding g J d hj
/-- The common support for two refined intersections: over the intersection
of the two inverse-image centres it is the product of their pulled normal bundles. -/
abbrev refinedBundlePair := pullback nA nB

instance refinedBundlePair_noetherian [AlgebraicGeometry.IsNoetherian S] :
    AlgebraicGeometry.IsNoetherian (refinedBundlePair f I r hi g J d hj) := by
  let t : refinedBundlePair f I r hi g J d hj ⟶ S := pullback.fst nA nB ≫ nA
  have := LocallyOfFiniteType.isLocallyNoetherian t
  have : CompactSpace (refinedBundlePair f I r hi g J d hj : Scheme.{u}) :=
    (quasiCompact_iff_compactSpace t).mp inferInstance
  exact {}

/-- The scheme map is a closed immersion even when the original test scheme
is not transverse to either centre. -/
def refinedCornerEmbedding : vistoliCorner a b ⟶ refinedBundlePair f I r hi g J d hj :=
  (pullback.congrHom (refinedConeEmbedding_ambient f I r hi).symm
      (refinedConeEmbedding_ambient g J d hj).symm).hom ≫ fromBoth nA nB eA eB
instance : IsClosedImmersion (refinedCornerEmbedding f I r hi g J d hj) := by
  unfold refinedCornerEmbedding
  infer_instance
@[reassoc (attr := simp)] theorem refinedCornerEmbedding_fst :
    refinedCornerEmbedding f I r hi g J d hj ≫ pullback.fst nA nB =
      pullback.fst qA qB ≫ eA := by
  simp [refinedCornerEmbedding,fromBoth]
@[reassoc (attr := simp)] theorem refinedCornerEmbedding_snd :
    refinedCornerEmbedding f I r hi g J d hj ≫ pullback.snd nA nB =
      pullback.snd qA qB ≫ eB := by
  simp [refinedCornerEmbedding,fromBoth]
@[reassoc] theorem refinedCornerEmbedding_swap :
    refinedCornerEmbedding f I r hi g J d hj ≫ (pullbackSymmetry nA nB).hom =
      (pullbackSymmetry qA qB).hom ≫ refinedCornerEmbedding g J d hj f I r hi := by
  apply pullback.hom_ext <;> simp
end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
