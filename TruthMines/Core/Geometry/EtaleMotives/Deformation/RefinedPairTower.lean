/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.RefinedPairProjection
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.CartesianBundleChowInjective
/-! # The first level of the pair is a Cartesian vector bundle, even over excess loci -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
open ChangeAmbient ChowPush
@[expose] public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {X Y S : Scheme.{u}} (f : S ⟶ X) (I : X.IdealSheafData)
  (g : S ⟶ Y) (J : Y.IdealSheafData) (d : ℕ) (hd : LocallyRegularSequence J d)
local notation "iA" => (I.comap f).subschemeι
local notation "iB" => (J.comap g).subschemeι
local notation "pB" => pulledNormalProjection g J d hd
local notation "nB" => refinedNormalOver g J d hd
local notation "j" => (I.comap (nB ≫ f)).subschemeι
local notation "v" => firstNormalCenterProjection f I g J d hd
local notation "w" => pullback.snd iA iB
/-- Pulling the first normal bundle to the common support produces exactly
the centre encountered after the first normal-bundle projection. -/
theorem firstNormalCenter_cartesian : IsPullback (j) (v) (pB) (w) := by
  apply IsPullback.flip
  apply IsPullback.of_right _ (pullback.lift_snd ..) (IsPullback.of_hasPullback iA iB)
  rw [pullback.lift_fst]
  exact (testCenter_cartesian (nB) f I).flip
instance firstNormalCenter_separated : IsSeparated (v) :=
  MorphismProperty.of_isPullback (firstNormalCenter_cartesian f I g J d hd)
    (inferInstance : IsSeparated pB)
instance firstNormalCenter_flat : Flat (v) :=
  MorphismProperty.of_isPullback (firstNormalCenter_cartesian f I g J d hd)
    (inferInstance : Flat pB)
instance firstNormalCenter_lft : LocallyOfFiniteType (v) :=
  MorphismProperty.of_isPullback (firstNormalCenter_cartesian f I g J d hd)
    (inferInstance : LocallyOfFiniteType pB)
instance firstNormalCenter_qc : QuasiCompact (v) :=
  MorphismProperty.of_isPullback (firstNormalCenter_cartesian f I g J d hd)
    (inferInstance : QuasiCompact pB)
attribute [local instance] NormalDeformation.centerNoetherian NormalDeformation.bundleNoetherian
variable (s : S ⟶ Spec (.of k)) [AlgebraicGeometry.IsNoetherian S]
  [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
local notation "sW" => pullback.snd iA iB ≫ iB ≫ s
local instance : AlgebraicGeometry.IsNoetherian (pullback iA iB) :=
  noetherian_of_immersion (pullback.snd iA iB)
theorem firstNormalCenter_pull_injective (p : ℤ) :
    Function.Injective (fieldFlatChowPull v sW _ rfl
      (pureDimension_of_cartesian (firstNormalCenter_cartesian f I g J d hd)
        (VectorTotalSpace.pureFibers _ d (pulledFrames g J d hd))) p (p+d) rfl) :=
  cartesianBundle_fieldFlat_injective _ d (pulledFrames g J d hd) w j v
    (firstNormalCenter_cartesian f I g J d hd) sW p (p+d) rfl
end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
