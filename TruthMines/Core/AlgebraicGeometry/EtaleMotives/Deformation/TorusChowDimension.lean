/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.SupportedTimeSpecialization
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.CenterCharts
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.RelativeAffineChart
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.AffineLineChowGenerators
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FieldExtensionSchemeDimension
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.CompatibleFlatChowPull
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteFlatChowTrace

/-! # The actual parameter torus as a flat family of pure dimension one -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable (F : Type u) [Field F]
local notation "oneVar" => PUnit
local notation "S" => Spec (CommRingCat.of F)
local notation "A" => 𝔸(oneVar; S)
local notation "q" => (A ↘ S)

private theorem torus_factor :
    ((torusInclusion F ≫ (ChowPush.ProjectiveLine.nativeAffineIso F oneVar).inv) ≫ q) = torusBase F := by
  rw [Category.assoc,ChowPush.ProjectiveLine.nativeAffineIso_inv_over,torusInclusion_over]

instance torusBase_lft : LocallyOfFiniteType (torusBase F) := by
  rw [← torus_factor F]; infer_instance

instance torusBase_flat : _root_.AlgebraicGeometry.Flat (torusBase F) := by
  rw [← torus_factor F]; infer_instance

instance torusBase_quasiCompact : QuasiCompact (torusBase F) := by
  dsimp only [torusBase]
  infer_instance

/-- The Noetherianity of the punctured product is independent of any deformation ideal. -/
instance torusProduct_noetherian {X : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian X] (s : X ⟶ S) :
    _root_.AlgebraicGeometry.IsNoetherian (pullback s (torusBase F)) := by
  let π := pullback.fst s (torusBase F)
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have : CompactSpace (↑(pullback s (torusBase F) : Scheme.{u})) := (quasiCompact_iff_compactSpace π).mp inferInstance
  exact {}

theorem torusBase_pureOne : FibersOfPureDimension (torusBase F) 1 := by
  have h := FibersOfPureDimension.comp (torusInclusion F ≫ (ChowPush.ProjectiveLine.nativeAffineIso F oneVar).inv) q
    (affineLine_pureOne oneVar S) (ChowPush.quasiFinite_pureDimension_zero _)
  have transport {a b : torus F ⟶ S} [LocallyOfFiniteType a] [LocallyOfFiniteType b] (he : a = b)
      (ha : FibersOfPureDimension a 1) : FibersOfPureDimension b 1 := by subst b; exact ha
  exact transport (torus_factor F) h

/-- The true projection from the punctured product has one-dimensional fibres,
also at every nonclosed point and after arbitrary change of the base. -/
theorem productProjection_pureOne {X : Scheme.{u}} (s : X ⟶ S) :
    FibersOfPureDimension (pullback.fst s (torusBase F)) 1 :=
  ChowPush.pureDimension_of_cartesian (IsPullback.of_hasPullback s (torusBase F)).flip (torusBase_pureOne F)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
