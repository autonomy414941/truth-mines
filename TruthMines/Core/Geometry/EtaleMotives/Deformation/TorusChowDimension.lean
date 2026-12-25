/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.SupportedTimeSpecialization
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.CenterCharts
public import TruthMines.Core.Geometry.EtaleMotives.AffineLineChowGenerators
public import TruthMines.Core.Geometry.EtaleMotives.FieldExtensionSchemeDimension
public import TruthMines.Core.Geometry.EtaleMotives.CompatibleFlatChowPull
public import TruthMines.Core.Geometry.EtaleMotives.FiniteFlatChowTrace

/-! # The actual parameter torus as a flat family of pure dimension one -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable (F : Type u) [Field F]
local notation "oneVar" => PUnit
local notation "S" => Spec (CommRingCat.of F)
local notation "A" => 𝔸(oneVar; S)
local notation "q" => (A ↘ S)

/-- The parameter used by the Rees deformation is a genuine coordinate on the affine line. -/
def polynomialLineIso : polynomialScheme F ≅ A :=
  Scheme.Spec.mapIso (MvPolynomial.uniqueAlgEquiv F oneVar).toRingEquiv.toCommRingCatIso.op ≪≫
    (AffineSpace.SpecIso oneVar (CommRingCat.of F)).symm

@[reassoc (attr := simp)] theorem polynomialLineIso_over :
    (polynomialLineIso F).hom ≫ q = polynomialProjection F := by
  simp only [polynomialLineIso,Iso.trans_hom,Iso.symm_hom,Category.assoc,AffineSpace.SpecIso_inv_over]
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (RingHom.ext fun a ↦ (MvPolynomial.uniqueAlgEquiv F oneVar).commutes a)

@[reassoc (attr := simp)] theorem torusInclusion_over :
    torusInclusion F ≫ polynomialProjection F = torusBase F := by
  rw [torusInclusion,polynomialProjection,torusBase,← Spec.map_comp]
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (RingHom.ext fun a ↦ Polynomial.toLaurent_C a)

private theorem torus_factor :
    ((torusInclusion F ≫ (polynomialLineIso F).hom) ≫ q) = torusBase F := by simp

instance torusBase_lft : LocallyOfFiniteType (torusBase F) := by
  rw [← torus_factor F]; infer_instance

instance torusBase_flat : AlgebraicGeometry.Flat (torusBase F) := by
  rw [← torus_factor F]; infer_instance

instance torusBase_quasiCompact : QuasiCompact (torusBase F) := by
  dsimp only [torusBase]
  infer_instance

/-- The Noetherianity of the punctured product is independent of any deformation ideal. -/
instance torusProduct_noetherian {X : Scheme.{u}} [AlgebraicGeometry.IsNoetherian X] (s : X ⟶ S) :
    AlgebraicGeometry.IsNoetherian (pullback s (torusBase F)) := by
  let π := pullback.fst s (torusBase F)
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have : CompactSpace (↑(pullback s (torusBase F) : Scheme.{u})) := (quasiCompact_iff_compactSpace π).mp inferInstance
  exact {}

theorem torusBase_pureOne : FibersOfPureDimension (torusBase F) 1 := by
  have h := FibersOfPureDimension.comp (torusInclusion F ≫ (polynomialLineIso F).hom) q
    (affineLine_pureOne oneVar S) (ChowPush.quasiFinite_pureDimension_zero _)
  have transport {a b : torus F ⟶ S} [LocallyOfFiniteType a] [LocallyOfFiniteType b] (he : a = b)
      (ha : FibersOfPureDimension a 1) : FibersOfPureDimension b 1 := by subst b; exact ha
  exact transport (torus_factor F) h

/-- The true projection from the punctured product has one-dimensional fibres,
also at every nonclosed point and after arbitrary change of the base. -/
theorem productProjection_pureOne {X : Scheme.{u}} (s : X ⟶ S) :
    FibersOfPureDimension (pullback.fst s (torusBase F)) 1 :=
  ChowPush.pureDimension_of_cartesian (IsPullback.of_hasPullback s (torusBase F)).flip (torusBase_pureOne F)

end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
