module

public import TruthMines.Core.Geometry.Hodge.HKR.ComplexSchemeCharacteristic

/-! # Naturality of the characteristic unit in a complex coefficient

The kernel action and the reduced action are genuine functors of the
coefficient. Naturality is checked on the bifunctor maps before passing
to the unbounded total, rather than inferred from a family of maps on
cohomology. -/
@[expose] public noncomputable section
open CategoryTheory HomologicalComplex MonoidalCategory
namespace TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
open GlobalHKR
universe u
variable {C : Type u} [Category.{u} C] {R E : Cᵒᵖ ⥤ CommRingCat.{u}}
variable (l r : R ⟶ E) (μ : E ⟶ R) (hl : l ≫ μ = 𝟙 R) (hr : r ≫ μ = 𝟙 R)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem coefficientTotalUnit_naturality (P : CochainComplex (PresheafOfModulesOfCommRing.{u} E) ℤ)
    {M N : CochainComplex (PresheafOfModulesOfCommRing.{u} R) ℤ} (g : M ⟶ N) :
    mapBifunctorMap (𝟙 P) g (coefficientActionBifunctor l r).flip upZ ≫ coefficientTotalUnit l r μ hl hr upZ P N =
      coefficientTotalUnit l r μ hl hr upZ P M ≫ mapBifunctorMap (𝟙 P) g (reducedActionBifunctor μ).flip upZ := by
  simp only [mapBifunctorMap, coefficientTotalUnit, ← HomologicalComplex₂.total.map_comp]
  apply congrArg (fun t => HomologicalComplex₂.total.map t upZ)
  ext p q : 2
  simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, Functor.mapBifunctorHomologicalComplex_map_app_f_f,
    Functor.mapBifunctorHomologicalComplex_obj_map_f_f,
    HomologicalComplex₂.homMk_f_f]
  rw [((coefficientActionBifunctor l r).flip).map_id, ((reducedActionBifunctor μ).flip).map_id]
  simp only [NatTrans.id_app]
  exact (coefficientDiagonalUnit_natural_coefficient l r μ hl hr (g.f q) (P.X p))

variable {X S : AlgebraicGeometry.Scheme.{u}} (f : X ⟶ S)
open ZariskiHKR

theorem siteTotalAugmentation_naturality
    {M N : CochainComplex (PresheafOfModulesOfCommRing.{u} (siteRings X)) ℤ} (g : M ⟶ N) :
    mapBifunctorMap (𝟙 (siteBarKernel f)) g (coefficientActionBifunctor (siteEnvelopeLeft f) (siteEnvelopeRight f)).flip upZ ≫
      siteTotalAugmentation f N = siteTotalAugmentation f M ≫
      mapBifunctorMap (𝟙 (sitePointKernel f)) g (coefficientActionBifunctor (siteEnvelopeLeft f) (siteEnvelopeRight f)).flip upZ := by
  let F := (coefficientActionBifunctor (siteEnvelopeLeft f) (siteEnvelopeRight f)).flip
  let B := F.mapBifunctorHomologicalComplex upZ upZ
  let t := siteBarKernelEpsilon f
  have h := (B.map t).naturality g
  simp only [mapBifunctorMap, siteTotalAugmentation, kernelDoubleArrow, ← HomologicalComplex₂.total.map_comp]
  apply congrArg (fun t => HomologicalComplex₂.total.map t upZ)
  change ((B.map (𝟙 _)).app M ≫ (B.obj _).map g) ≫ (B.map t).app N =
    (B.map t).app M ≫ (B.map (𝟙 _)).app M ≫ (B.obj _).map g
  rw [B.map_id, B.map_id]
  simpa only [NatTrans.id_app, Category.id_comp] using h

end TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
