module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ComplexSchemeCharacteristic

/-! # Complex Augmentation Naturality

The kernel action on the first variable and the vertical coefficient maps commute. This gives naturality of the augmented two-ended complex and its endpoint. -/
@[expose] public noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
open CategoryTheory HomologicalComplex MonoidalCategory GlobalHKR ZariskiHKR
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section UnboundedUnitNaturality
variable {C : Type u} [Category.{u} C] {R E : Cᵒᵖ ⥤ CommRingCat.{u}}
variable (l r : R ⟶ E) (μ : E ⟶ R) (hl : l ≫ μ = 𝟙 R) (hr : r ≫ μ = 𝟙 R)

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

variable {X S : _root_.AlgebraicGeometry.Scheme.{u}} (f : X ⟶ S)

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
end UnboundedUnitNaturality

section ComplexAugmentationNaturality
open CategoryTheory.Limits DerivedCategory _root_.AlgebraicGeometry
open Atiyah
attribute [local instance] HasDerivedCategory.standard
variable {X S : Scheme.{u}} (f : X ⟶ S)

theorem pointKernelTotalIso_inv_naturality
    {M N : CochainComplex (PresheafOfModulesOfCommRing.{u} (siteRings X)) ℤ} (g : M ⟶ N) :
    g ≫ (pointKernelTotalIso f N).inv = (pointKernelTotalIso f M).inv ≫ mapBifunctorMap (𝟙 (sitePointKernel f)) g
      (coefficientActionBifunctor (siteEnvelopeLeft f) (siteEnvelopeRight f)).flip upZ := by
  let F := (coefficientActionBifunctor (siteEnvelopeLeft f) (siteEnvelopeRight f)).flip
  let P := sitePointKernel f
  let I := zeroKernelCoeffUnit f
  ext n : 1
  let v (L : CochainComplex (PresheafOfModulesOfCommRing.{u} (siteRings X)) ℤ) :=
    ιMapBifunctor P L F upZ 0 n n (zeroPlusDegree n)
  have he : g.f n ≫ I.inv.app (N.X n) = I.inv.app (M.X n) ≫ (F.obj (P.X 0)).map (g.f n) :=
    I.inv.naturality (g.f n)
  change g.f n ≫ I.inv.app (N.X n) ≫ v N = (I.inv.app (M.X n) ≫ v M) ≫ _
  rw [← Category.assoc, he, Category.assoc, Category.assoc]
  congr 1
  dsimp only [v]
  rw [ι_mapBifunctorMap, HomologicalComplex.id_f, F.map_id, NatTrans.id_app, Category.id_comp]

theorem pointKernelTotalIso_naturality
    {M N : CochainComplex (PresheafOfModulesOfCommRing.{u} (siteRings X)) ℤ} (g : M ⟶ N) :
    mapBifunctorMap (𝟙 (sitePointKernel f)) g
      (coefficientActionBifunctor (siteEnvelopeLeft f) (siteEnvelopeRight f)).flip upZ ≫
      (pointKernelTotalIso f N).hom = (pointKernelTotalIso f M).hom ≫ g := by
  rw [← cancel_epi (pointKernelTotalIso f M).inv, ← Category.assoc, ← pointKernelTotalIso_inv_naturality f,
    Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]

theorem complexChartCounit_naturality {M N : CochainComplex X.Modules ℤ} (g : M ⟶ N) :
    ((ordinaryModuleSheafification X).mapHomologicalComplex upZ).map
        (((ordinaryChartSections X).mapHomologicalComplex upZ).map g) ≫ (complexChartCounit N).hom =
      (complexChartCounit M).hom ≫ g := by
  let E := ordinaryModuleEquiv X
  ext n : 1
  let h := g.f n
  have e := ordinaryAlreadySheafIso_naturality (E.inverse.map h)
  have c := E.counitIso.hom.naturality h
  simp only [Functor.comp_map, Functor.id_map] at c
  change (ordinaryModuleSheafification X).map (E.inverse.map h).val ≫ (ordinaryAlreadySheafIso _).hom ≫ E.counitIso.hom.app _ =
    ((ordinaryAlreadySheafIso _).hom ≫ E.counitIso.hom.app _) ≫ h
  rw [← Category.assoc, e, Category.assoc, c, Category.assoc]
end ComplexAugmentationNaturality

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
