module

public import TruthMines.Core.Geometry.Hodge.HKR.UnboundedUnitNaturality

/-! # The augmentation natural transformation on complexes of scheme modules -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex DerivedCategory MonoidalCategory AlgebraicGeometry
namespace TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
open GlobalHKR ZariskiHKR Atiyah
universe u
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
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

end TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
