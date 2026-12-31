module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.UnboundedTensorComparison
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ComplexSchemeCharacteristic

/-! # Geometric HKR splitting with arbitrary unbounded coefficients

After sheafification the target of the independent bar roof compares
quasi-isomorphically with the total of the actual exterior-form complex
tensored with the coefficient. None of its terms need be flat or
projective. This does not use HKR as the definition of the characteristic
morphism. -/
@[expose] public noncomputable section
open CategoryTheory HomologicalComplex DerivedCategory MonoidalCategory AlgebraicGeometry
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
open GlobalHKR ZariskiHKR SignedBar
universe u
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X S : Scheme.{u}} (f : X ⟶ S) [Fact (IsField (baseGlobalSections S))]
variable [CharZero (baseGlobalSections S)] [IsAffine S] [Smooth f]

abbrev exteriorTensorTotal (N : CochainComplex (PresheafOfModulesOfCommRing.{u} (siteRings X)) ℤ) :=
  mapBifunctor ((siteExteriorComplex f).extend ComplexShape.embeddingDownNat) N (curriedTensor _) upZ

/-- Reassociate the two functors at the bicomplex level, before choosing any coproducts. -/
def foldedDoubleIso {C : Type u} [Category.{u} C] {R E : Cᵒᵖ ⥤ CommRingCat.{u}} (μ : E ⟶ R)
    (P : CochainComplex (PresheafOfModulesOfCommRing.{u} E) ℤ)
    (N : CochainComplex (PresheafOfModulesOfCommRing.{u} R) ℤ) :
    ((((reducedActionBifunctor μ).flip).mapBifunctorHomologicalComplex upZ upZ).obj P).obj N ≅
      (((curriedTensor _).mapBifunctorHomologicalComplex upZ upZ).obj
        (((diagramExtension μ).mapHomologicalComplex upZ).obj P)).obj N := by
  refine HomologicalComplex.Hom.isoOfComponents (fun i =>
    HomologicalComplex.Hom.isoOfComponents (fun j => Iso.refl _) (fun j k _ => ?_)) (fun i k _ => ?_)
  · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
    rfl
  · ext j : 1
    simp only [HomologicalComplex.comp_f, HomologicalComplex.Hom.isoOfComponents_hom_f,
      Iso.refl_hom, Category.id_comp, Category.comp_id]
    rfl

def foldedTotalIso {C : Type u} [Category.{u} C] {R E : Cᵒᵖ ⥤ CommRingCat.{u}} (μ : E ⟶ R)
    (P : CochainComplex (PresheafOfModulesOfCommRing.{u} E) ℤ)
    (N : CochainComplex (PresheafOfModulesOfCommRing.{u} R) ℤ) :
    mapBifunctor P N (reducedActionBifunctor μ).flip upZ ≅
      mapBifunctor (((diagramExtension μ).mapHomologicalComplex upZ).obj P) N (curriedTensor _) upZ :=
  HomologicalComplex₂.total.mapIso (foldedDoubleIso μ P N) upZ

def siteUnboundedHKR (N : CochainComplex (PresheafOfModulesOfCommRing.{u} (siteRings X)) ℤ) :
    mapBifunctor (siteBarKernel f) N (reducedActionBifunctor (siteFoldRings f)).flip upZ ⟶ exteriorTensorTotal f N := by
  let F := diagramExtension (siteFoldRings f)
  let I := ResolvedCap.mapExtendIso F ComplexShape.embeddingDownNat (diagramBarComplex (siteChartDiagram f))
  let G := ((curriedTensor (PresheafOfModulesOfCommRing.{u} (siteRings X))).map₂HomologicalComplex upZ upZ upZ).flip.obj N
  exact (foldedTotalIso (siteFoldRings f) (siteBarKernel f) N).hom ≫ G.map I.hom ≫ G.map (extendMap (siteFoldedBarHKR f) ComplexShape.embeddingDownNat)

instance (N : CochainComplex (PresheafOfModulesOfCommRing.{u} (siteRings X)) ℤ) : QuasiIso (siteUnboundedHKR f N) := by
  let F := diagramExtension (siteFoldRings f)
  let I := ResolvedCap.mapExtendIso F ComplexShape.embeddingDownNat (diagramBarComplex (siteChartDiagram f))
  let G := ((curriedTensor (PresheafOfModulesOfCommRing.{u} (siteRings X))).map₂HomologicalComplex upZ upZ upZ).flip.obj N
  let a := extendMap (siteFoldedBarHKR f) ComplexShape.embeddingDownNat
  have : QuasiIso (G.map a) := siteComplexHKR_quasiIso f N
  change QuasiIso ((foldedTotalIso (siteFoldRings f) (siteBarKernel f) N).hom ≫ G.map I.hom ≫ G.map a)
  infer_instance

abbrev complexSchemeExterior (M : CochainComplex X.Modules ℤ) :=
  ((ordinaryModuleSheafification X).mapHomologicalComplex upZ).obj (exteriorTensorTotal f (complexChartCoefficient M))

def complexSchemeHKRIso (M : CochainComplex X.Modules ℤ) : Q.obj (complexReducedBar f M) ≅ Q.obj (complexSchemeExterior f M) :=
  asIso (Q.map (((ordinaryModuleSheafification X).mapHomologicalComplex upZ).map
    (siteUnboundedHKR f (complexChartCoefficient M))))

def complexHodgeCharacteristic (M : CochainComplex X.Modules ℤ) : Q.obj M ⟶ Q.obj (complexSchemeExterior f M) :=
  complexSchemeCharacteristic f M ≫ (complexSchemeHKRIso f M).hom

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
