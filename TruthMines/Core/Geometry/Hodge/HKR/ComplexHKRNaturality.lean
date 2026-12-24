module

public import TruthMines.Core.Geometry.Hodge.HKR.ComplexCharacteristicNaturality
public import TruthMines.Core.Geometry.Hodge.HKR.ComplexSchemeHKRSplitting

/-! # The HKR comparison intertwines arbitrary coefficient maps -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Functor HomologicalComplex MonoidalCategory AlgebraicGeometry
namespace TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
open GlobalHKR ZariskiHKR
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def foldedTotalComparison {C : Type u} [Category.{u} C] {R E : Cᵒᵖ ⥤ CommRingCat.{u}} (μ : E ⟶ R)
    (P : CochainComplex (PresheafOfModulesOfCommRing.{u} E) ℤ) :
    (((reducedActionBifunctor μ).flip).map₂CochainComplex).obj P ≅
      ((curriedTensor _).map₂CochainComplex).obj (((diagramExtension μ).mapHomologicalComplex upZ).obj P) :=
  NatIso.ofComponents (foldedTotalIso μ P) (fun {M N} g => by
    let B := (reducedActionBifunctor μ).flip.mapBifunctorHomologicalComplex upZ upZ
    let D := (curriedTensor (PresheafOfModulesOfCommRing.{u} R)).mapBifunctorHomologicalComplex upZ upZ
    let T := ((diagramExtension μ).mapHomologicalComplex upZ).obj P
    change HomologicalComplex₂.total.map ((B.map (𝟙 P)).app M ≫ (B.obj P).map g) upZ ≫
        HomologicalComplex₂.total.map (foldedDoubleIso μ P N).hom upZ =
      HomologicalComplex₂.total.map (foldedDoubleIso μ P M).hom upZ ≫
        HomologicalComplex₂.total.map ((D.map (𝟙 T)).app M ≫ (D.obj T).map g) upZ
    rw [B.map_id, D.map_id, NatTrans.id_app, NatTrans.id_app, Category.id_comp, Category.id_comp,
      ← HomologicalComplex₂.total.map_comp, ← HomologicalComplex₂.total.map_comp]
    apply congrArg (fun s => HomologicalComplex₂.total.map s upZ)
    ext i j : 2
    change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
    rw [Category.comp_id, Category.id_comp]
    rfl)

variable {X S : Scheme.{u}} (f : X ⟶ S) [Fact (IsField (baseGlobalSections S))]
variable [CharZero (baseGlobalSections S)] [IsAffine S] [Smooth f]

abbrev siteExteriorAction :=
  ((curriedTensor (PresheafOfModulesOfCommRing.{u} (siteRings X))).map₂CochainComplex).obj
    ((siteExteriorComplex f).extend ComplexShape.embeddingDownNat)

def siteUnboundedHKRNat :
    (((reducedActionBifunctor (siteFoldRings f)).flip).map₂CochainComplex).obj (siteBarKernel f) ⟶
      siteExteriorAction f := by
  let G := (curriedTensor (PresheafOfModulesOfCommRing.{u} (siteRings X))).map₂CochainComplex
  let F := diagramExtension (siteFoldRings f)
  let I := ResolvedCap.mapExtendIso F ComplexShape.embeddingDownNat (diagramBarComplex (siteChartDiagram f))
  exact (foldedTotalComparison (siteFoldRings f) (siteBarKernel f)).hom ≫ G.map I.hom ≫
    G.map (extendMap (siteFoldedBarHKR f) ComplexShape.embeddingDownNat)

abbrev schemeExteriorAction :=
  (ordinaryChartSections X).mapHomologicalComplex upZ ⋙ siteExteriorAction f ⋙
    (ordinaryModuleSheafification X).mapHomologicalComplex upZ

def schemeUnboundedHKRNat : schemeReducedAction f ⟶ schemeExteriorAction f where
  app M := ((ordinaryModuleSheafification X).mapHomologicalComplex upZ).map (siteUnboundedHKR f (complexChartCoefficient M))
  naturality {M N} g := by
    let V := (ordinaryModuleSheafification X).mapHomologicalComplex upZ
    let t := ((ordinaryChartSections X).mapHomologicalComplex upZ).map g
    let u := siteUnboundedHKRNat f
    exact (V.map_comp _ _).symm.trans ((congrArg (fun k => V.map k) (u.naturality t)).trans (V.map_comp _ _))

instance (M : CochainComplex X.Modules ℤ) : QuasiIso ((schemeUnboundedHKRNat f).app M) := by
  change QuasiIso (((ordinaryModuleSheafification X).mapHomologicalComplex upZ).map (siteUnboundedHKR f (complexChartCoefficient M)))
  infer_instance

end TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
