module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ComplexAugmentationNaturality
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ComplexSchemeHKRSplitting

/-! # Complex HKRNaturality

The two-ended characteristic and the independently constructed HKR map are natural in chain maps of unbounded coefficient complexes. -/
@[expose] public noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
open CategoryTheory HomologicalComplex MonoidalCategory _root_.AlgebraicGeometry GlobalHKR ZariskiHKR
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section ComplexCharacteristicNaturality
open DerivedCategory
open Atiyah
attribute [local instance] HasDerivedCategory.standard
variable {X S : Scheme.{u}} (f : X ⟶ S)
abbrev schemeBarAction :=
  (ordinaryChartSections X).mapHomologicalComplex upZ ⋙
    (((coefficientActionBifunctor (siteEnvelopeLeft f) (siteEnvelopeRight f)).flip).map₂HomologicalComplex
      upZ upZ upZ).obj (siteBarKernel f) ⋙ (ordinaryModuleSheafification X).mapHomologicalComplex upZ
abbrev schemeReducedAction :=
  (ordinaryChartSections X).mapHomologicalComplex upZ ⋙
    (((reducedActionBifunctor (siteFoldRings f)).flip).map₂HomologicalComplex upZ upZ upZ).obj (siteBarKernel f) ⋙
      (ordinaryModuleSheafification X).mapHomologicalComplex upZ

set_option maxHeartbeats 600000 in
def schemeAugmentationNat : schemeBarAction f ⟶ 𝟭 _ where
  app := complexSchemeAugmentation f
  naturality {M N} g := by
    let V := (ordinaryModuleSheafification X).mapHomologicalComplex upZ
    let t := ((ordinaryChartSections X).mapHomologicalComplex upZ).map g
    let M' := complexChartCoefficient M
    let N' := complexChartCoefficient N
    let F := (coefficientActionBifunctor (siteEnvelopeLeft f) (siteEnvelopeRight f)).flip
    let b := mapBifunctorMap (𝟙 (siteBarKernel f)) t F upZ
    let p := mapBifunctorMap (𝟙 (sitePointKernel f)) t F upZ
    have hb : b ≫ siteTotalAugmentation f N' = siteTotalAugmentation f M' ≫ p :=
      siteTotalAugmentation_naturality f t
    have hp : p ≫ (pointKernelTotalIso f N').hom = (pointKernelTotalIso f M').hom ≫ t :=
      pointKernelTotalIso_naturality f t
    change V.map b ≫ V.map (siteTotalAugmentation f N') ≫ V.map (pointKernelTotalIso f N').hom ≫ (complexChartCounit N).hom =
      (V.map (siteTotalAugmentation f M') ≫ V.map (pointKernelTotalIso f M').hom ≫ (complexChartCounit M).hom) ≫ g
    rw [← Category.assoc, ← V.map_comp, hb, V.map_comp, Category.assoc,
      ← Category.assoc (V.map p), ← V.map_comp, hp, V.map_comp, Category.assoc,
      complexChartCounit_naturality]
    simp only [Category.assoc]

def schemeBarUnitNat : schemeBarAction f ⟶ schemeReducedAction f where
  app M := ((ordinaryModuleSheafification X).mapHomologicalComplex upZ).map
    (coefficientTotalUnit (siteEnvelopeLeft f) (siteEnvelopeRight f) (siteFoldRings f)
      (envelopeLeft_fold f) (envelopeRight_fold f) upZ (siteBarKernel f) (complexChartCoefficient M))
  naturality {M N} g := by
    let V := (ordinaryModuleSheafification X).mapHomologicalComplex upZ
    let t := ((ordinaryChartSections X).mapHomologicalComplex upZ).map g
    exact (V.map_comp _ _).symm.trans ((congrArg (fun a => V.map a)
      (coefficientTotalUnit_naturality (siteEnvelopeLeft f) (siteEnvelopeRight f) (siteFoldRings f)
        (envelopeLeft_fold f) (envelopeRight_fold f) (siteBarKernel f) t)).trans (V.map_comp _ _))

/-- The independent two-legged roof is natural for all cochain maps; the
target is the true sheafified reduced bar, not a prescribed Hodge sum. -/
theorem complexSchemeCharacteristic_naturality {M N : CochainComplex X.Modules ℤ} (g : M ⟶ N) :
    Q.map g ≫ complexSchemeCharacteristic f N = complexSchemeCharacteristic f M ≫ Q.map ((schemeReducedAction f).map g) := by
  let a := schemeAugmentationNat f
  let b := schemeBarUnitNat f
  have he := congrArg (fun k => Q.map k) (a.naturality g)
  have hu := congrArg (fun k => Q.map k) (b.naturality g)
  simp only [Functor.map_comp, Functor.id_map] at he hu
  have (A : CochainComplex X.Modules ℤ) : IsIso (Q.map (a.app A)) := inferInstanceAs
    (IsIso (Q.map (complexSchemeAugmentation f A)))
  change Q.map g ≫ inv (Q.map (a.app N)) ≫ Q.map (b.app N) =
    (inv (Q.map (a.app M)) ≫ Q.map (b.app M)) ≫ Q.map _
  rw [← cancel_epi (Q.map (a.app M)), ← Category.assoc, ← he, Category.assoc,
    IsIso.hom_inv_id_assoc, ← Category.assoc (Q.map (a.app M)), IsIso.hom_inv_id_assoc, hu]
end ComplexCharacteristicNaturality

section ComplexHKRNaturality
open CategoryTheory.Functor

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
end ComplexHKRNaturality

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
