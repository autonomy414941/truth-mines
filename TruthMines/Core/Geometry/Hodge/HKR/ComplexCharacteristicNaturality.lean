module

public import TruthMines.Core.Geometry.Hodge.HKR.ComplexAugmentationNaturality

/-! # Actual scheme-level naturality of the unbounded characteristic roof -/
@[expose] public noncomputable section
open CategoryTheory HomologicalComplex DerivedCategory MonoidalCategory AlgebraicGeometry
namespace TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
open GlobalHKR ZariskiHKR Atiyah
universe u
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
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

end TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
