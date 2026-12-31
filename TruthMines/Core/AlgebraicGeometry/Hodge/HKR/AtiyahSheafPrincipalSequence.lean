module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.GeometricPrincipalPartsRepresentation
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Localization

/-! # Exactness of principal parts for arbitrary, possibly nonflat coefficients -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped MonoidalCategory TensorProduct
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
open ZariskiHKR GlobalHKR ZariskiHKR.DenseModuleSite
universe u
variable {X S : Scheme.{u}} (f : X ⟶ S)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev basisFirstJetSequence (M : PresheafOfModulesOfCommRing.{u} (siteRings X)) :=
  (siteCoefficientSequence f M).map (PresheafOfModulesOfCommRing.restrictScalars.{u} (siteEnvelopeLeft f))

/-- After retaining the true left action this sequence is still short exact.
No splitting in left or enveloping modules is asserted. -/
theorem basisFirstJetSequence_shortExact (M : PresheafOfModulesOfCommRing.{u} (siteRings X)) :
    (basisFirstJetSequence f M).ShortExact := by
  let Q := basisFirstJetSequence f M
  have h (U : X.AffineZariskiSiteᵒᵖ) : (Q.map (PresheafOfModules.evaluation _ U)).ShortExact := by
    let F := PresheafOfModules.evaluation ((siteTensorEnvelope f) ⋙ forget₂ CommRingCat RingCat) U
    exact ((siteCoefficientSequence_shortExact f M).map_of_exact F).map_of_exact
      (ModuleCat.restrictScalars ((siteEnvelopeLeft f).app U).hom)
  have hk : IsLimit (KernelFork.ofι Q.f Q.zero) :=
    PresheafOfModules.evaluationJointlyReflectsLimits _ _ (fun U =>
      (isLimitMapConeForkEquiv' (PresheafOfModules.evaluation _ U) Q.zero).symm (h U).fIsKernel)
  have hc : IsColimit (CokernelCofork.ofπ Q.g Q.zero) :=
    PresheafOfModules.evaluationJointlyReflectsColimits _ _ (fun U =>
      (isColimitMapCoconeCoforkEquiv' (PresheafOfModules.evaluation _ U) Q.zero).symm (h U).gIsCokernel)
  exact { exact := Q.exact_of_f_is_kernel hk, mono_f := mono_of_isLimit_fork hk, epi_g := epi_of_isColimit_cofork hc }

/-- Along the scalar multiplication of the diagonal, the left action
restricted from the enveloping ring is just the original action. -/
def foldLeftBasisIso (M : PresheafOfModulesOfCommRing.{u} (siteRings X)) :
    (PresheafOfModulesOfCommRing.restrictScalars (siteEnvelopeLeft f)).obj ((restrictSiteFold f).obj M) ≅ M :=
  PresheafOfModules.isoMk (fun U => ModuleCat.isoMk (Iso.refl _) (fun r => by
    ext m
    letI := siteGroundAlgebra f U.unop
    let r' : affineSectionRing U.unop := r
    have h : ((siteFoldRings f).app U) (((siteEnvelopeLeft f).app U) r') = r' := by
      change Algebra.TensorProduct.lmul' (baseGlobalSections S) (r' ⊗ₜ[baseGlobalSections S] (1 : affineSectionRing U.unop)) = r'
      rw [Algebra.TensorProduct.lmul'_apply_tmul, mul_one]
    exact congrArg (fun a : (siteRings X).obj U => a • (show M.obj U from m)) h.symm))
    (fun {_ _} _ => by rfl)

abbrev sheafFirstJetSequence (E : X.Modules) :=
  (basisFirstJetSequence f ((ordinaryChartSections X).obj E)).map (ordinaryModuleSheafification X)

theorem sheafFirstJetSequence_shortExact (E : X.Modules) : (sheafFirstJetSequence f E).ShortExact :=
  (basisFirstJetSequence_shortExact f _).map_of_exact (ordinaryModuleSheafification X)

def sheafFirstJetQuotientIso (E : X.Modules) : (sheafFirstJetSequence f E).X₃ ≅ E :=
  (ordinaryModuleSheafification X).mapIso (foldLeftBasisIso f _) ≪≫ ordinarySectionCounit E

/-- Tensor products need not commute with sections. The canonical map on
basis tensors is only locally bijective; module sheafification inverts it. -/
def ordinaryTensorSectionsIso (E F : X.Modules) :
    (ordinaryModuleSheafification X).obj (((ordinaryChartSections X).obj E) ⊗ ((ordinaryChartSections X).obj F)) ≅
      sheafTensor X.sheaf E F := by
  let G := Scheme.AffineZariskiSite.toOpensFunctor X
  let J := Scheme.AffineZariskiSite.grothendieckTopology X
  let t := tensorUnitOnBasis (J := J) G X.sheaf E F
  have w := tensorUnitOnBasis_local (J := J) G X.sheaf E F
  have w' : IsIso ((barSiteSheafification X).map t) := by
    change (MorphismProperty.isomorphisms _).inverseImage (barSiteSheafification X) t
    rw [show (MorphismProperty.isomorphisms _).inverseImage (barSiteSheafification X) =
      J.W.inverseImage (PresheafOfModules.toPresheaf ((siteRingSheaf X).obj)) from
        (PresheafOfModules.inverseImage_W_toPresheaf_eq_inverseImage_isomorphisms (𝟙 ((siteRingSheaf X).obj))).symm]
    exact w
  exact (ordinaryModuleEquiv X).functor.mapIso (asIso ((barSiteSheafification X).map t)) ≪≫
    ordinarySectionCounit (sheafTensor X.sheaf E F)

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
