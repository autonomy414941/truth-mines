module

public import TruthMines.Core.Geometry.Hodge.HKR.BundleSheafTrace
public import TruthMines.Core.Geometry.Hodge.HKR.ComplexHodgeRows

/-! # Exactness of the genuine sheaf coefficient in each Hodge row

Taking affine sections is not an exact functor on arbitrary sheaves. The
composite which first takes sections, tensors with exterior forms and
then sheafifies nevertheless is exact: it is naturally tensor by a
bundle, which has both adjoints. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory HomologicalComplex
namespace TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
open GlobalHKR ZariskiHKR
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X S : Scheme.{u}}

abbrev sectionTensorAction (P : PresheafOfModulesOfCommRing.{u} (siteRings X)) : X.Modules ⥤ X.Modules :=
  ordinaryChartSections X ⋙ tensorLeft P ⋙ ordinaryModuleSheafification X

section Bundle
variable (P : basisModuleSheaf X)
  (h : ∀ ⦃U V : X.AffineZariskiSiteᵒᵖ⦄ (e : U ⟶ V), IsIso (comparison (basisSections P) e))
  [∀ U, Module.Finite ((siteCommRingSheaf X).obj.obj U) ((basisSections P).obj U)]
  [∀ U, Module.Projective ((siteCommRingSheaf X).obj.obj U) ((basisSections P).obj U)]

def sectionBundleActionIso : sectionTensorAction (basisSections P) ≅
    (ordinaryModuleEquiv X).inverse ⋙ bundleTensor P h ⋙ (ordinaryModuleEquiv X).functor :=
  NatIso.ofComponents (fun M => ordinaryAlreadySheafIso ((bundleTensor P h).obj
      ((ordinaryModuleEquiv X).inverse.obj M))) (fun e =>
    ordinaryAlreadySheafIso_naturality ((bundleTensor P h).map ((ordinaryModuleEquiv X).inverse.map e)))

include h in
theorem sectionTensor_preservesFiniteLimits : PreservesFiniteLimits (sectionTensorAction (basisSections P)) := by
  let := (bundleReverseAdj P h).isRightAdjoint
  exact preservesFiniteLimits_of_natIso (sectionBundleActionIso P h).symm

include h in
theorem sectionTensor_preservesFiniteColimits : PreservesFiniteColimits (sectionTensorAction (basisSections P)) := by
  let := (bundleForwardAdj P h).isLeftAdjoint
  exact preservesFiniteColimits_of_natIso (sectionBundleActionIso P h).symm

end Bundle

variable (f : X ⟶ S) [IsAffine S] [Smooth f]
abbrev ordinaryExteriorAction (q : ℕ) := sectionTensorAction (siteFormsPresheaf f q)

instance (q : ℕ) : PreservesFiniteLimits (ordinaryExteriorAction f q) :=
  @sectionTensor_preservesFiniteLimits X (formsZariskiSheaf f q) (fun {_ _} g => formsCompareIso f q g)
    (fun U => (siteFormsFiniteProjective f U.unop q).1) (fun U => (siteFormsFiniteProjective f U.unop q).2)

instance (q : ℕ) : PreservesFiniteColimits (ordinaryExteriorAction f q) :=
  @sectionTensor_preservesFiniteColimits X (formsZariskiSheaf f q) (fun {_ _} g => formsCompareIso f q g)
    (fun U => (siteFormsFiniteProjective f U.unop q).1) (fun U => (siteFormsFiniteProjective f U.unop q).2)

/-- The value of the exact row functor is the ordinary scheme tensor
with the sheaf of Kähler exterior forms, not a proxy of sections. -/
def ordinaryExteriorActionValue (q : ℕ) (M : X.Modules) :
    (ordinaryExteriorAction f q).obj M ≅ ordinaryTensor X (ordinaryForms f q) M := by
  let P := formsZariskiSheaf f q
  let h := fun {U V : X.AffineZariskiSiteᵒᵖ} (e : U ⟶ V) => formsCompareIso f q e
  letI (U : X.AffineZariskiSiteᵒᵖ) : Module.Finite ((siteCommRingSheaf X).obj.obj U) ((basisSections P).obj U) := (siteFormsFiniteProjective f U.unop q).1
  letI (U : X.AffineZariskiSiteᵒᵖ) : Module.Projective ((siteCommRingSheaf X).obj.obj U) ((basisSections P).obj U) := (siteFormsFiniteProjective f U.unop q).2
  exact (sectionBundleActionIso P (fun {_ _} e => h e)).app M ≪≫ bundleTensorPresentation P (fun {_ _} e => h e) M

end TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
