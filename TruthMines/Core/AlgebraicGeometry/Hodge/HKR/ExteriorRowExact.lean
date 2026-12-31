module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ComplexSchemeHKRSplitting
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.SplitHorizontalTotal
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.BundleSheafTrace

/-! # Exterior Row Exact

The zero-horizontal-differential HKR rows are tensor by actual sheaves of exterior forms; the bundle adjunctions give exactness on ordinary sheaf coefficients. -/
@[expose] public noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
open CategoryTheory CategoryTheory.Limits HomologicalComplex MonoidalCategory _root_.AlgebraicGeometry GlobalHKR ZariskiHKR
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section ComplexHodgeRows
open DerivedCategory
attribute [local instance] HasDerivedCategory.standard
variable {X S : Scheme.{u}} (f : X ⟶ S) [Fact (IsField (baseGlobalSections S))]
variable [CharZero (baseGlobalSections S)] [IsAffine S] [Smooth f]

abbrev siteExteriorTensorDouble (N : CochainComplex (PresheafOfModulesOfCommRing.{u} (siteRings X)) ℤ) :=
  (((curriedTensor (PresheafOfModulesOfCommRing.{u} (siteRings X))).mapBifunctorHomologicalComplex upZ upZ).obj
    ((siteExteriorComplex f).extend ComplexShape.embeddingDownNat)).obj N

omit [Fact (IsField (baseGlobalSections S))] [CharZero (baseGlobalSections S)] [IsAffine S] [Smooth f] in
theorem exteriorTensorDouble_horizontal_zero
    (N : CochainComplex (PresheafOfModulesOfCommRing.{u} (siteRings X)) ℤ) (a b : ℤ) :
    (siteExteriorTensorDouble f N).d a b = 0 := by
  have h := ResolvedCap.extend_d_zero (siteExteriorComplex f) ComplexShape.embeddingDownNat (fun _ _ => rfl) a b
  ext j : 1
  change (((siteExteriorComplex f).extend ComplexShape.embeddingDownNat).d a b ▷ N.X j) = 0
  rw [h]
  exact (tensorRight (N.X j)).map_zero _ _

abbrev geometricHodgeRow (M : CochainComplex X.Modules ℤ) (p : ℤ) :=
  ((ordinaryModuleSheafification X).mapHomologicalComplex upZ).obj
    (horizontalRow (siteExteriorTensorDouble f (complexChartCoefficient M)) p)
end ComplexHodgeRows

section ExteriorRowExact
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
end ExteriorRowExact

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
