module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahSheafPrincipalSequence
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.GeometricAtiyahAmbientKernel

/-! # The standard first-principal-parts sequence on the source scheme
This is the left-module extension for an arbitrary source module, not the
always-split sequence in right modules. The cotangent term is the ordinary
sheaf tensor, even when the coefficient is not flat or quasi-coherent.
-/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct MonoidalCategory
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
open ZariskiHKR GlobalHKR ZariskiHKR.DenseModuleSite
universe u
variable {X S : Scheme.{u}} (f : X ⟶ S) [IsAffine S] [Smooth f]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def basisOneFormIso (U : X.AffineZariskiSite) :
    siteForms f 1 U ≅ (siteDifferentials f).obj (op U) := by
  letI := siteGroundAlgebra f U
  exact (exteriorPower.oneEquiv (affineSectionRing U) Ω[affineSectionRing U⁄baseGlobalSections S]).toModuleIso

def basisDifferentialSections :
    siteDifferentials f ≅ (ordinaryChartSections X).obj (ordinaryForms f 1) := by
  let e : (formsZariskiSheaf f 1).val ≅ siteDifferentials f :=
    PresheafOfModules.isoMk (fun U => basisOneFormIso f U.unop)
      (fun {_ _} g => chartOneForm_natural f g.unop)
  exact e.symm ≪≫ (SheafOfModules.forget (siteRingSheaf X)).mapIso ((ordinaryModuleEquiv X).unitIso.app (formsZariskiSheaf f 1))

def sheafFirstJetKernelIso (E : X.Modules) :
    (sheafFirstJetSequence f E).X₁ ≅ ordinaryTensor X (ordinaryForms f 1) E :=
  (ordinaryModuleSheafification X).mapIso (foldLeftBasisIso f _ ≪≫
    MonoidalCategory.tensorIso (C := PresheafOfModulesOfCommRing.{u} (siteRings X))
      (basisDifferentialSections f) (Iso.refl ((ordinaryChartSections X).obj E))) ≪≫
    ordinaryTensorSectionsIso (ordinaryForms f 1) E

/-- The natural conormal morphism in the standard cotangent coordinates. -/
def sheafPrincipalInclusion (E : X.Modules) :
    ordinaryTensor X (ordinaryForms f 1) E ⟶ (sheafPrincipalParts f).obj E :=
  (sheafFirstJetKernelIso f E).inv ≫ (sheafFirstJetSequence f E).f

/-- Reduction of the first neighborhood is the quotient arrow. -/
def sheafPrincipalReduction (E : X.Modules) : (sheafPrincipalParts f).obj E ⟶ E :=
  (sheafFirstJetSequence f E).g ≫ (sheafFirstJetQuotientIso f E).hom

def ordinaryPrincipalSequence (E : X.Modules) : ShortComplex X.Modules :=
  ShortComplex.mk (sheafPrincipalInclusion f E) (sheafPrincipalReduction f E) (by
    let T := sheafFirstJetSequence f E
    change (_ ≫ T.f) ≫ T.g ≫ _ = 0
    simp only [Category.assoc, T.zero_assoc, zero_comp, comp_zero])

def ordinaryPrincipalSequenceIso (E : X.Modules) :
    sheafFirstJetSequence f E ≅ ordinaryPrincipalSequence f E :=
  ShortComplex.isoMk (sheafFirstJetKernelIso f E) (Iso.refl _) (sheafFirstJetQuotientIso f E)
    (by change _ ≫ _ ≫ _ = _ ≫ 𝟙 _; simp)
    (by change 𝟙 _ ≫ sheafPrincipalReduction f E = sheafPrincipalReduction f E
        exact Category.id_comp _)

/-- The principal-parts sequence 0→Ω¹⊗E→P¹(E)→E→0 is short exact with
the left action, without assuming that the coefficient sheaf is flat. -/
theorem ordinaryPrincipalSequence_shortExact (E : X.Modules) :
    (ordinaryPrincipalSequence f E).ShortExact :=
  (ShortComplex.shortExact_iff_of_iso (ordinaryPrincipalSequenceIso f E)).mp (sheafFirstJetSequence_shortExact f E)

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
