module

public import TruthMines.Core.Geometry.Hodge.HKR.ComplexJetNaturality
public import TruthMines.Core.Geometry.Hodge.HKR.ExteriorRowExact
public import TruthMines.Core.Geometry.Hodge.HKR.GeometricFirstPrincipalSequence
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-! # Independent derived Atiyah transformation in ordinary cotangent coordinates

The boundary of the principal-parts sequence gives a map from each
object of the derived category to its actual tensor with the first
exterior differential sheaf, shifted by one. This is not defined in
terms of the decomposition of Hochschild chains. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits HomologicalComplex DerivedCategory AlgebraicGeometry MonoidalCategory
namespace TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
open GlobalHKR ZariskiHKR Atiyah
universe u
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X S : Scheme.{u}} (f : X ⟶ S) [IsAffine S] [Smooth f]

instance ordinaryExteriorAction_additive (q : ℕ) : (ordinaryExteriorAction f q).Additive :=
  (ordinaryExteriorAction f q).additive_of_preserves_binary_products

def ordinaryCotangentIdentification : sectionTensorAction (siteDifferentials f) ≅ ordinaryExteriorAction f 1 := by
  let E := ordinaryModuleEquiv X
  let P := formsZariskiSheaf f 1
  let i : siteDifferentials f ≅ siteFormsPresheaf f 1 :=
    basisDifferentialSections f ≪≫ ((SheafOfModules.forget (siteRingSheaf X)).mapIso (E.unitIso.app P)).symm
  exact isoWhiskerLeft (ordinaryChartSections X) (isoWhiskerRight ((curriedTensor _).mapIso i) (ordinaryModuleSheafification X))

def cochainCotangentBoundary :
    Q ⟶ (sectionTensorAction (siteDifferentials f)).mapHomologicalComplex upZ ⋙ Q ⋙ shiftFunctor _ (1 : ℤ) where
  app := sheafComplexAtiyah f
  naturality _ _ g := (sheafComplexAtiyah_naturality f g).symm

def cochainAtiyahWithForms : Q ⟶ ((ordinaryExteriorAction f 1).mapHomologicalComplex upZ ⋙ Q) ⋙ shiftFunctor _ (1 : ℤ) :=
  cochainCotangentBoundary f ≫
    whiskerRight ((ordinaryCotangentIdentification f).hom.mapHomologicalComplex upZ) (Q ⋙ shiftFunctor _ (1 : ℤ))

/-- The genuine functorial Atiyah class, with target computed by the
exact tensor functor on ordinary sheaves. -/
def derivedJetAtiyah : 𝟭 (DerivedCategory X.Modules) ⟶ (ordinaryExteriorAction f 1).mapDerivedCategory ⋙ shiftFunctor _ (1 : ℤ) :=
  Localization.liftNatTrans Q (HomologicalComplex.quasiIso X.Modules upZ) Q _ (𝟭 _) _ (cochainAtiyahWithForms f)

end TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
