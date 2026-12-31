module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.CoefficientBarResolution
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahSiteYoneda
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.GeometricPrincipalPartsRepresentation
public import Mathlib.Algebra.Homology.DerivedCategory.Basic

/-! # The derived Atiyah–Hochschild characteristic morphism for sheaves

The source is the requested ordinary sheaf itself. The map is the roof
of the two-sided bar augmentation and the diagonal adjunction unit.
The construction does not use the HKR isomorphism, a decomposition into
forms, Serre duality, or a flatness assumption on the sheaf. The target
has not yet been traced. -/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry HomologicalComplex DerivedCategory MonoidalCategory
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
open GlobalHKR ZariskiHKR Atiyah
universe u
variable {X S : Scheme.{u}} (f : X ⟶ S)
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev siteUnreduced coefficient :=
  diagramCoefficientKernel (siteEnvelopeLeft f) (siteEnvelopeRight f) coefficient

/-- The augmented object after the full two-ended action is the original
coefficient. Neither of the endpoints has been substituted into the
unreduced terms. -/
def coefficientAugmentedUnit (M : PresheafOfModulesOfCommRing.{u} (siteRings X)) :
    (siteUnreduced f M).obj (diagramBimoduleAugmented (siteChartDiagram f)).right ≅ M :=
  (siteUnreduced f M).mapIso (siteDiagonalUnit f) ≪≫
    diagramDiagonalKernelIso _ _ _ (envelopeLeft_fold f) (envelopeRight_fold f) M (siteOrderedForms f 0) ≪≫
    leftUnitor M

abbrev coefficientBarComplex (M : PresheafOfModulesOfCommRing.{u} (siteRings X)) :=
  ((siteUnreduced f M).mapHomologicalComplex (.down ℕ)).obj (diagramBarComplex (siteChartDiagram f))

abbrev coefficientHochschildComplex (M : PresheafOfModulesOfCommRing.{u} (siteRings X)) :=
  ((diagramExtension (siteFoldRings f) ⋙ tensorRight M).mapHomologicalComplex (.down ℕ)).obj
    (diagramBarComplex (siteChartDiagram f))

/-- Left leg with the correct coefficient as target. -/
def coefficientBarToSingle (M : PresheafOfModulesOfCommRing.{u} (siteRings X)) :
    coefficientBarComplex f M ⟶ (ChainComplex.single₀ _).obj M :=
  ((siteUnreduced f M).mapHomologicalComplex (.down ℕ)).map (diagramBarEpsilon (siteChartDiagram f)) ≫
    (singleMapHomologicalComplex (siteUnreduced f M) (.down ℕ) 0).hom.app _ ≫
      (ChainComplex.single₀ _).map (coefficientAugmentedUnit f M).hom

instance (M : PresheafOfModulesOfCommRing.{u} (siteRings X)) : QuasiIso (coefficientBarToSingle f M) := by
  let s := (diagramBimoduleAugmented (siteChartDiagram f)).right
  let d := (siteUnreduced f M).mapHomologicalComplex (.down ℕ)
  have : QuasiIso (d.map (diagramBarEpsilon (siteChartDiagram f))) := coefficientBarEpsilon_quasiIso f M
  dsimp only [coefficientBarToSingle]
  infer_instance

abbrev geometricCoefficientBar (M : X.Modules) :=
  ((ordinaryModuleSheafification X).mapHomologicalComplex (.down ℕ)).obj
    (coefficientBarComplex f ((ordinaryChartSections X).obj M))
abbrev geometricCoefficientHochschild (M : X.Modules) :=
  ((ordinaryModuleSheafification X).mapHomologicalComplex (.down ℕ)).obj
    (coefficientHochschildComplex f ((ordinaryChartSections X).obj M))

/-- After sheafification the left leg is still the actual derived
identification with the given sheaf, not with an object having the
same affine sections on a chosen cover. -/
def geometricCoefficientBarIso (M : X.Modules) :
    Q.obj ((geometricCoefficientBar f M).extend ComplexShape.embeddingDownNat) ≅
      (DerivedCategory.singleFunctor X.Modules 0).obj M := by
  let V := ordinaryModuleSheafification X
  let T := (ordinaryChartSections X).obj M
  let g := coefficientBarToSingle f T
  let v := (V.mapHomologicalComplex (.down ℕ)).map g ≫
    (singleMapHomologicalComplex V (.down ℕ) 0).hom.app T ≫
      (ChainComplex.single₀ X.Modules).map (ordinarySectionCounit M).hom
  have : QuasiIso ((V.mapHomologicalComplex (.down ℕ)).map g) :=
    quasiIso_map_of_preservesHomology g V
  have : QuasiIso v := by dsimp only [v]; infer_instance
  let e := ComplexShape.embeddingDownNat
  exact asIso (Q.map (extendMap v e)) ≪≫ Q.mapIso (extendSingleIso e M 0 0 rfl) ≪≫
    (singleFunctorIsoCompQ X.Modules 0).symm.app M

/-- BF §5.1 (6), represented as an actual arrow in the derived category
of the scheme. It is available even before the smooth HKR splitting. -/
def geometricCharacteristic (M : X.Modules) :
    (DerivedCategory.singleFunctor X.Modules 0).obj M ⟶
      Q.obj ((geometricCoefficientHochschild f M).extend ComplexShape.embeddingDownNat) :=
  (geometricCoefficientBarIso f M).inv ≫ Q.map (extendMap
    (((ordinaryModuleSheafification X).mapHomologicalComplex (.down ℕ)).map
      (coefficientBarToHochschild f ((ordinaryChartSections X).obj M))) ComplexShape.embeddingDownNat)

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
