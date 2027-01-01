module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.KernelImageRoof
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahCharacterComparison
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.BundleTraceNormalization

/-! # Hochschild characteristic and its components on the scheme itself

The one geometric roof used before HKR is the sheafification of the
basis roof: both its augmentation and kernel unit commute as morphisms
in the derived category of all module sheaves. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry MonoidalCategory
open HomologicalComplex DerivedCategory
open scoped MonoidalCategory
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
open GlobalHKR ZariskiHKR Atiyah
universe u
variable {X S : Scheme.{u}} (f : X ⟶ S) (M : X.Modules)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard

abbrev chartM := (ordinaryChartSections X).obj M
abbrev sheafificationOrigin :
    (ordinaryModuleSheafification X).mapDerivedCategory.obj
        ((DerivedCategory.singleFunctor _ 0).obj (chartM M)) ≅
      (DerivedCategory.singleFunctor _ 0).obj M :=
  ((ordinaryModuleSheafification X).mapDerivedCategorySingleFunctor 0).app _ ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso (ordinarySectionCounit M)

private theorem schemeBarIso_formula :
    (geometricCoefficientBarIso f M).hom =
      Q.map (extendedAugmentation (geometricCoefficientBar f M)
        (mappedAugmentation (ordinaryModuleSheafification X) (coefficientBarToSingle f (chartM M)))) ≫
        (DerivedCategory.singleFunctor _ 0).map (ordinarySectionCounit M).hom := by
  let V := ordinaryModuleSheafification X
  let B := geometricCoefficientBar f M
  let ε := mappedAugmentation V (coefficientBarToSingle f (chartM M))
  let g := (ordinarySectionCounit M).hom
  change (Q.map (extendMap (ε ≫ (ChainComplex.single₀ _).map g) ComplexShape.embeddingDownNat) ≫
    Q.map (extendSingleIso _ M 0 0 rfl).hom) ≫ 𝟙 _ = _
  rw [Category.comp_id, ← Q.map_comp]
  change Q.map (extendedAugmentation B (ε ≫ (ChainComplex.single₀ _).map g)) =
    Q.map (extendedAugmentation B ε) ≫ Q.map ((CochainComplex.singleFunctor _ 0).map g)
  rw [extendedAugmentation_postcomp, Q.map_comp]

/-- The full kernel unit agrees globally, prior to any choice of degree
or any trace. Thus the subsequent formula is a computation on the
scheme and not a family of independent coordinate equalities. -/
theorem geometricCharacteristic_comparison :
    (ordinaryModuleSheafification X).mapDerivedCategory.map (basisCharacteristic f (chartM M)) ≫
      (derivedImageExtendedIso (ordinaryModuleSheafification X) (coefficientHochschildComplex f (chartM M))).hom =
      (sheafificationOrigin M).hom ≫ geometricCharacteristic f M := by
  let V := ordinaryModuleSheafification X
  let D := V.mapDerivedCategory
  let B := coefficientBarComplex f (chartM M)
  let W := coefficientHochschildComplex f (chartM M)
  let ε := coefficientBarToSingle f (chartM M)
  let u := coefficientBarToHochschild f (chartM M)
  let a := Q.map (extendedAugmentation B ε)
  let j := (V.mapDerivedCategorySingleFunctor 0).app (chartM M)
  let b := geometricCoefficientBarIso f M
  let i := derivedImageExtendedIso V B
  have h : D.map a ≫ (sheafificationOrigin M).hom = i.hom ≫ b.hom := by
    change D.map a ≫ j.hom ≫ _ = _ ≫ _
    rw [← Category.assoc]
    have h₁ : D.map a ≫ j.hom = i.hom ≫ Q.map (extendedAugmentation _ (mappedAugmentation V ε)) :=
      derivedImageExtended_augmentation V B ε
    have h₂ : b.hom = Q.map (extendedAugmentation _ (mappedAugmentation V ε)) ≫
      (DerivedCategory.singleFunctor _ 0).map (ordinarySectionCounit M).hom := schemeBarIso_formula f M
    rw [h₁, h₂, Category.assoc]
    rfl
  change D.map (inv a ≫ Q.map (extendMap u ComplexShape.embeddingDownNat)) ≫
    (derivedImageExtendedIso V W).hom = (sheafificationOrigin M).hom ≫ b.inv ≫ _
  rw [← cancel_epi (D.map a), ← Category.assoc (D.map a) (D.map _),
    ← D.map_comp, IsIso.hom_inv_id_assoc,
    ← Category.assoc (D.map a) (sheafificationOrigin M).hom, h, Category.assoc, Iso.hom_inv_id_assoc]
  exact derivedImageExtended_naturality V u

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
