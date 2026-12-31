module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahHochschildAction
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahSiteExterior

/-! # HKR components of the independent coefficient characteristic map

The left side of the comparison starts with the unit of the enveloping
scalar-extension adjunction. The right side starts with the iterated
jet cocycles before the factorial-normalized exterior projection.
-/
@[expose] public noncomputable section
open CategoryTheory MonoidalCategory AlgebraicGeometry
open scoped TensorProduct
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
open GlobalHKR ZariskiHKR Atiyah
universe u
variable {C : Type u} [Category.{u} C]
variable {R E : Cᵒᵖ ⥤ CommRingCat.{u}} (l r : R ⟶ E) (μ : E ⟶ R)
variable (hl : l ≫ μ = 𝟙 R) (hr : r ≫ μ = 𝟙 R)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Postcomposing the independent unit construction is acting on the
adjoint of the requested component. The identity holds before taking
homology and for arbitrary coefficients and arbitrary kernel terms. -/
theorem coefficientDiagonalUnit_component (M : PresheafOfModulesOfCommRing.{u} R)
    (P : PresheafOfModulesOfCommRing.{u} E) (N : PresheafOfModulesOfCommRing.{u} R)
    (h : (diagramExtension μ).obj P ⟶ N) :
    (coefficientDiagonalUnit l r μ hl hr M).app P ≫ (tensorRight M).map h =
      (diagramCoefficientKernel l r M).map ((diagramExtensionAdjunction μ).homEquiv P N h) ≫
        (diagramDiagonalKernelNatIso l r μ hl hr M).hom.app N := by
  let K := diagramCoefficientKernel l r M
  let I := diagramDiagonalKernelNatIso l r μ hl hr M
  rw [Adjunction.homEquiv_unit, Functor.map_comp, Category.assoc]
  have hn := I.hom.naturality h
  change ((𝟙 _ ≫ K.map ((diagramExtensionAdjunction μ).unit.app P) ≫ 𝟙 _ ≫
      I.hom.app ((diagramExtension μ).obj P)) ≫ (tensorRight M).map h) = _
  simp only [Category.id_comp, Category.assoc]
  exact congrArg (fun z => K.map ((diagramExtensionAdjunction μ).unit.app P) ≫ z) hn.symm

variable {X S : Scheme.{u}} (f : X ⟶ S)
variable [Fact (IsField (baseGlobalSections S))] [CharZero (baseGlobalSections S)]

/-- In every degree, applying signed HKR to the coefficient Hochschild
action gives the exterior projection of the actual ordered jet cocycle.
Neither side is defined by transporting the other across HKR. -/
theorem coefficientHochschild_jet_component (M : PresheafOfModulesOfCommRing.{u} (siteRings X))
    (n : ℕ) :
    (coefficientBarToHochschild f M).f n ≫
      (tensorRight M).map ((siteScalarBarDegreeIso f n).hom ≫ siteSignedComparisonLevel f n) =
    (diagramCoefficientKernel (siteEnvelopeLeft f) (siteEnvelopeRight f) M).map
      (siteBarTensorCochain f n ≫ (restrictSiteFold f).map
        (siteExteriorProjection f n ≫ siteInverseFactorial f n)) ≫
      (diagramDiagonalKernelNatIso _ _ _ (envelopeLeft_fold f) (envelopeRight_fold f) M).hom.app
        (siteFormsPresheaf f n) := by
  rw [siteTensor_normalization]
  exact coefficientDiagonalUnit_component _ _ _ _ _ M _ _ _

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
