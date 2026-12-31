module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.DiagramKernelAction
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.DiagramScalarAdjunction
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AffineEnvelopeSheafification
public import Mathlib.Algebra.Homology.Additive

/-! # Kernel origin of the Atiyah–Hochschild action

Following Buchweitz–Flenner, §5.1 (6), the map of coefficient bar
complexes is induced by the adjunction unit of the two-endpoint envelope.
No exterior-power decomposition, inverse HKR, or characteristic class
enters its definition.
-/
@[expose] public noncomputable section
open CategoryTheory Opposite MonoidalCategory AlgebraicGeometry
open scoped TensorProduct ChangeOfRings
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
open GlobalHKR ZariskiHKR
universe u
variable {C : Type u} [Category.{u} C]
variable {R E : Cᵒᵖ ⥤ CommRingCat.{u}} (l r : R ⟶ E) (μ : E ⟶ R)
variable (hl : l ≫ μ = 𝟙 R) (hr : r ≫ μ = 𝟙 R)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Scalar extension to the diagonal, applied to the kernel before
taking homology. This is the independent construction by the adjunction
unit, not the image of the iterated Atiyah classes under inverse HKR. -/
def coefficientDiagonalUnit (M : PresheafOfModulesOfCommRing.{u} R) :
    diagramCoefficientKernel l r M ⟶ diagramExtension μ ⋙ tensorRight M :=
  (Functor.leftUnitor _).inv ≫
    Functor.whiskerRight (diagramExtensionAdjunction μ).unit _ ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft _ (diagramDiagonalKernelNatIso l r μ hl hr M).hom

variable {X S : Scheme.{u}} (f : X ⟶ S)

theorem envelopeLeft_fold : siteEnvelopeLeft f ≫ siteFoldRings f = 𝟙 (siteRings X) := by
  ext U a
  let := siteGroundAlgebra f U.unop
  let x : affineSectionRing U.unop := a
  change Algebra.TensorProduct.lmul' (baseGlobalSections S)
    (x ⊗ₜ[baseGlobalSections S] (1 : affineSectionRing U.unop)) = x
  rw [Algebra.TensorProduct.lmul'_apply_tmul, mul_one]

theorem envelopeRight_fold : siteEnvelopeRight f ≫ siteFoldRings f = 𝟙 (siteRings X) := by
  ext U a
  let := siteGroundAlgebra f U.unop
  let x : affineSectionRing U.unop := a
  change Algebra.TensorProduct.lmul' (baseGlobalSections S)
    ((1 : affineSectionRing U.unop) ⊗ₜ[baseGlobalSections S] x) = x
  rw [Algebra.TensorProduct.lmul'_apply_tmul, one_mul]

/-- Map from the coefficient bimodule bar to the coefficient Hochschild
complex on the affine Zariski site. It is defined for every coefficient
and is independent of any smoothness or characteristic-zero argument. -/
def coefficientBarToHochschild (M : PresheafOfModulesOfCommRing.{u} (siteRings X)) :=
  ((coefficientDiagonalUnit (siteEnvelopeLeft f) (siteEnvelopeRight f) (siteFoldRings f)
      (envelopeLeft_fold f) (envelopeRight_fold f) M).mapHomologicalComplex (ComplexShape.down ℕ)).app
    (diagramBarComplex (siteChartDiagram f))

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
