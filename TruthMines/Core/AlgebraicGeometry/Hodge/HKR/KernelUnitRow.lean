module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.UnboundedCharacteristicComponents

/-! # Zeroth row of the two-ended augmented bar

The geometric characteristic uses the original coefficient, not an
unspecified invertible endomorphism of it.  This file computes its
augmentation on every horizontal summand of the unbounded total. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicGeometry DerivedCategory MonoidalCategory
open CochainComplex.HomComplex
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
open GlobalHKR ZariskiHKR Atiyah
universe u
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X S : Scheme.{u}} (f : X ⟶ S)

theorem kernelEpsilon_degreeZero :
    (siteBarKernelEpsilon f).f 0 ≫ (pointKernelSingleIso f).hom.f 0 ≫
        (singleObjXSelf upZ 0 (diagramBimoduleAugmented (siteChartDiagram f)).right).hom =
      (barRowIso f 0).hom ≫ (diagramBarEpsilon (siteChartDiagram f)).f 0 := by
  let e := ComplexShape.embeddingDownNat
  rw [HomologicalComplex.extendMap_f _ e (show e.f 0 = (0 : ℤ) from rfl),
    extendSingleIso_hom_f e _ 0 0 (by rfl)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

variable (M : CochainComplex (PresheafOfModulesOfCommRing.{u} (siteRings X)) ℤ)

theorem pointKernelTotal_zero (q : ℤ) :
    (rawPointDouble f M).ιTotal upZ 0 q q (zeroPlusDegree q) ≫ (pointKernelTotalIso f M).hom.f q =
      (zeroKernelCoeffUnit f).hom.app (M.X q) := by
  let z := zeroRowTotalIso (rawPointDouble f M) (pointRowOnly f M)
  change z.hom.f q ≫ z.inv.f q ≫ _ = _
  rw [← Category.assoc, ← HomologicalComplex.comp_f, z.hom_inv_id, HomologicalComplex.id_f, Category.id_comp]
  rfl

theorem pointKernelTotal_other (p q i : ℤ) (hp : p ≠ 0)
    (h : ComplexShape.π upZ upZ upZ (p,q) = i) :
    (rawPointDouble f M).ιTotal upZ p q i h ≫ (pointKernelTotalIso f M).hom.f i = 0 :=
  (pointRowOnly f M p hp q).eq_of_src _ _

abbrev rawSourceAugmentation := siteTotalAugmentation f M ≫ (pointKernelTotalIso f M).hom

theorem rawAugmentation_zero (q : ℤ) :
    (rawKernelDouble f M).ιTotal upZ 0 q q (zeroPlusDegree q) ≫ (rawSourceAugmentation f M).f q =
      (siteUnreduced f (M.X q)).map ((barRowIso f 0).hom ≫ (diagramBarEpsilon (siteChartDiagram f)).f 0) ≫
        (coefficientAugmentedUnit f (M.X q)).hom := by
  change _ ≫ (HomologicalComplex₂.total.map _ upZ).f q ≫ (pointKernelTotalIso f M).hom.f q = _
  rw [HomologicalComplex₂.ιTotal_map_assoc, pointKernelTotal_zero]
  let V := siteUnreduced f (M.X q)
  change V.map ((siteBarKernelEpsilon f).f 0) ≫
      V.map ((pointKernelSingleIso f).hom.f 0 ≫ (singleObjXSelf upZ 0 _).hom) ≫
      (coefficientAugmentedUnit f (M.X q)).hom = _
  rw [← V.map_comp_assoc, kernelEpsilon_degreeZero]

theorem rawAugmentation_other (p q i : ℤ) (hp : p ≠ 0)
    (h : ComplexShape.π upZ upZ upZ (p,q) = i) :
    (rawKernelDouble f M).ιTotal upZ p q i h ≫ (rawSourceAugmentation f M).f i = 0 := by
  change _ ≫ (HomologicalComplex₂.total.map _ upZ).f i ≫ (pointKernelTotalIso f M).hom.f i = _
  rw [HomologicalComplex₂.ιTotal_map_assoc, pointKernelTotal_other f M p q i hp h, comp_zero]

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
