module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahSiteBarLift

/-! # The global bar boundary of the right-tensored diagonal jet

The identity of morphisms already holds in the category of affine-site
module diagrams. Thus a global resolution can be compared to these maps
before passing to a derived category.
-/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct MonoidalCategory ChangeOfRings
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
open ZariskiHKR SignedBar DiagonalDegreeOne ExplicitHKRDetail.KoszulWords
universe u
variable {X S : Scheme.{u}} (f : X ⟶ S)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] rightJetAlgebra rightJetModule rightJetDistrib rightJetSMul
  envelopeJetAlg envelopeJetComm groundJetComm groundEnvelopeJetTower groundRightJetTower

/-- The ordered global differential word, before projecting to alternating forms. -/
def siteBarTensorCochain (n : ℕ) : (diagramBarComplex (siteChartDiagram f)).X n ⟶
    (GlobalHKR.restrictSiteFold f).obj (siteOrderedForms f n) :=
  siteBarJetLift f n ≫ siteCoefficientReduction f (siteOrderedForms f n)

theorem siteBarTensorCochain_unit (U : X.AffineZariskiSite) (n : ℕ) (y : Fin n → affineSectionRing U) :
    (show (siteOrderedForms f n).obj (op U) from (siteBarTensorCochain f n).app (op U)
      (bordered (barChartAlgebra f U) n 1 1 y)) = siteDifferentialWord f U n y := by
  letI := siteGroundAlgebra f U
  let A := barChartAlgebra f U
  let k := baseGlobalSections S
  let M := siteOrderedForms f n
  change (chartReduction f M U) (chartBarJetLift f U n (bordered A n 1 1 y)) = _
  rw [chartBarJetLift_bordered, chartReduction_tmul]
  have h : rightReduction A (Ideal.Quotient.mk _ ((1 : A) ⊗ₜ[k] (1 : A))) = 1 := by
    change (Algebra.TensorProduct.lmul' k (S := A)).kerSquareLift (Ideal.Quotient.mk _ _) = 1
    rw [AlgHom.kerSquareLift_mk, Algebra.TensorProduct.lmul'_apply_tmul, one_mul]
  exact (congrArg (fun r : A => r • (siteDifferentialWord f U n y)) h).trans (one_smul A _)

/-- The right-jet lifting of the boundary of a unit-bordered word,
in the actual chart tensor of the structure-ring diagram. -/
theorem chartBarJetLift_boundary (U : X.AffineZariskiSite) (n : ℕ) (y : Fin (n+1) → affineSectionRing U) :
    letI := siteGroundAlgebra f U
    let A := barChartAlgebra f U
    chartBarJetLift f U n ((barComplex A).d (n+1) n (bordered A (n+1) 1 1 y)) =
      siteJetTmul f (siteOrderedForms f n) U
        (rightConormal A (KaehlerDifferential.D (baseGlobalSections S) A (y 0)))
        (siteDifferentialWord f U n (fun i => y i.succ)) := by
  letI := siteGroundAlgebra f U
  let A := barChartAlgebra f U
  let k := baseGlobalSections S
  let T := ModuleCat.of A (cotangentTensor A n)
  letI : Module A (principalParts k A) := rightJetModule A
  let p := rightConormal A (KaehlerDifferential.D k A (y 0))
  let t := tensorDifferentials A (fun i => y i.succ)
  have ht := siteOrderedFormsIso_inv_differentials f U n (fun i => y i.succ)
  have hj := jetCoefficientFiberIso_inv_tmul A T p (show T from t)
  change ((ModuleCat.extendScalars (rightJetEntry A)).map (siteOrderedFormsIso f U n).inv)
    ((jetCoefficientFiberIso A T).inv (barToJetTensor A n ((barComplex A).d (n+1) n _))) = _
  rw [barToJetTensor_boundary]
  change ((ModuleCat.extendScalars (rightJetEntry A)).map (siteOrderedFormsIso f U n).inv)
    ((jetCoefficientFiberIso A T).inv (p ⊗ₜ[A] t)) = _
  rw [hj, ModuleCat.ExtendScalars.map_tmul]
  exact congrArg (fun z => siteJetTmul f (siteOrderedForms f n) U p z) ht

/-- Connecting-operator identity for a single global bar lift. -/
theorem siteBarJetLift_d (n : ℕ) :
    (diagramBarComplex (siteChartDiagram f)).d (n+1) n ≫ siteBarJetLift f n =
      siteBarTensorCochain f (n+1) ≫ siteCoefficientConormal f (siteOrderedForms f n) := by
  ext U : 1
  let A := barChartAlgebra f U.unop
  let D := diagramBarComplex (siteChartDiagram f)
  have hD : (D.d (n+1) n).app U = (barComplex A).d (n+1) n := by
    have h := (diagramBarEvaluation (siteChartDiagram f) U).hom.comm (n+1) n
    change 𝟙 _ ≫ (barComplex A).d (n+1) n = (D.d (n+1) n).app U ≫ 𝟙 _ at h
    simpa only [Category.id_comp, Category.comp_id] using h.symm
  change (D.d (n+1) n).app U ≫ chartBarJetLift f U.unop n =
    (siteBarTensorCochain f (n+1)).app U ≫ chartConormal f (siteOrderedForms f n) U.unop
  rw [hD]
  apply bar_bordered_ext A (n+1)
  intro y
  letI := siteGroundAlgebra f U.unop
  let t := bordered A (n+1) 1 1 y
  change chartBarJetLift f U.unop n ((barComplex A).d (n+1) n t) =
    chartConormal f (siteOrderedForms f n) U.unop ((siteBarTensorCochain f (n+1)).app U t)
  refine (chartBarJetLift_boundary f U.unop n y).trans ?_
  have h := siteBarTensorCochain_unit f U.unop (n+1) y
  change (show (siteOrderedForms f (n+1)).obj U from (siteBarTensorCochain f (n+1)).app U t) = _ at h
  refine (chartConormal_tmul f (siteOrderedForms f n) U.unop _ _).symm.trans ?_
  exact (congrArg (fun z => chartConormal f (siteOrderedForms f n) U.unop z) h).symm

/-- Global closedness *before* exterior projection or application of Ext. -/
theorem siteBarTensorCochain_closed (n : ℕ) :
    (diagramBarComplex (siteChartDiagram f)).d (n+1) n ≫ siteBarTensorCochain f n = 0 := by
  change _ ≫ siteBarJetLift f n ≫ siteCoefficientReduction f (siteOrderedForms f n) = 0
  have hz : siteCoefficientConormal f (siteOrderedForms f n) ≫
      siteCoefficientReduction f (siteOrderedForms f n) = 0 :=
    (siteCoefficientSequence f (siteOrderedForms f n)).zero
  rw [← Category.assoc, siteBarJetLift_d, Category.assoc, hz, Limits.comp_zero]

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
