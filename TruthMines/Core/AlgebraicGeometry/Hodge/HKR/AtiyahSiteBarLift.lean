module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahSiteSequence
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahSiteTensors

/-! # A coherent lift of the signed bar resolution to actual right jet tensors -/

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

/-- The word of universal differentials as a section of the actual tensor presheaf. -/
def siteDifferentialWord (U : X.AffineZariskiSite) (n : ℕ)
    (y : Fin n → affineSectionRing U) : (siteOrderedForms f n).obj (op U) :=
  letI := siteGroundAlgebra f U
  siteOrderedWord f U n (fun i => KaehlerDifferential.D (baseGlobalSections S) (affineSectionRing U) (y i))

theorem siteDifferentialWord_res {U V : X.AffineZariskiSite} (g : V ⟶ U)
    (n : ℕ) (y : Fin n → affineSectionRing U) :
    (siteOrderedForms f n).map g.op (siteDifferentialWord f U n y) =
      siteDifferentialWord f V n (fun i => (barChartHom f g).hom (y i)) := by
  unfold siteDifferentialWord
  rw [siteOrderedWord_res]
  congr 1
  funext i
  exact PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'_map_d
    (siteGroundNat f) g.op (y i)

theorem jetCoefficientFiberIso_inv_tmul {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)
    (T : ModuleCat.{u} A) (q : principalParts k A) (t : T) :
    (jetCoefficientFiberIso A T).inv (q ⊗ₜ[A] t) = q ⊗ₜ[A,rightJetEntry A] t := by
  apply (jetCoefficientFiberIso A T).toLinearEquiv.injective
  change (jetCoefficientFiberIso A T).toLinearEquiv ((jetCoefficientFiberIso A T).toLinearEquiv.symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem siteOrderedFormsIso_inv_differentials (U : X.AffineZariskiSite) (n : ℕ)
    (y : Fin n → affineSectionRing U) :
    (siteOrderedFormsIso f U n).inv (tensorDifferentials (barChartAlgebra f U) y) =
      siteDifferentialWord f U n y := by
  apply (siteOrderedFormsIso f U n).toLinearEquiv.injective
  change (siteOrderedFormsIso f U n).toLinearEquiv ((siteOrderedFormsIso f U n).toLinearEquiv.symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  exact (siteOrderedFormsIso_word f U n _).symm

/-- Change coefficient from the chart tensor-power model to the monoidal
presheaf model *inside* the native second-endpoint tensor extension. -/
def chartBarJetLift (U : X.AffineZariskiSite) (n : ℕ) :
    (barComplex (barChartAlgebra f U)).X n ⟶
      ((siteJetCoefficient f).obj (siteOrderedForms f n)).obj (op U) := by
  letI := siteGroundAlgebra f U
  let A := barChartAlgebra f U
  let T := ModuleCat.of A (cotangentTensor A n)
  let E := ModuleCat.extendScalars (rightJetEntry A)
  let q : envelopeAlg A →+* principalParts (baseGlobalSections S) A := Ideal.Quotient.mk _
  exact barToJetTensor A n ≫ (jetCoefficientFiberIso A T).inv ≫
    (ModuleCat.restrictScalars q).map (E.map (siteOrderedFormsIso f U n).inv)

/-- On the generating words both endpoints act through the genuine jet;
the ordered derivative lives in the actual presheaf tensor. -/
theorem chartBarJetLift_bordered (U : X.AffineZariskiSite) (n : ℕ)
    (l r : affineSectionRing U) (y : Fin n → affineSectionRing U) :
    letI := siteGroundAlgebra f U
    chartBarJetLift f U n (bordered (barChartAlgebra f U) n l r y) =
      siteJetTmul f (siteOrderedForms f n) U (Ideal.Quotient.mk _ (l ⊗ₜ[baseGlobalSections S] r))
        (siteDifferentialWord f U n y) := by
  letI := siteGroundAlgebra f U
  let A := barChartAlgebra f U
  let T := ModuleCat.of A (cotangentTensor A n)
  let q : principalParts (baseGlobalSections S) A := Ideal.Quotient.mk _ (l ⊗ₜ[baseGlobalSections S] r)
  let t := tensorDifferentials A y
  let z := siteDifferentialWord f U n y
  have ht : (siteOrderedFormsIso f U n).inv t = z := siteOrderedFormsIso_inv_differentials f U n y
  have hj := jetCoefficientFiberIso_inv_tmul A T q (show T from t)
  change ((ModuleCat.extendScalars (rightJetEntry A)).map (siteOrderedFormsIso f U n).inv)
    ((jetCoefficientFiberIso A T).inv (barToJetTensor A n (bordered A n l r y))) = _
  have hj' : (jetCoefficientFiberIso A T).inv (jetTensorWord A l r y) =
      q ⊗ₜ[A,rightJetEntry A] (show T from t) := hj
  rw [barToJetTensor_bordered, hj', ModuleCat.ExtendScalars.map_tmul]
  exact congrArg (fun z => siteJetTmul f (siteOrderedForms f n) U q z) ht

/-- The two-sided bar word restricts including the two outside factors. -/
theorem siteBar_bordered_res {U V : X.AffineZariskiSite} (g : V ⟶ U) (n : ℕ)
    (l r : affineSectionRing U) (y : Fin n → affineSectionRing U) :
    ((diagramBarComplex (siteChartDiagram f)).X n).map g.op
      (bordered (barChartAlgebra f U) n l r y) =
      bordered (barChartAlgebra f V) n ((barChartHom f g).hom l) ((barChartHom f g).hom r)
        (fun i => (barChartHom f g).hom (y i)) := by
  let A := barChartAlgebra f U
  let B := barChartAlgebra f V
  let e := barChartHom f g
  refine (barSlot_word e n (padded A n l r y)).trans ?_
  apply congrArg (barWord B n)
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [padded, Fin.snoc_last]; rfl
  · simp only [padded, Fin.snoc_castSucc]
    refine Fin.cases ?_ (fun t => ?_) j <;> simp only [Fin.cons_zero, Fin.cons_succ] <;> rfl

/-- Global morphism in every degree out of the whole signed bar resolution. -/
def siteBarJetLift (n : ℕ) : (diagramBarComplex (siteChartDiagram f)).X n ⟶
    (siteJetCoefficient f).obj (siteOrderedForms f n) :=
  PresheafOfModulesOfCommRing.homMk (fun U => chartBarJetLift f U.unop n) (by
    intro U V g
    let A := barChartAlgebra f U.unop
    let B := barChartAlgebra f V.unop
    let e := barChartHom f g.unop
    letI := siteGroundAlgebra f U.unop
    letI := siteGroundAlgebra f V.unop
    apply bar_bordered_ext A n
    intro y
    let M := siteOrderedForms f n
    change chartBarJetLift f V.unop n ((((diagramBarComplex (siteChartDiagram f)).X n).map g)
      (bordered A n 1 1 y)) = (((siteJetCoefficient f).obj M).map g)
        (chartBarJetLift f U.unop n (bordered A n 1 1 y))
    rw [show (((diagramBarComplex (siteChartDiagram f)).X n).map g) (bordered A n 1 1 y) =
      bordered B n (e.hom 1) (e.hom 1) (fun i => e.hom (y i)) from siteBar_bordered_res f g.unop ..]
    rw [chartBarJetLift_bordered, chartBarJetLift_bordered]
    refine Eq.trans ?_ (siteJetTmul_res f M g.unop _ _).symm
    congr 1
    exact (siteDifferentialWord_res f g.unop n y).symm)

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
