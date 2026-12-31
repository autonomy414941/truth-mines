module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.CoproductJetTransgression
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.DerivedJetAtiyah
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.CoefficientJetPower

/-! # All-order jet transgression on the actual ordinary scheme

Use the two endpoints of the genuine diagonal bar, not a formal
variable standing for the Atiyah class. Right-derive neither the
coefficient nor its section functor by fiat: the coefficient may be
any unbounded complex, and exactness of the acted-on jet sequence is
checked on its actual terms before exact sheafification. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits HomologicalComplex AlgebraicGeometry DerivedCategory
open CochainComplex.HomComplex
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
open GlobalHKR ZariskiHKR Atiyah
universe u
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X S : Scheme.{u}} (f : X ⟶ S) (M : CochainComplex X.Modules ℤ)

def actedEnvelopeKernel : PresheafOfModulesOfCommRing.{u} (siteTensorEnvelope f) ⥤ CochainComplex X.Modules ℤ where
  obj A := ((ordinaryModuleSheafification X).mapHomologicalComplex upZ).obj
    ((((coefficientActionBifunctor (siteEnvelopeLeft f) (siteEnvelopeRight f)).flip.obj A).mapHomologicalComplex upZ).obj
      (complexChartCoefficient M))
  map g := ((ordinaryModuleSheafification X).mapHomologicalComplex upZ).map
    ((((coefficientActionBifunctor (siteEnvelopeLeft f) (siteEnvelopeRight f)).flip.map g).mapHomologicalComplex upZ).app
      (complexChartCoefficient M))
  map_id A := by
    ext i : 1
    let F := siteUnreduced f ((complexChartCoefficient M).X i) ⋙ ordinaryModuleSheafification X
    exact F.map_id A
  map_comp g h := by
    ext i : 1
    let F := siteUnreduced f ((complexChartCoefficient M).X i) ⋙ ordinaryModuleSheafification X
    exact F.map_comp g h

instance : (actedEnvelopeKernel f M).PreservesZeroMorphisms where
  map_zero A B := by
    ext i : 1
    let F := siteUnreduced f ((complexChartCoefficient M).X i) ⋙ ordinaryModuleSheafification X
    exact F.map_zero A B

abbrev ordinaryUnreducedDouble : HomologicalComplex₂ X.Modules upZ upZ :=
  ((actedEnvelopeKernel f M).mapHomologicalComplex upZ).obj (siteBarKernel f)

abbrev actedJetSequence (n : ℕ) :=
  (siteCoefficientSequence f (siteOrderedForms f n)).map (actedEnvelopeKernel f M)

theorem actedJetSequence_exact (n : ℕ) : (actedJetSequence f M n).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro i
  exact (actJets_shortExact f (siteOrderedForms f n) ((complexChartCoefficient M).X i)).map_of_exact
    (ordinaryModuleSheafification X)

abbrev barRowIso (n : ℕ) : (siteBarKernel f).X (-(n : ℤ)) ≅
    (diagramBarComplex (siteChartDiagram f)).X n :=
  (diagramBarComplex (siteChartDiagram f)).extendXIso ComplexShape.embeddingDownNat rfl

theorem barRow_d (n : ℕ) :
    (siteBarKernel f).d (-(n+1 : ℕ)) (-(n : ℤ)) ≫ (barRowIso f n).hom =
      (barRowIso f (n+1)).hom ≫ (diagramBarComplex (siteChartDiagram f)).d (n+1) n := by
  let B := diagramBarComplex (siteChartDiagram f)
  let e := ComplexShape.embeddingDownNat
  let hi : e.f (n+1) = -(↑(n+1) : ℤ) := rfl
  let hj : e.f n = -(n : ℤ) := rfl
  exact (congrArg (· ≫ (barRowIso f n).hom) (B.extend_d_eq e hi hj)).trans
    (by simp [B,e,barRowIso])

abbrev actedWord (n : ℕ) : (ordinaryUnreducedDouble f M).X (-(n : ℤ)) ⟶ (actedJetSequence f M n).X₃ :=
  (actedEnvelopeKernel f M).map ((barRowIso f n).hom ≫ siteBarTensorCochain f n)

abbrev actedLift (n : ℕ) : (ordinaryUnreducedDouble f M).X (-(n : ℤ)) ⟶ (actedJetSequence f M n).X₂ :=
  (actedEnvelopeKernel f M).map ((barRowIso f n).hom ≫ siteBarJetLift f n)

theorem actedWord_closed (n : ℕ) :
    (ordinaryUnreducedDouble f M).d (-(n+1 : ℕ)) (-(n : ℤ)) ≫ actedWord f M n = 0 := by
  let B := diagramBarComplex (siteChartDiagram f)
  let F := actedEnvelopeKernel f M
  change F.map _ ≫ F.map _ = _
  rw [← F.map_comp, ← Category.assoc, barRow_d, Category.assoc, siteBarTensorCochain_closed,
    Limits.comp_zero, Functor.map_zero]

theorem actedLift_reduces (n : ℕ) : actedLift f M n ≫ (actedJetSequence f M n).g = actedWord f M n := by
  change (actedEnvelopeKernel f M).map _ ≫ (actedEnvelopeKernel f M).map _ = _
  rw [← Functor.map_comp, Category.assoc]
  rfl

theorem actedLift_d (n : ℕ) :
    (ordinaryUnreducedDouble f M).d (-(n+1 : ℕ)) (-(n : ℤ)) ≫ actedLift f M n =
      actedWord f M (n+1) ≫ (actedJetSequence f M n).f := by
  let B := diagramBarComplex (siteChartDiagram f)
  let F := actedEnvelopeKernel f M
  change F.map _ ≫ F.map _ = F.map _ ≫ F.map _
  rw [← F.map_comp, ← F.map_comp, ← Category.assoc, barRow_d, Category.assoc, siteBarJetLift_d,
    Category.assoc]
  rfl

/-- Connecting with the geometric sequence, for every degree and every
ordinary sheaf complex, equals the next explicit global bar word. -/
theorem ordinaryWord_transgression (n : ℕ) :
    ShiftedHom.comp (ShiftedHom.map (Cocycle.equivHomShift.symm
        (rowCocycle (n : ℤ) (actedWord f M n) (actedWord_closed f M n))) Q)
        (triangleOfSESδ (actedJetSequence_exact f M n)) (show 1+(n : ℤ)=(n : ℤ)+1 by omega) =
      ShiftedHom.map (Cocycle.equivHomShift.symm (((n : ℤ)+1).negOnePow •
        rowCocycle ((n : ℤ)+1) (actedWord f M (n+1)) (actedWord_closed f M (n+1)))) Q :=
  rowCocycle_connect (actedJetSequence_exact f M n) _ _ _ _
    (actedWord_closed f M n) (actedWord_closed f M (n+1)) (actedLift_reduces f M n) (actedLift_d f M n)

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
