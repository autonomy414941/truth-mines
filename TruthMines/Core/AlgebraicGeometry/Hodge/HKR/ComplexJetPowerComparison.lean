module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.SchemeJetTransgression

/-! # The native principal-parts power for arbitrary unbounded coefficients

Compute the iterated connecting morphisms starting at the genuine
diagonal augmentation. The closed global bar word computes *every*
degree in the ordinary derived category. No termwise descent of an
equality of local Ext classes is used. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicGeometry DerivedCategory
open CochainComplex.HomComplex
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
open GlobalHKR ZariskiHKR Atiyah
universe u
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X S : Scheme.{u}} (f : X ⟶ S) (M : CochainComplex X.Modules ℤ)

abbrev wordClass (n : ℕ) : ShiftedHom (Q.obj ((ordinaryUnreducedDouble f M).total upZ))
    (Q.obj (actedJetSequence f M n).X₃) (n : ℤ) :=
  ShiftedHom.map (Cocycle.equivHomShift.symm
    (rowCocycle (n : ℤ) (actedWord f M n) (actedWord_closed f M n))) Q

abbrev diagonalZeroMap : (ordinaryUnreducedDouble f M).X (-(0 : ℤ)) ⟶ (actedJetSequence f M 0).X₃ :=
  (actedEnvelopeKernel f M).map ((barRowIso f 0).hom ≫ (diagramBarEpsilon (siteChartDiagram f)).f 0 ≫
    (siteDiagonalUnit f).hom)

variable [Fact (IsField (baseGlobalSections S))]

theorem diagonalZeroMap_eq : diagonalZeroMap f M = actedWord f M 0 := by
  unfold diagonalZeroMap
  rw [siteTensorZero_is_augmentation]

/-- The zeroth unit uses the two-ended geometric augmentation; the
successor uses only actual short exact principal-parts sequences. -/
def complexOrderedJetPower : (n : ℕ) → ShiftedHom (Q.obj ((ordinaryUnreducedDouble f M).total upZ))
    (Q.obj (actedJetSequence f M n).X₃) (n : ℤ)
  | 0 => ShiftedHom.map (Cocycle.equivHomShift.symm (rowCocycle 0 (diagonalZeroMap f M)
      (by rw [diagonalZeroMap_eq]; exact actedWord_closed f M 0))) Q
  | n+1 => ShiftedHom.comp (complexOrderedJetPower n) (triangleOfSESδ (actedJetSequence_exact f M n)) (by omega)

theorem complexOrderedJetPower_eq_word (n : ℕ) :
    complexOrderedJetPower f M n = ((jetSign n : ℤˣ) : ℤ) • wordClass f M n := by
  induction n with
  | zero =>
    simp only [complexOrderedJetPower, jetSign, Units.val_one, one_smul, diagonalZeroMap_eq]
    rfl
  | succ n ih =>
    rw [complexOrderedJetPower, ih, ShiftedHom.smul_comp]
    have h := ordinaryWord_transgression f M n
    change (wordClass f M n).comp _ _ =
      ShiftedHom.map (Cocycle.equivHomShift.symm ((((n : ℤ)+1).negOnePow : ℤ) •
        rowCocycle ((n : ℤ)+1) (actedWord f M (n+1)) (actedWord_closed f M (n+1)))) Q at h
    rw [Cocycle.equivHomShift_symm_smul, ShiftedHom.map_smul] at h
    rw [h, smul_smul]
    change _ • wordClass f M (n+1) = _ • wordClass f M (n+1)
    rw [jetSign, Units.val_mul, mul_comm]

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
