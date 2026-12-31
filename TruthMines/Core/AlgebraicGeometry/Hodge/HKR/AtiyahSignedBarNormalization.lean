module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahBarPowerComparison
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahConnectingCocycle
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ExplicitHKRLocalBar

/-! # Normalizing the affine bar component and its connecting sign
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Abelian
open scoped TensorProduct ChangeOfRings
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
open SignedBar DiagonalDegreeOne ExplicitHKRDetail.KoszulWords
universe u
variable {K : Type u} [Field K] (A : CommAlgCat.{u} K)

/-- Signs relating a nonnegative projective resolution to the cochain
complex obtained by extending it to negative degrees. -/
def jetSign : ℕ → ℤˣ
  | 0 => 1
  | n+1 => ((n : ℤ)+1).negOnePow * jetSign n

/-- The complete sign from the native successive connecting maps. -/
theorem jetSign_closed (n : ℕ) : jetSign n = (-1 : ℤˣ) ^ (n*(n+1)/2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hs : (n+1)*(n+1+1)/2 = n*(n+1)/2+(n+1) := by
      have ht : (n+1)*(n+1+1) = n*(n+1)+2*(n+1) := by ring
      rw [ht]
      omega
    rw [jetSign, ih, hs, pow_add, mul_comm]
    apply congrArg (fun a : ℤˣ => (-1 : ℤˣ) ^ (n*(n+1)/2) * a)
    rw [Int.negOnePow_def, ← Nat.cast_one (R := ℤ), ← Nat.cast_add, zpow_natCast]

section Normalization
variable [CharZero K]

/-- The adjoint of the existing factorial-normalized signed Hochschild
map, independently of jets, tensor words or native extension powers. -/
def normalizedBarForm (n : ℕ) :
    (barComplex A).X n ⟶ symmCoefficient K A (ModuleCat.of A (differentialWordForms A n)) :=
  (ModuleCat.extendRestrictScalarsAdj (envelopeMultiplication A)).homEquiv _ _
    ((scalarBarLevelIso A n).hom ≫ normalizedDifferentialWordEvaluation A n)

set_option backward.isDefEq.respectTransparency false in
theorem barTensorCochain_normalization (n : ℕ) :
    (barTensorCochain A n ≫ (ModuleCat.restrictScalars (multiplication K A)).map
        (ModuleCat.ofHom (tensorToExterior A n))) ≫
      (ModuleCat.restrictScalars (multiplication K A)).map (inverseFactorialForms A n) =
    normalizedBarForm A n := by
  let adj := ModuleCat.extendRestrictScalarsAdj (envelopeMultiplication A)
  rw [barTensorCochain_exterior]
  exact (adj.homEquiv_naturality_right
    ((scalarBarLevelIso A n).hom ≫ rawDifferentialWordEvaluation A n) (inverseFactorialForms A n)).symm.trans
    (congrArg (adj.homEquiv _ _) (Category.assoc _ _ _))

end Normalization

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
