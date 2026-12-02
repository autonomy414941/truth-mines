import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel

/-!
# Generalized Commutator Pencil Equivalence, Trace Duality, and Row-Completion Reduction

This module defines the generalized commutator `A * X * Y - B * Y * X` on `M_n(F)` and establishes
the three structural reductions for the `A ≠ B` case:

1. **Right-ideal sum characterization** (`mem_rightIdealSum_iff`):
   `Z ∈ A * M_n(F) + B * M_n(F)` if and only if every column of `Z` lies in
   `colSpace A ⊔ colSpace B`.
2. **Strict pencil equivalence & trace duality** (`adjoint_injective_of_strict_equiv`,
   `surjective_genCommLinearMap_of_adjoint_injective`):
   surjectivity of `Y ↦ A * X * Y - B * Y * X` is implied by injectivity of its trace-adjoint
   `V ↦ V * A * X - X * V * B`, and both properties are invariant under strict pencil equivalence
   `(A, B) ↦ (P * A * Q, P * B * Q)` with `P, Q ∈ GL_n(F)`.
3. **Row-completion reduction** (`exists_row_completed_pencil_of_ne`):
   for any `A ≠ B`, left-multiplying by an invertible matrix `P` and completing the zero bottom
   rows of `P * A` yields a pencil `(Ã, B̃)` with `Ã ≠ B̃` and `colSpace Ã ⊔ colSpace B̃ = ⊤` such
   that any `X` making `Y ↦ Ã * X * Y - B̃ * Y * X` surjective on `M_n(F)` automatically makes
   `Y ↦ A * X * Y - B * Y * X` map onto `A * M_n(F) + B * M_n(F)`.
-/

set_option autoImplicit false

namespace MatrixGeneralizedCommutator

open scoped BigOperators Matrix

/-- The generalized commutator `A * X * Y - B * Y * X` on `n × n` matrices over `F`. -/
def generalizedCommutator {F : Type*} [Field F] {n : ℕ}
    (leftCoeff rightCoeff xMat yMat : Matrix (Fin n) (Fin n) F) : Matrix (Fin n) (Fin n) F :=
  leftCoeff * xMat * yMat - rightCoeff * yMat * xMat

/-- The image `{ A * X * Y - B * Y * X | X, Y ∈ M_n(F) }` of the generalized commutator. -/
def generalizedCommutatorImage {F : Type*} [Field F] {n : ℕ}
    (leftCoeff rightCoeff : Matrix (Fin n) (Fin n) F) : Set (Matrix (Fin n) (Fin n) F) :=
  { target | ∃ xMat yMat, generalizedCommutator leftCoeff rightCoeff xMat yMat = target }

/-- The column space of an `n × n` matrix, defined as the range of left multiplication on `F^n`. -/
def colSpace {F : Type*} [Field F] {n : ℕ}
    (mat : Matrix (Fin n) (Fin n) F) : Submodule F (Fin n → F) :=
  LinearMap.range (Matrix.mulVecLin mat)

/-- The `F`-subspace `A * M_n(F) + B * M_n(F)`, described via column membership in
`colSpace A ⊔ colSpace B`. -/
def rightIdealSum {F : Type*} [Field F] {n : ℕ}
    (leftCoeff rightCoeff : Matrix (Fin n) (Fin n) F) : Submodule F (Matrix (Fin n) (Fin n) F) where
  carrier := { target | ∀ col : Fin n, target.col col ∈ colSpace leftCoeff ⊔ colSpace rightCoeff }
  add_mem' := by
    intro leftMat rightMat hLeft hRight col
    exact Submodule.add_mem _ (hLeft col) (hRight col)
  zero_mem' := by
    intro col
    exact Submodule.zero_mem (colSpace leftCoeff ⊔ colSpace rightCoeff)
  smul_mem' := by
    intro scalar mat hMat col
    exact Submodule.smul_mem _ scalar (hMat col)

/-- Linear map `Y ↦ A * X * Y - B * Y * X` for fixed `A, B, X`. -/
def genCommLinearMap {F : Type*} [Field F] {n : ℕ}
    (leftCoeff rightCoeff xMat : Matrix (Fin n) (Fin n) F) :
    Matrix (Fin n) (Fin n) F →ₗ[F] Matrix (Fin n) (Fin n) F where
  toFun yMat := generalizedCommutator leftCoeff rightCoeff xMat yMat
  map_add' leftY rightY := by
    simp only [generalizedCommutator, mul_add, add_mul]
    abel
  map_smul' scalar yMat := by
    simp only [generalizedCommutator, RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, smul_sub]

lemma mul_nonsing_inv_of_isUnit {F : Type*} [Field F] {n : ℕ}
    {mat : Matrix (Fin n) (Fin n) F} (hUnit : IsUnit mat) :
    mat * mat⁻¹ = 1 :=
  Matrix.mul_nonsing_inv mat ((Matrix.isUnit_iff_isUnit_det mat).mp hUnit)

lemma nonsing_inv_mul_of_isUnit {F : Type*} [Field F] {n : ℕ}
    {mat : Matrix (Fin n) (Fin n) F} (hUnit : IsUnit mat) :
    mat⁻¹ * mat = 1 :=
  Matrix.nonsing_inv_mul mat ((Matrix.isUnit_iff_isUnit_det mat).mp hUnit)

lemma isUnit_nonsing_inv_of_isUnit {F : Type*} [Field F] {n : ℕ}
    {mat : Matrix (Fin n) (Fin n) F} (hUnit : IsUnit mat) :
    IsUnit mat⁻¹ := by
  rw [isUnit_iff_exists]
  exact ⟨mat, nonsing_inv_mul_of_isUnit hUnit, mul_nonsing_inv_of_isUnit hUnit⟩

lemma mul_left_cancel_of_isUnit {F : Type*} [Field F] {n : ℕ}
    {unitMat leftMat rightMat : Matrix (Fin n) (Fin n) F}
    (hUnit : IsUnit unitMat) (hEq : unitMat * leftMat = unitMat * rightMat) :
    leftMat = rightMat := by
  have hInv := congrArg (unitMat⁻¹ * ·) hEq
  simpa [← Matrix.mul_assoc, nonsing_inv_mul_of_isUnit hUnit] using hInv

lemma mul_right_cancel_of_isUnit {F : Type*} [Field F] {n : ℕ}
    {unitMat leftMat rightMat : Matrix (Fin n) (Fin n) F}
    (hUnit : IsUnit unitMat) (hEq : leftMat * unitMat = rightMat * unitMat) :
    leftMat = rightMat := by
  have hInv := congrArg (· * unitMat⁻¹) hEq
  simpa [Matrix.mul_assoc, mul_nonsing_inv_of_isUnit hUnit] using hInv

lemma isUnit_of_mulVec_injective {F : Type*} [Field F] {n : ℕ}
    {mat : Matrix (Fin n) (Fin n) F} (hInj : ∀ vec : Fin n → F, mat *ᵥ vec = 0 → vec = 0) :
    IsUnit mat := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hDetZero
  rcases Matrix.exists_mulVec_eq_zero_iff.mpr hDetZero with ⟨vec, hVecNe, hVecZero⟩
  exact hVecNe (hInj vec hVecZero)

lemma mulVec_eq_zero_of_isUnit {F : Type*} [Field F] {n : ℕ}
    {mat : Matrix (Fin n) (Fin n) F} (hUnit : IsUnit mat) {vec : Fin n → F}
    (hZero : mat *ᵥ vec = 0) : vec = 0 := by
  have hInv := congrArg (mat⁻¹ *ᵥ ·) hZero
  simpa [Matrix.mulVec_mulVec, nonsing_inv_mul_of_isUnit hUnit] using hInv

lemma col_mul_eq_mulVec_col {F : Type*} [Semiring F] {n : ℕ}
    (leftMat rightMat : Matrix (Fin n) (Fin n) F) (col : Fin n) :
    (leftMat * rightMat).col col = leftMat *ᵥ rightMat.col col := by
  ext row
  simp [Matrix.col_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- Membership in `rightIdealSum A B` is equivalent to being of the form `A * X + B * Y`. -/
theorem mem_rightIdealSum_iff {F : Type*} [Field F] {n : ℕ}
    (leftCoeff rightCoeff target : Matrix (Fin n) (Fin n) F) :
    target ∈ rightIdealSum leftCoeff rightCoeff ↔
      ∃ xMat yMat : Matrix (Fin n) (Fin n) F, leftCoeff * xMat + rightCoeff * yMat = target := by
  constructor
  · intro hMem
    have hCols : ∀ col : Fin n,
        ∃ uVec vVec : Fin n → F, leftCoeff *ᵥ uVec + rightCoeff *ᵥ vVec = target.col col := by
      intro col
      rcases Submodule.mem_sup.mp (hMem col) with ⟨leftVec, hLeft, rightVec, hRight, hAdd⟩
      rcases hLeft with ⟨uVec, rfl⟩
      rcases hRight with ⟨vVec, rfl⟩
      exact ⟨uVec, vVec, hAdd⟩
    choose uCol vCol hColEq using hCols
    let xMat : Matrix (Fin n) (Fin n) F := Matrix.of fun row col => uCol col row
    let yMat : Matrix (Fin n) (Fin n) F := Matrix.of fun row col => vCol col row
    refine ⟨xMat, yMat, ?_⟩
    ext row col
    have hAtCol := congrFun (hColEq col) row
    have hXCol : xMat.col col = uCol col := rfl
    have hYCol : yMat.col col = vCol col := rfl
    calc
      (leftCoeff * xMat + rightCoeff * yMat) row col
          = (leftCoeff * xMat).col col row + (rightCoeff * yMat).col col row := rfl
      _ = (leftCoeff *ᵥ uCol col + rightCoeff *ᵥ vCol col) row := by
          rw [col_mul_eq_mulVec_col, col_mul_eq_mulVec_col, hXCol, hYCol]
          rfl
      _ = target row col := hAtCol
  · rintro ⟨xMat, yMat, rfl⟩ col
    change (leftCoeff * xMat).col col + (rightCoeff * yMat).col col ∈
      colSpace leftCoeff ⊔ colSpace rightCoeff
    rw [col_mul_eq_mulVec_col, col_mul_eq_mulVec_col]
    exact Submodule.add_mem_sup ⟨xMat.col col, rfl⟩ ⟨yMat.col col, rfl⟩

/-- Every generalized commutator `A * X * Y - B * Y * X` lies in `A * M_n(F) + B * M_n(F)`. -/
theorem generalizedCommutatorImage_subset_rightIdealSum {F : Type*} [Field F] {n : ℕ}
    (leftCoeff rightCoeff : Matrix (Fin n) (Fin n) F) :
    generalizedCommutatorImage leftCoeff rightCoeff ⊆
      (rightIdealSum leftCoeff rightCoeff : Set (Matrix (Fin n) (Fin n) F)) := by
  rintro target ⟨xMat, yMat, rfl⟩
  rw [SetLike.mem_coe, mem_rightIdealSum_iff]
  refine ⟨xMat * yMat, -(yMat * xMat), ?_⟩
  simp only [generalizedCommutator, Matrix.mul_assoc, mul_neg, sub_eq_add_neg]

/-- Strict pencil equivalence preserves generalized commutators. -/
lemma generalizedCommutator_strict_equiv {F : Type*} [Field F] {n : ℕ}
    {rowUnit colUnit : Matrix (Fin n) (Fin n) F} (hCol : IsUnit colUnit)
    (leftCoeff rightCoeff xMat yMat : Matrix (Fin n) (Fin n) F) :
    generalizedCommutator (rowUnit * leftCoeff * colUnit) (rowUnit * rightCoeff * colUnit)
        (colUnit⁻¹ * xMat * colUnit) (colUnit⁻¹ * yMat * colUnit) =
      rowUnit * generalizedCommutator leftCoeff rightCoeff xMat yMat * colUnit := by
  have hMulInv : colUnit * colUnit⁻¹ = 1 := mul_nonsing_inv_of_isUnit hCol
  simp only [generalizedCommutator, mul_sub, sub_mul, Matrix.mul_assoc]
  have hTermLeft :
      rowUnit * (leftCoeff * (colUnit * (colUnit⁻¹ * (xMat * (colUnit * (colUnit⁻¹ * (yMat * colUnit))))))) =
        rowUnit * (leftCoeff * (xMat * (yMat * colUnit))) := by
    rw [← Matrix.mul_assoc colUnit colUnit⁻¹, hMulInv, Matrix.one_mul]
    rw [← Matrix.mul_assoc colUnit colUnit⁻¹, hMulInv, Matrix.one_mul]
  have hTermRight :
      rowUnit * (rightCoeff * (colUnit * (colUnit⁻¹ * (yMat * (colUnit * (colUnit⁻¹ * (xMat * colUnit))))))) =
        rowUnit * (rightCoeff * (yMat * (xMat * colUnit))) := by
    rw [← Matrix.mul_assoc colUnit colUnit⁻¹, hMulInv, Matrix.one_mul]
    rw [← Matrix.mul_assoc colUnit colUnit⁻¹, hMulInv, Matrix.one_mul]
  rw [hTermLeft, hTermRight]

/-- Adjoint injectivity transfers back across strict pencil equivalence `(A, B) ↦ (P*A*Q, P*B*Q)`. -/
lemma adjoint_injective_of_strict_equiv {F : Type*} [Field F] {n : ℕ}
    {rowUnit colUnit leftCoeff rightCoeff equivX : Matrix (Fin n) (Fin n) F}
    (hRow : IsUnit rowUnit) (hCol : IsUnit colUnit) (hEquivX : IsUnit equivX)
    (hAdj : ∀ dualMat : Matrix (Fin n) (Fin n) F,
      dualMat * (rowUnit * leftCoeff * colUnit) * equivX =
        equivX * dualMat * (rowUnit * rightCoeff * colUnit) → dualMat = 0) :
    ∃ xMat : Matrix (Fin n) (Fin n) F,
      IsUnit xMat ∧
      ∀ dualMat : Matrix (Fin n) (Fin n) F,
        dualMat * leftCoeff * xMat = xMat * dualMat * rightCoeff → dualMat = 0 := by
  let xMat : Matrix (Fin n) (Fin n) F := colUnit * equivX * colUnit⁻¹
  have hXUnit : IsUnit xMat := (hCol.mul hEquivX).mul (isUnit_nonsing_inv_of_isUnit hCol)
  refine ⟨xMat, hXUnit, ?_⟩
  intro dualMat hEq
  let conjDual : Matrix (Fin n) (Fin n) F := colUnit⁻¹ * dualMat * rowUnit⁻¹
  have hConjEq :
      conjDual * (rowUnit * leftCoeff * colUnit) * equivX =
        equivX * conjDual * (rowUnit * rightCoeff * colUnit) := by
    have hLeft :
        conjDual * (rowUnit * leftCoeff * colUnit) * equivX =
          colUnit⁻¹ * (dualMat * leftCoeff * xMat) * colUnit := by
      simp only [conjDual, xMat, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc rowUnit⁻¹ rowUnit, nonsing_inv_mul_of_isUnit hRow, Matrix.one_mul]
      rw [nonsing_inv_mul_of_isUnit hCol, Matrix.mul_one]
    have hRight :
        equivX * conjDual * (rowUnit * rightCoeff * colUnit) =
          colUnit⁻¹ * (xMat * dualMat * rightCoeff) * colUnit := by
      simp only [conjDual, xMat, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc colUnit⁻¹ colUnit, nonsing_inv_mul_of_isUnit hCol, Matrix.one_mul]
      rw [← Matrix.mul_assoc rowUnit⁻¹ rowUnit, nonsing_inv_mul_of_isUnit hRow, Matrix.one_mul]
    rw [hLeft, hRight, hEq]
  have hConjZero : conjDual = 0 := hAdj conjDual hConjEq
  have hStep : dualMat * rowUnit⁻¹ = 0 := by
    have hMul := congrArg (colUnit * ·) hConjZero
    simpa [conjDual, Matrix.mul_assoc, ← Matrix.mul_assoc colUnit colUnit⁻¹,
      mul_nonsing_inv_of_isUnit hCol] using hMul
  have hFinal := congrArg (· * rowUnit) hStep
  simpa [Matrix.mul_assoc, nonsing_inv_mul_of_isUnit hRow] using hFinal

/-- Trace duality: if the trace-adjoint `V ↦ V * A * X - X * V * B` is injective, then
`Y ↦ A * X * Y - B * Y * X` is surjective onto `M_n(F)`. -/
theorem surjective_genCommLinearMap_of_adjoint_injective {F : Type*} [Field F] {n : ℕ}
    {leftCoeff rightCoeff xMat : Matrix (Fin n) (Fin n) F}
    (hAdj : ∀ dualMat : Matrix (Fin n) (Fin n) F,
      dualMat * leftCoeff * xMat = xMat * dualMat * rightCoeff → dualMat = 0) :
    Function.Surjective (genCommLinearMap leftCoeff rightCoeff xMat) := by
  classical
  rw [← LinearMap.range_eq_top]
  by_contra hNotTop
  let imgSub : Submodule F (Matrix (Fin n) (Fin n) F) :=
    LinearMap.range (genCommLinearMap leftCoeff rightCoeff xMat)
  have hExistsOutside : ∃ outMat : Matrix (Fin n) (Fin n) F, outMat ∉ imgSub := by
    by_contra hAll
    push Not at hAll
    apply hNotTop
    rw [eq_top_iff]
    intro mat _
    exact hAll mat
  rcases hExistsOutside with ⟨outMat, hOutNotMem⟩
  let quotBasis := Module.Basis.ofVectorSpace F (Matrix (Fin n) (Fin n) F ⧸ imgSub)
  have hQuotNe : imgSub.mkQ outMat ≠ 0 := by
    intro hZero
    exact hOutNotMem ((Submodule.Quotient.mk_eq_zero imgSub).mp hZero)
  have hReprNe : quotBasis.repr (imgSub.mkQ outMat) ≠ 0 := by
    intro hZero
    exact hQuotNe (quotBasis.repr.injective (by simpa using hZero))
  have hExistsCoord : ∃ coordIdx, quotBasis.repr (imgSub.mkQ outMat) coordIdx ≠ 0 := by
    by_contra hAll
    push Not at hAll
    exact hReprNe (Finsupp.ext hAll)
  rcases hExistsCoord with ⟨coordIdx, hCoordNe⟩
  let func : Matrix (Fin n) (Fin n) F →ₗ[F] F :=
    (quotBasis.coord coordIdx).comp imgSub.mkQ
  have hFuncOut : func outMat ≠ 0 := hCoordNe
  have hFuncZeroOnRange : ∀ yMat : Matrix (Fin n) (Fin n) F,
      func (genCommLinearMap leftCoeff rightCoeff xMat yMat) = 0 := by
    intro yMat
    have hMem : genCommLinearMap leftCoeff rightCoeff xMat yMat ∈ imgSub := ⟨yMat, rfl⟩
    simp [func, (Submodule.Quotient.mk_eq_zero imgSub).mpr hMem]
  let dualMat : Matrix (Fin n) (Fin n) F :=
    Matrix.of fun row col => func (Matrix.single col row (1 : F))
  have hDualRepr : ∀ mat : Matrix (Fin n) (Fin n) F, (dualMat * mat).trace = func mat := by
    intro mat
    have hExpand : mat = ∑ row : Fin n, ∑ col : Fin n, mat row col • Matrix.single row col (1 : F) := by
      ext rowIdx colIdx
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single]
      rw [Finset.sum_eq_single rowIdx]
      · rw [Finset.sum_eq_single colIdx]
        · simp
        · intro col _ hNe
          simp [hNe]
        · intro hMem
          exact absurd (Finset.mem_univ _) hMem
      · intro row _ hNe
        apply Finset.sum_eq_zero
        intro col _
        simp [hNe]
      · intro hMem
        exact absurd (Finset.mem_univ _) hMem
    calc
      (dualMat * mat).trace
          = ∑ col : Fin n, ∑ row : Fin n, dualMat col row * mat row col := by
            simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      _ = ∑ row : Fin n, ∑ col : Fin n, mat row col * func (Matrix.single row col (1 : F)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun row _ => Finset.sum_congr rfl fun col _ => ?_
            simp [dualMat, mul_comm]
      _ = func (∑ row : Fin n, ∑ col : Fin n, mat row col • Matrix.single row col (1 : F)) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun row _ => ?_
            rw [map_sum]
            refine Finset.sum_congr rfl fun col _ => ?_
            rw [map_smul, smul_eq_mul]
      _ = func mat := by rw [← hExpand]
  have hDualNe : dualMat ≠ 0 := by
    intro hZero
    apply hFuncOut
    rw [← hDualRepr outMat, hZero, Matrix.zero_mul, Matrix.trace_zero]
  have hTraceOrth : ∀ yMat : Matrix (Fin n) (Fin n) F,
      ((dualMat * leftCoeff * xMat - xMat * dualMat * rightCoeff) * yMat).trace = 0 := by
    intro yMat
    have hZero := hFuncZeroOnRange yMat
    rw [← hDualRepr] at hZero
    change (dualMat * (leftCoeff * xMat * yMat - rightCoeff * yMat * xMat)).trace = 0 at hZero
    have hCycle : (dualMat * (rightCoeff * (yMat * xMat))).trace =
        (xMat * (dualMat * (rightCoeff * yMat))).trace := by
      have hComm := Matrix.trace_mul_comm (dualMat * rightCoeff * yMat) xMat
      simpa [Matrix.mul_assoc] using hComm
    rw [sub_mul, Matrix.trace_sub]
    rw [mul_sub, Matrix.trace_sub] at hZero
    simp only [Matrix.mul_assoc] at hZero ⊢
    rw [hCycle] at hZero
    exact hZero
  have hAdjointEq : dualMat * leftCoeff * xMat = xMat * dualMat * rightCoeff := by
    rw [← sub_eq_zero]
    ext row col
    have hEntry := hTraceOrth (Matrix.single col row (1 : F))
    have hTraceSingle :
        ((dualMat * leftCoeff * xMat - xMat * dualMat * rightCoeff) *
          Matrix.single col row (1 : F)).trace =
          (dualMat * leftCoeff * xMat - xMat * dualMat * rightCoeff) row col := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single]
      rw [Finset.sum_eq_single row]
      · rw [Finset.sum_eq_single col]
        · simp
        · intro idx _ hNe
          simp [hNe.symm]
        · intro hMem
          exact absurd (Finset.mem_univ _) hMem
      · intro idx _ hNe
        apply Finset.sum_eq_zero
        intro mid _
        simp [hNe.symm]
      · intro hMem
        exact absurd (Finset.mem_univ _) hMem
    rw [hTraceSingle] at hEntry
    exact hEntry
  exact hDualNe (hAdj dualMat hAdjointEq)

lemma finrank_add_eq_of_isCompl {F : Type*} [Field F] {n : ℕ}
    {leftSub rightSub : Submodule F (Fin n → F)} (hCompl : IsCompl leftSub rightSub) :
    Module.finrank F leftSub + Module.finrank F rightSub = n := by
  have hAdd := Submodule.finrank_sup_add_finrank_inf_eq leftSub rightSub
  rw [hCompl.sup_eq_top, hCompl.inf_eq_bot, finrank_top, finrank_bot, add_zero,
    Module.finrank_fin_fun] at hAdd
  exact hAdd.symm

/-- Helper: concatenate bases of two complementary subspaces of `Fin n → F` into a basis of
`Fin n → F` indexed by `Fin n`, placing the first subspace in indices `< dimLeft`. -/
lemma exists_basis_of_isCompl {F : Type*} [Field F] {n : ℕ}
    {leftSub rightSub : Submodule F (Fin n → F)} (hCompl : IsCompl leftSub rightSub) :
    ∃ basis : Module.Basis (Fin n) F (Fin n → F),
      (∀ idx : Fin n, idx.val < Module.finrank F leftSub → basis idx ∈ leftSub) ∧
      (∀ idx : Fin n, Module.finrank F leftSub ≤ idx.val → basis idx ∈ rightSub) := by
  classical
  let leftDim := Module.finrank F leftSub
  let rightDim := Module.finrank F rightSub
  have hDimSum : leftDim + rightDim = n := finrank_add_eq_of_isCompl hCompl
  let leftBasis := Module.finBasis F leftSub
  let rightBasis := Module.finBasis F rightSub
  let sumEquiv : (Fin leftDim ⊕ Fin rightDim) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr hDimSum)
  let rawVec : Fin leftDim ⊕ Fin rightDim → (Fin n → F)
    | Sum.inl idx => (leftBasis idx : Fin n → F)
    | Sum.inr idx => (rightBasis idx : Fin n → F)
  have hLinIndep : LinearIndependent F rawVec := by
    rw [Fintype.linearIndependent_iff]
    intro coeffs hSum
    rw [Fintype.sum_sum_type] at hSum
    have hLeftMem : (∑ idx : Fin leftDim, coeffs (Sum.inl idx) • (leftBasis idx : Fin n → F)) ∈ leftSub :=
      Submodule.sum_mem _ fun idx _ => Submodule.smul_mem _ _ (leftBasis idx).2
    have hRightMem : (∑ idx : Fin rightDim, coeffs (Sum.inr idx) • (rightBasis idx : Fin n → F)) ∈ rightSub :=
      Submodule.sum_mem _ fun idx _ => Submodule.smul_mem _ _ (rightBasis idx).2
    have hLeftZero :
        (∑ idx : Fin leftDim, coeffs (Sum.inl idx) • (leftBasis idx : Fin n → F)) = 0 := by
      have hNegEq :
          (∑ idx : Fin leftDim, coeffs (Sum.inl idx) • (leftBasis idx : Fin n → F)) =
            -(∑ idx : Fin rightDim, coeffs (Sum.inr idx) • (rightBasis idx : Fin n → F)) :=
        eq_neg_of_add_eq_zero_left hSum
      have hInInf :
          (∑ idx : Fin leftDim, coeffs (Sum.inl idx) • (leftBasis idx : Fin n → F)) ∈
            leftSub ⊓ rightSub :=
        ⟨hLeftMem, hNegEq ▸ Submodule.neg_mem _ hRightMem⟩
      rw [hCompl.inf_eq_bot] at hInInf
      exact hInInf
    have hRightZero :
        (∑ idx : Fin rightDim, coeffs (Sum.inr idx) • (rightBasis idx : Fin n → F)) = 0 := by
      rw [hLeftZero, zero_add] at hSum
      exact hSum
    have hLeftCoeffs : ∀ idx : Fin leftDim, coeffs (Sum.inl idx) = 0 := by
      have hSubZero : (∑ idx : Fin leftDim, coeffs (Sum.inl idx) • leftBasis idx) = 0 := by
        apply Subtype.ext
        simpa [AddSubmonoidClass.coe_finsetSum] using hLeftZero
      exact (Fintype.linearIndependent_iff.mp leftBasis.linearIndependent) _ hSubZero
    have hRightCoeffs : ∀ idx : Fin rightDim, coeffs (Sum.inr idx) = 0 := by
      have hSubZero : (∑ idx : Fin rightDim, coeffs (Sum.inr idx) • rightBasis idx) = 0 := by
        apply Subtype.ext
        simpa [AddSubmonoidClass.coe_finsetSum] using hRightZero
      exact (Fintype.linearIndependent_iff.mp rightBasis.linearIndependent) _ hSubZero
    intro idx
    cases idx with
    | inl leftIdx => exact hLeftCoeffs leftIdx
    | inr rightIdx => exact hRightCoeffs rightIdx
  have hSpan : ⊤ ≤ Submodule.span F (Set.range rawVec) := by
    rw [← hCompl.sup_eq_top]
    refine sup_le ?_ ?_
    · intro vec hVec
      have hExp := (leftBasis.sum_repr ⟨vec, hVec⟩).symm
      have hCoe := congrArg Subtype.val hExp
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at hCoe
      rw [hCoe]
      refine Submodule.sum_mem _ fun idx _ => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨Sum.inl idx, rfl⟩
    · intro vec hVec
      have hExp := (rightBasis.sum_repr ⟨vec, hVec⟩).symm
      have hCoe := congrArg Subtype.val hExp
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at hCoe
      rw [hCoe]
      refine Submodule.sum_mem _ fun idx _ => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨Sum.inr idx, rfl⟩
  let sumBasis : Module.Basis (Fin leftDim ⊕ Fin rightDim) F (Fin n → F) :=
    Module.Basis.mk hLinIndep hSpan
  let basis : Module.Basis (Fin n) F (Fin n → F) := sumBasis.reindex sumEquiv
  refine ⟨basis, ?_, ?_⟩
  · intro idx hLt
    have hSymm : sumEquiv.symm idx = Sum.inl ⟨idx.val, hLt⟩ := by
      apply sumEquiv.injective
      rw [Equiv.apply_symm_apply]
      ext
      simp [sumEquiv]
    simp only [basis, Module.Basis.reindex_apply, hSymm]
    simp [sumBasis, rawVec]
  · intro idx hGe
    have hSubLt : idx.val - leftDim < rightDim := by omega
    have hSymm : sumEquiv.symm idx = Sum.inr ⟨idx.val - leftDim, hSubLt⟩ := by
      apply sumEquiv.injective
      rw [Equiv.apply_symm_apply]
      ext
      simp only [sumEquiv, Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply,
        Fin.val_cast, Fin.val_natAdd]
      omega
    simp only [basis, Module.Basis.reindex_apply, hSymm]
    simp [sumBasis, rawVec]

/-- Change-of-basis matrix mapping a vector `vec` to its coordinates `basis.repr vec`. -/
noncomputable def basisCoordMatrix {F : Type*} [Field F] {n : ℕ}
    (basis : Module.Basis (Fin n) F (Fin n → F)) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun row col => basis.repr (Pi.single col (1 : F)) row

lemma basisCoordMatrix_mulVec {F : Type*} [Field F] {n : ℕ}
    (basis : Module.Basis (Fin n) F (Fin n → F)) (vec : Fin n → F) :
    basisCoordMatrix basis *ᵥ vec = basis.repr vec := by
  ext idx
  have hExp : vec = ∑ col : Fin n, vec col • Pi.single col (1 : F) := by
    ext pos
    simp [Pi.single_apply]
  calc
    (basisCoordMatrix basis *ᵥ vec) idx
        = ∑ col : Fin n, basis.repr (Pi.single col (1 : F)) idx * vec col := by
          simp [Matrix.mulVec, dotProduct, basisCoordMatrix]
    _ = ∑ col : Fin n, vec col * basis.repr (Pi.single col (1 : F)) idx := by
          refine Finset.sum_congr rfl fun col _ => mul_comm _ _
    _ = (basis.repr (∑ col : Fin n, vec col • Pi.single col (1 : F))) idx := by
          simp [map_sum, map_smul, smul_eq_mul]
    _ = basis.repr vec idx := by rw [← hExp]

lemma isUnit_basisCoordMatrix {F : Type*} [Field F] {n : ℕ}
    (basis : Module.Basis (Fin n) F (Fin n → F)) :
    IsUnit (basisCoordMatrix basis) := by
  apply isUnit_of_mulVec_injective
  intro vec hZero
  rw [basisCoordMatrix_mulVec] at hZero
  exact basis.repr.injective (by
    ext idx
    simpa using congrFun hZero idx)

/-- **Step 3.1 (Row-completion reduction)**: for any `A ≠ B` in `M_n(F)`, there exist matrices
`leftComp ≠ rightComp` with `colSpace leftComp ⊔ colSpace rightComp = ⊤` such that any `X` making
`Y ↦ leftComp * X * Y - rightComp * Y * X` surjective on `M_n(F)` makes
`Y ↦ A * X * Y - B * Y * X` map onto `rightIdealSum A B`. -/
theorem exists_row_completed_pencil_of_ne {F : Type*} [Field F] {n : ℕ}
    {leftCoeff rightCoeff : Matrix (Fin n) (Fin n) F} (hNe : leftCoeff ≠ rightCoeff) :
    ∃ leftComp rightComp : Matrix (Fin n) (Fin n) F,
      leftComp ≠ rightComp ∧
      colSpace leftComp ⊔ colSpace rightComp = ⊤ ∧
      ∀ xMat : Matrix (Fin n) (Fin n) F,
        Function.Surjective (genCommLinearMap leftComp rightComp xMat) →
        ∀ target ∈ rightIdealSum leftCoeff rightCoeff,
          ∃ yMat : Matrix (Fin n) (Fin n) F,
            generalizedCommutator leftCoeff rightCoeff xMat yMat = target := by
  classical
  let colSpan : Submodule F (Fin n → F) := colSpace leftCoeff ⊔ colSpace rightCoeff
  let rankVal : ℕ := Module.finrank F colSpan
  by_cases hFull : colSpan = ⊤
  · refine ⟨leftCoeff, rightCoeff, hNe, hFull, ?_⟩
    intro xMat hSurj target _
    exact hSurj target
  · have hRankLt : rankVal < n := by
      have hLe : rankVal ≤ n := by
        simpa [rankVal, Module.finrank_fin_fun] using Submodule.finrank_le colSpan
      rcases lt_or_eq_of_le hLe with hLt | hEq
      · exact hLt
      · exfalso
        apply hFull
        apply Submodule.eq_top_of_finrank_eq
        simpa [rankVal, Module.finrank_fin_fun] using hEq
    rcases Submodule.exists_isCompl colSpan with ⟨complSub, hCompl⟩
    rcases exists_basis_of_isCompl hCompl with ⟨rowBasis, hBasisLeft, hBasisRight⟩
    let rowUnit : Matrix (Fin n) (Fin n) F := basisCoordMatrix rowBasis
    have hRowUnit : IsUnit rowUnit := isUnit_basisCoordMatrix rowBasis
    let rotLeft : Matrix (Fin n) (Fin n) F := rowUnit * leftCoeff
    let rotRight : Matrix (Fin n) (Fin n) F := rowUnit * rightCoeff
    have hReprZeroTail : ∀ vec ∈ colSpan, ∀ row : Fin n, rankVal ≤ row.val →
        rowBasis.repr vec row = 0 := by
      intro vec hVec row hRowGe
      have hDecomp := (rowBasis.sum_repr vec).symm
      let headSum : Fin n → F :=
        ∑ idx ∈ Finset.univ.filter (fun idx : Fin n => idx.val < rankVal),
          rowBasis.repr vec idx • rowBasis idx
      let tailSum : Fin n → F :=
        ∑ idx ∈ Finset.univ.filter (fun idx : Fin n => rankVal ≤ idx.val),
          rowBasis.repr vec idx • rowBasis idx
      have hSplit : vec = headSum + tailSum := by
        rw [hDecomp]
        have hPart :=
          (Finset.sum_filter_add_sum_filter_not Finset.univ (fun idx : Fin n => idx.val < rankVal)
            (fun idx : Fin n => rowBasis.repr vec idx • rowBasis idx)).symm
        rw [hPart]
        congr 1
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext idx
        simp [not_lt]
      have hHeadMem : headSum ∈ colSpan :=
        Submodule.sum_mem _ fun idx hIdx =>
          Submodule.smul_mem _ _ (hBasisLeft idx (Finset.mem_filter.mp hIdx).2)
      have hTailMem : tailSum ∈ complSub :=
        Submodule.sum_mem _ fun idx hIdx =>
          Submodule.smul_mem _ _ (hBasisRight idx (Finset.mem_filter.mp hIdx).2)
      have hTailInCol : tailSum ∈ colSpan := by
        have hSub : tailSum = vec - headSum := by
          rw [hSplit]
          abel
        rw [hSub]
        exact Submodule.sub_mem _ hVec hHeadMem
      have hTailZero : tailSum = 0 := by
        have hInInf : tailSum ∈ colSpan ⊓ complSub := ⟨hTailInCol, hTailMem⟩
        rw [hCompl.inf_eq_bot] at hInInf
        exact hInInf
      have hCoeffZero :
          ∀ idx : Fin n,
            (if rankVal ≤ idx.val then rowBasis.repr vec idx else 0) = 0 := by
        apply (Fintype.linearIndependent_iff.mp rowBasis.linearIndependent)
        simpa [tailSum, Finset.sum_filter, ite_smul, zero_smul] using hTailZero
      simpa [hRowGe] using hCoeffZero row
    have hRotLeftZero : ∀ row col : Fin n, rankVal ≤ row.val → rotLeft row col = 0 := by
      intro row col hRowGe
      have hColMem : leftCoeff.col col ∈ colSpan :=
        Submodule.mem_sup_left ⟨Pi.single col 1, by
          ext pos
          simp [Matrix.mulVec_single, Matrix.col_apply]⟩
      have hEq : rotLeft row col = (rowBasis.repr (leftCoeff.col col)) row := by
        have hCol := col_mul_eq_mulVec_col rowUnit leftCoeff col
        simpa [rotLeft, rowUnit, Matrix.col_apply, basisCoordMatrix_mulVec] using congrFun hCol row
      rw [hEq]
      exact hReprZeroTail _ hColMem row hRowGe
    have hRotRightZero : ∀ row col : Fin n, rankVal ≤ row.val → rotRight row col = 0 := by
      intro row col hRowGe
      have hColMem : rightCoeff.col col ∈ colSpan :=
        Submodule.mem_sup_right ⟨Pi.single col 1, by
          ext pos
          simp [Matrix.mulVec_single, Matrix.col_apply]⟩
      have hEq : rotRight row col = (rowBasis.repr (rightCoeff.col col)) row := by
        have hCol := col_mul_eq_mulVec_col rowUnit rightCoeff col
        simpa [rotRight, rowUnit, Matrix.col_apply, basisCoordMatrix_mulVec] using congrFun hCol row
      rw [hEq]
      exact hReprZeroTail _ hColMem row hRowGe
    have hSingleInRotColSpan : ∀ idx : Fin n, idx.val < rankVal →
        Pi.single idx (1 : F) ∈ colSpace rotLeft ⊔ colSpace rotRight := by
      intro idx hIdxLt
      have hInCol : rowBasis idx ∈ colSpan := hBasisLeft idx hIdxLt
      rcases Submodule.mem_sup.mp hInCol with ⟨uVec, ⟨uPre, rfl⟩, vVec, ⟨vPre, rfl⟩, hAdd⟩
      change leftCoeff *ᵥ uPre + rightCoeff *ᵥ vPre = rowBasis idx at hAdd
      have hMap :
          rowUnit *ᵥ (leftCoeff *ᵥ uPre + rightCoeff *ᵥ vPre) = Pi.single idx (1 : F) := by
        rw [hAdd, basisCoordMatrix_mulVec, rowBasis.repr_self]
        ext pos
        simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
      rw [← hMap, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      exact Submodule.add_mem_sup ⟨uPre, rfl⟩ ⟨vPre, rfl⟩
    let topRows : Fin rankVal → (Fin n → F) := fun idx => rotLeft ⟨idx.val, by omega⟩
    let topRowSpan : Submodule F (Fin n → F) := Submodule.span F (Set.range topRows)
    have hTopSpanLe : Module.finrank F topRowSpan ≤ rankVal := by
      refine (finrank_span_le_card (Set.range topRows)).trans ?_
      have hCard : (Set.range topRows).toFinset.card ≤ Fintype.card (Fin rankVal) := by
        rw [Set.toFinset_range]
        exact Finset.card_image_le
      simpa [Fintype.card_fin] using hCard
    rcases Submodule.exists_isCompl topRowSpan with ⟨rowCompl, hRowCompl⟩
    have hComplDimGe : n - rankVal ≤ Module.finrank F rowCompl := by
      have hAdd := finrank_add_eq_of_isCompl hRowCompl
      omega
    let complBasis := Module.finBasis F rowCompl
    let extraRow : ∀ row : Fin n, rankVal ≤ row.val → (Fin n → F) := fun row hGe =>
      (complBasis ⟨row.val - rankVal, by omega⟩ : Fin n → F)
    let leftComp : Matrix (Fin n) (Fin n) F :=
      Matrix.of fun row col =>
        if hGe : rankVal ≤ row.val then extraRow row hGe col else rotLeft row col
    let rightComp : Matrix (Fin n) (Fin n) F := rotRight
    refine ⟨leftComp, rightComp, ?_, ?_, ?_⟩
    · intro hEq
      let pivotRow : Fin n := ⟨rankVal, hRankLt⟩
      have hPivotRow : leftComp pivotRow = rightComp pivotRow := congrFun hEq pivotRow
      have hLeftPivot : leftComp pivotRow = (complBasis ⟨0, by omega⟩ : Fin n → F) := by
        ext col
        simp [leftComp, extraRow, pivotRow]
      have hRightPivot : rightComp pivotRow = 0 := by
        ext col
        exact hRotRightZero pivotRow col le_rfl
      rw [hLeftPivot, hRightPivot] at hPivotRow
      have hBasisNe : (complBasis ⟨0, by omega⟩ : Fin n → F) ≠ 0 := by
        intro hZero
        exact complBasis.ne_zero ⟨0, by omega⟩ (Subtype.ext hZero)
      exact hBasisNe hPivotRow
    · rw [eq_top_iff]
      have hOrthZero : ∀ covec : Fin n → F,
          (∀ vec ∈ colSpace leftComp ⊔ colSpace rightComp, dotProduct covec vec = 0) →
          covec = 0 := by
        intro covec hOrth
        have hLeftVecMul : covec ᵥ* leftComp = 0 := by
          ext col
          have hMem : leftComp.col col ∈ colSpace leftComp ⊔ colSpace rightComp :=
            Submodule.mem_sup_left ⟨Pi.single col 1, by
              ext pos
              simp [Matrix.mulVec_single, Matrix.col_apply]⟩
          have hDot := hOrth _ hMem
          simpa [Matrix.vecMul, dotProduct, Matrix.col_apply] using hDot
        have hRightVecMul : covec ᵥ* rightComp = 0 := by
          ext col
          have hMem : rightComp.col col ∈ colSpace leftComp ⊔ colSpace rightComp :=
            Submodule.mem_sup_right ⟨Pi.single col 1, by
              ext pos
              simp [Matrix.mulVec_single, Matrix.col_apply]⟩
          have hDot := hOrth _ hMem
          simpa [Matrix.vecMul, dotProduct, Matrix.col_apply] using hDot
        let topSum : Fin n → F :=
          ∑ row ∈ Finset.univ.filter (fun row : Fin n => row.val < rankVal),
            covec row • rotLeft row
        let botSum : Fin n → F :=
          ∑ row ∈ Finset.univ.filter (fun row : Fin n => rankVal ≤ row.val),
            covec row • leftComp row
        have hSumZero : topSum + botSum = 0 := by
          ext col
          have hAtCol := congrFun hLeftVecMul col
          have hPart :=
            (Finset.sum_filter_add_sum_filter_not Finset.univ (fun row : Fin n => row.val < rankVal)
              (fun row : Fin n => covec row * leftComp row col))
          have hTopMatch :
              (∑ row ∈ Finset.univ.filter (fun row : Fin n => row.val < rankVal),
                covec row * leftComp row col) = topSum col := by
            simp only [topSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            refine Finset.sum_congr rfl fun row hRow => ?_
            have hNotGe : ¬ rankVal ≤ row.val := by
              have hLt := (Finset.mem_filter.mp hRow).2
              omega
            simp [leftComp, hNotGe]
          have hBotMatch :
              (∑ row ∈ Finset.univ.filter (fun row : Fin n => ¬ row.val < rankVal),
                covec row * leftComp row col) = botSum col := by
            simp only [botSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext row
            simp [not_lt]
          rw [hTopMatch, hBotMatch] at hPart
          simpa [Matrix.vecMul, dotProduct] using hPart.trans hAtCol
        have hTopMem : topSum ∈ topRowSpan := by
          refine Submodule.sum_mem _ fun row hRow => Submodule.smul_mem _ _ ?_
          have hLt := (Finset.mem_filter.mp hRow).2
          exact Submodule.subset_span ⟨⟨row.val, hLt⟩, rfl⟩
        have hBotMem : botSum ∈ rowCompl := by
          refine Submodule.sum_mem _ fun row hRow => Submodule.smul_mem _ _ ?_
          have hGe := (Finset.mem_filter.mp hRow).2
          have hRowEq : leftComp row = extraRow row hGe := by
            ext col
            simp [leftComp, hGe]
          rw [hRowEq]
          exact (complBasis ⟨row.val - rankVal, by omega⟩).2
        have hBotZero : botSum = 0 := by
          have hNeg : botSum = -topSum := eq_neg_of_add_eq_zero_right hSumZero
          have hInInf : botSum ∈ topRowSpan ⊓ rowCompl :=
            ⟨hNeg ▸ Submodule.neg_mem _ hTopMem, hBotMem⟩
          rw [hRowCompl.inf_eq_bot] at hInInf
          exact hInInf
        have hTopZero : topSum = 0 := by
          rw [hBotZero, add_zero] at hSumZero
          exact hSumZero
        have hCovecBot : ∀ row : Fin n, rankVal ≤ row.val → covec row = 0 := by
          let complCoeffs : Fin (Module.finrank F rowCompl) → F := fun idx =>
            if hIn : rankVal + idx.val < n then covec ⟨rankVal + idx.val, hIn⟩ else 0
          have hComplSumZero :
              (∑ idx : Fin (Module.finrank F rowCompl), complCoeffs idx • complBasis idx) = 0 := by
            apply Subtype.ext
            simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, ZeroMemClass.coe_zero]
            rw [← hBotZero]
            dsimp [botSum]
            rw [← Finset.sum_subset (Finset.subset_univ
              (Finset.univ.filter fun idx : Fin (Module.finrank F rowCompl) =>
                rankVal + idx.val < n))]
            · refine Finset.sum_bij
                (fun idx hIdx => ⟨rankVal + idx.val, (Finset.mem_filter.mp hIdx).2⟩) ?_ ?_ ?_ ?_
              · intro idx hIdx
                simp
              · intro leftIdx _ rightIdx _ hEq
                ext
                have hVal := congrArg Fin.val hEq
                dsimp at hVal
                omega
              · intro row hRow
                have hGe := (Finset.mem_filter.mp hRow).2
                refine ⟨⟨row.val - rankVal, by omega⟩, ?_, ?_⟩
                · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  omega
                · ext
                  dsimp
                  omega
              · intro idx hIdx
                have hLt := (Finset.mem_filter.mp hIdx).2
                have hGe : rankVal ≤ rankVal + idx.val := by omega
                have hRowEq :
                    leftComp ⟨rankVal + idx.val, hLt⟩ =
                      (complBasis idx : Fin n → F) := by
                  ext col
                  have hSub : rankVal + idx.val - rankVal = idx.val := by omega
                  simp [leftComp, extraRow, hGe, hSub]
                simp [complCoeffs, hLt, hRowEq]
            · intro idx _ hNotIn
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hNotIn
              simp [complCoeffs, hNotIn]
          have hCoeffsZero :=
            (Fintype.linearIndependent_iff.mp complBasis.linearIndependent) complCoeffs hComplSumZero
          intro row hGe
          have hAt := hCoeffsZero ⟨row.val - rankVal, by omega⟩
          have hIn : rankVal + (row.val - rankVal) < n := by omega
          have hFinEq : (⟨rankVal + (row.val - rankVal), hIn⟩ : Fin n) = row := by
            ext; dsimp; omega
          simpa [complCoeffs, hIn, hFinEq] using hAt
        have hRotLeftOrth : covec ᵥ* rotLeft = 0 := by
          ext col
          have hTopAt := congrFun hTopZero col
          calc
            (covec ᵥ* rotLeft) col
                = ∑ row : Fin n, covec row * rotLeft row col := rfl
            _ = ∑ row ∈ Finset.univ.filter (fun row : Fin n => row.val < rankVal),
                  covec row * rotLeft row col := by
                symm
                refine Finset.sum_subset (Finset.subset_univ _) ?_
                intro row _ hNotIn
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hNotIn
                rw [hRotLeftZero row col hNotIn, mul_zero]
            _ = topSum col := by
                simp [topSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            _ = 0 := hTopAt
        have hCovecTop : ∀ row : Fin n, row.val < rankVal → covec row = 0 := by
          intro row hLt
          have hMem := hSingleInRotColSpan row hLt
          rcases Submodule.mem_sup.mp hMem with ⟨uVec, ⟨uPre, rfl⟩, vVec, ⟨vPre, rfl⟩, hAdd⟩
          change rotLeft *ᵥ uPre + rotRight *ᵥ vPre = Pi.single row (1 : F) at hAdd
          have hDotSingle : dotProduct covec (Pi.single row (1 : F)) = covec row := by
            simp [dotProduct, Pi.single_apply]
          rw [← hDotSingle, ← hAdd, dotProduct_add]
          have hLeftDot : dotProduct covec (rotLeft *ᵥ uPre) = 0 := by
            rw [Matrix.dotProduct_mulVec, hRotLeftOrth, zero_dotProduct]
          have hRightDot : dotProduct covec (rotRight *ᵥ vPre) = 0 := by
            rw [Matrix.dotProduct_mulVec, hRightVecMul, zero_dotProduct]
          rw [hLeftDot, hRightDot, add_zero]
        ext row
        by_cases hGe : rankVal ≤ row.val
        · exact hCovecBot row hGe
        · exact hCovecTop row (by omega)
      by_contra hSubNotTop
      let compSpan := colSpace leftComp ⊔ colSpace rightComp
      have hExistsOut : ∃ outVec : Fin n → F, outVec ∉ compSpan := by
        by_contra hAll
        push Not at hAll
        apply hSubNotTop
        intro vec _
        exact hAll vec
      rcases hExistsOut with ⟨outVec, hOutNot⟩
      let quotBasis := Module.Basis.ofVectorSpace F ((Fin n → F) ⧸ compSpan)
      have hQuotNe : compSpan.mkQ outVec ≠ 0 := by
        intro hZero
        exact hOutNot ((Submodule.Quotient.mk_eq_zero compSpan).mp hZero)
      have hReprNe : quotBasis.repr (compSpan.mkQ outVec) ≠ 0 := by
        intro hZero
        exact hQuotNe (quotBasis.repr.injective (by simpa using hZero))
      have hExistsCoord : ∃ coordIdx, quotBasis.repr (compSpan.mkQ outVec) coordIdx ≠ 0 := by
        by_contra hAll
        push Not at hAll
        exact hReprNe (Finsupp.ext hAll)
      rcases hExistsCoord with ⟨coordIdx, hCoordNe⟩
      let func : (Fin n → F) →ₗ[F] F := (quotBasis.coord coordIdx).comp compSpan.mkQ
      let covec : Fin n → F := fun row => func (Pi.single row (1 : F))
      have hDotFunc : ∀ vec : Fin n → F, dotProduct covec vec = func vec := by
        intro vec
        have hExp : vec = ∑ row : Fin n, vec row • Pi.single row (1 : F) := by
          ext pos
          simp [Pi.single_apply]
        calc
          dotProduct covec vec
              = ∑ row : Fin n, vec row * func (Pi.single row (1 : F)) := by
                simp [dotProduct, covec, mul_comm]
          _ = func (∑ row : Fin n, vec row • Pi.single row (1 : F)) := by
                simp [map_sum, map_smul, smul_eq_mul]
          _ = func vec := by rw [← hExp]
      have hCovecZero : covec = 0 := by
        apply hOrthZero
        intro vec hVec
        rw [hDotFunc]
        simp [func, (Submodule.Quotient.mk_eq_zero compSpan).mpr hVec]
      apply hCoordNe
      change func outVec = 0
      rw [← hDotFunc, hCovecZero, zero_dotProduct]
    · intro xMat hSurj target hTargetMem
      let rotTarget : Matrix (Fin n) (Fin n) F := rowUnit * target
      have hRotTargetZero : ∀ row col : Fin n, rankVal ≤ row.val → rotTarget row col = 0 := by
        intro row col hGe
        have hColMem : target.col col ∈ colSpan := hTargetMem col
        have hEq : rotTarget row col = (rowBasis.repr (target.col col)) row := by
          have hCol := col_mul_eq_mulVec_col rowUnit target col
          simpa [rotTarget, rowUnit, Matrix.col_apply, basisCoordMatrix_mulVec] using congrFun hCol row
        rw [hEq]
        exact hReprZeroTail _ hColMem row hGe
      rcases hSurj rotTarget with ⟨yMat, hYEq⟩
      refine ⟨yMat, ?_⟩
      apply mul_left_cancel_of_isUnit hRowUnit
      have hMulDist :
          rowUnit * generalizedCommutator leftCoeff rightCoeff xMat yMat =
            generalizedCommutator rotLeft rotRight xMat yMat := by
        simp [generalizedCommutator, rotLeft, rotRight, mul_sub, Matrix.mul_assoc]
      rw [hMulDist]
      ext row col
      change (generalizedCommutator rotLeft rotRight xMat yMat) row col = rotTarget row col
      by_cases hGe : rankVal ≤ row.val
      · rw [hRotTargetZero row col hGe]
        simp only [generalizedCommutator, Matrix.sub_apply, Matrix.mul_assoc, Matrix.mul_apply]
        simp [hRotLeftZero row _ hGe, hRotRightZero row _ hGe]
      · have hAt := congrArg (fun m => m row col) hYEq
        change (leftComp * xMat * yMat - rightComp * yMat * xMat) row col = rotTarget row col at hAt
        rw [← hAt]
        simp only [generalizedCommutator, Matrix.sub_apply, Matrix.mul_assoc, Matrix.mul_apply,
          rightComp]
        congr 1
        refine Finset.sum_congr rfl fun idx _ => ?_
        simp [leftComp, hGe]

end MatrixGeneralizedCommutator
