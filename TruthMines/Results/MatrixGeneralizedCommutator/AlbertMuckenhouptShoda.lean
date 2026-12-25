module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring

/-!
# Albert-Muckenhoupt-Shoda Theorem via Krylov-Permutation Block Shifts

This module gives a self-contained, elementary proof of the Albert-Muckenhoupt-Shoda theorem over
an arbitrary field `F` (of any characteristic, including characteristic two) and for every matrix
size `n : ℕ`: every trace-zero `n × n` matrix over `F` is a commutator `X * Y - Y * X`.

## Proof outline
1. **Lower and upper shift commutators** (`solveLowerShiftComm`, `solveUpperShiftComm`):
   for the nilpotent lower shift `L` and upper shift `U = Lᵀ`, every trace-zero lower-triangular
   matrix lies in the image of `B ↦ L * B - B * L` by an explicit telescoping formula, and every
   trace-zero upper-triangular matrix lies in the image of `B ↦ U * B - B * U` by transposition.
2. **Off-diagonal Sylvester equations** (`solveSylvesterLowerUpper`, `solveSylvesterUpperLower`):
   the operators `Z ↦ L * Z - Z * U` and `Z ↦ Z * L - U * Z` are nilpotent of order `m + r`, so
   the finite Neumann series solve `L * Y - Y * (1 + U) = A` and `(1 + U) * Y - Y * L = B`.
3. **Krylov-permutation basis** (`exists_krylov_block_basis`):
   building maximal Krylov chains iteratively and reordering the basis with all non-last chain
   vectors first (`m`) and all last chain vectors second (`r`) conjugates any matrix `M` to a
   `2 × 2` block matrix whose top-left block is strictly lower triangular (hence trace-zero) and
   whose bottom-right block is upper triangular (hence also trace-zero when `M.trace = 0`).
4. **Singular left-multiplication lemma** (`exists_leftMul_commutator_of_not_isUnit`):
   if `A` is singular, a rank-one trace-one matrix in the right annihilator of `A` shifts any
   matrix `M` to a trace-zero matrix with the same product `A * M`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.MatrixGeneralizedCommutator

open scoped BigOperators Matrix

section ShiftCommutators

/-- The strictly lower shift matrix of size `m`: entry `(i, j)` is `1` when `i = j + 1` and `0`
otherwise. -/
def lowerShift (F : Type*) [Semiring F] (m : ℕ) : Matrix (Fin m) (Fin m) F :=
  Matrix.of fun row col => if row.val = col.val + 1 then 1 else 0

/-- The strictly upper shift matrix of size `r`, defined as the transpose of `lowerShift`. -/
def upperShift (F : Type*) [Semiring F] (r : ℕ) : Matrix (Fin r) (Fin r) F :=
  (lowerShift F r)ᵀ

lemma lowerShift_mul_apply {F : Type*} [Semiring F] {m r : ℕ}
    (mat : Matrix (Fin m) (Fin r) F) (row : Fin m) (col : Fin r) :
    (lowerShift F m * mat) row col =
      if hRow : 0 < row.val then mat ⟨row.val - 1, by omega⟩ col else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with hRow
  · rw [Finset.sum_eq_single ⟨row.val - 1, by omega⟩]
    · simp [lowerShift, Nat.sub_add_cancel hRow]
    · intro idx _ hNe
      have hNeVal : row.val ≠ idx.val + 1 := by
        intro hEq
        apply hNe
        apply Fin.ext
        dsimp
        omega
      simp [lowerShift, hNeVal]
    · intro hMem
      exact absurd (Finset.mem_univ _) hMem
  · apply Finset.sum_eq_zero
    intro idx _
    have hNeVal : row.val ≠ idx.val + 1 := by omega
    simp [lowerShift, hNeVal]

lemma mul_lowerShift_apply {F : Type*} [Semiring F] {r m : ℕ}
    (mat : Matrix (Fin r) (Fin m) F) (row : Fin r) (col : Fin m) :
    (mat * lowerShift F m) row col =
      if hCol : col.val + 1 < m then mat row ⟨col.val + 1, hCol⟩ else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with hCol
  · rw [Finset.sum_eq_single ⟨col.val + 1, hCol⟩]
    · simp [lowerShift]
    · intro idx _ hNe
      have hNeVal : idx.val ≠ col.val + 1 := by
        intro hEq
        apply hNe
        apply Fin.ext
        exact hEq
      simp [lowerShift, hNeVal]
    · intro hMem
      exact absurd (Finset.mem_univ _) hMem
  · apply Finset.sum_eq_zero
    intro idx _
    have hNeVal : idx.val ≠ col.val + 1 := by omega
    simp [lowerShift, hNeVal]

lemma mul_upperShift_apply {F : Type*} [Semiring F] {m r : ℕ}
    (mat : Matrix (Fin m) (Fin r) F) (row : Fin m) (col : Fin r) :
    (mat * upperShift F r) row col =
      if hCol : 0 < col.val then mat row ⟨col.val - 1, by omega⟩ else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with hCol
  · rw [Finset.sum_eq_single ⟨col.val - 1, by omega⟩]
    · simp [upperShift, lowerShift, Nat.sub_add_cancel hCol]
    · intro idx _ hNe
      have hNeVal : col.val ≠ idx.val + 1 := by
        intro hEq
        apply hNe
        apply Fin.ext
        dsimp
        omega
      simp [upperShift, lowerShift, hNeVal]
    · intro hMem
      exact absurd (Finset.mem_univ _) hMem
  · apply Finset.sum_eq_zero
    intro idx _
    have hNeVal : col.val ≠ idx.val + 1 := by omega
    simp [upperShift, lowerShift, hNeVal]

lemma upperShift_mul_apply {F : Type*} [Semiring F] {r m : ℕ}
    (mat : Matrix (Fin r) (Fin m) F) (row : Fin r) (col : Fin m) :
    (upperShift F r * mat) row col =
      if hRow : row.val + 1 < r then mat ⟨row.val + 1, hRow⟩ col else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with hRow
  · rw [Finset.sum_eq_single ⟨row.val + 1, hRow⟩]
    · simp [upperShift, lowerShift]
    · intro idx _ hNe
      have hNeVal : idx.val ≠ row.val + 1 := by
        intro hEq
        apply hNe
        apply Fin.ext
        exact hEq
      simp [upperShift, lowerShift, hNeVal]
    · intro hMem
      exact absurd (Finset.mem_univ _) hMem
  · apply Finset.sum_eq_zero
    intro idx _
    have hNeVal : idx.val ≠ row.val + 1 := by omega
    simp [upperShift, lowerShift, hNeVal]

/-- Explicit solution `B` to `lowerShift * B - B * lowerShift = target` for a trace-zero
lower-triangular matrix `target`. -/
def lowerShiftCommWitness {F : Type*} [Ring F] {m : ℕ}
    (target : Matrix (Fin m) (Fin m) F) : Matrix (Fin m) (Fin m) F :=
  Matrix.of fun row col =>
    if col.val = row.val + 1 then
      -(Finset.univ.filter fun idx : Fin m => idx.val ≤ row.val).sum fun idx => target idx idx
    else if hLe : col.val ≤ row.val then
      ∑ step : Fin (m - 1 - row.val),
        target ⟨row.val + 1 + step.val, by omega⟩ ⟨col.val + step.val, by omega⟩
    else
      0

lemma solveLowerShiftComm {F : Type*} [Ring F] {m : ℕ}
    (target : Matrix (Fin m) (Fin m) F)
    (hLower : ∀ row col : Fin m, row < col → target row col = 0)
    (hTrace : target.trace = 0) :
    lowerShift F m * lowerShiftCommWitness target -
      lowerShiftCommWitness target * lowerShift F m = target := by
  ext row col
  simp only [Matrix.sub_apply, lowerShift_mul_apply, mul_lowerShift_apply]
  by_cases hLt : row.val < col.val
  · have hTarget : target row col = 0 := hLower row col hLt
    rw [hTarget]
    have hLeft :
        (if hRow : 0 < row.val then
          lowerShiftCommWitness target ⟨row.val - 1, by omega⟩ col else 0) = 0 := by
      split_ifs with hRow
      · simp only [lowerShiftCommWitness, Matrix.of_apply]
        have hNotEq : col.val ≠ row.val - 1 + 1 := by omega
        have hNotLe : ¬ col.val ≤ row.val - 1 := by omega
        simp [hNotEq, hNotLe]
      · rfl
    have hRight :
        (if hCol : col.val + 1 < m then
          lowerShiftCommWitness target row ⟨col.val + 1, hCol⟩ else 0) = 0 := by
      split_ifs with hCol
      · simp only [lowerShiftCommWitness, Matrix.of_apply]
        have hNotEq : col.val ≠ row.val := by omega
        have hNotLe : ¬ col.val + 1 ≤ row.val := by omega
        simp [hNotEq, hNotLe]
      · rfl
    rw [hLeft, hRight, sub_zero]
  · by_cases hEq : row = col
    · subst hEq
      have hSplitRight :
          (if hCol : row.val + 1 < m then
            lowerShiftCommWitness target row ⟨row.val + 1, hCol⟩ else 0) =
          -(Finset.univ.filter fun idx : Fin m => idx.val ≤ row.val).sum
            (fun idx => target idx idx) := by
        split_ifs with hCol
        · simp [lowerShiftCommWitness]
        · have hFilterAll :
              (Finset.univ.filter fun idx : Fin m => idx.val ≤ row.val) = Finset.univ := by
            ext idx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            omega
          rw [hFilterAll]
          have hSumZero : (∑ idx : Fin m, target idx idx) = 0 := hTrace
          rw [hSumZero, neg_zero]
      have hSplitLeft :
          (if hRow : 0 < row.val then
            lowerShiftCommWitness target ⟨row.val - 1, by omega⟩ row else 0) =
          -(Finset.univ.filter fun idx : Fin m => idx.val < row.val).sum
            (fun idx => target idx idx) := by
        split_ifs with hRow
        · simp only [lowerShiftCommWitness, Matrix.of_apply]
          have hCond : row.val = row.val - 1 + 1 := by omega
          rw [if_pos hCond]
          congr 1
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext idx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        · symm
          have hEmpty :
              (Finset.univ.filter fun idx : Fin m => idx.val < row.val) = ∅ := by
            ext idx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]
            omega
          rw [hEmpty, Finset.sum_empty, neg_zero]
      rw [hSplitLeft, hSplitRight]
      have hInsert :
          (Finset.univ.filter fun idx : Fin m => idx.val ≤ row.val) =
            insert row (Finset.univ.filter fun idx : Fin m => idx.val < row.val) := by
        ext idx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hLe
          rcases Nat.eq_or_lt_of_le hLe with hE | hL
          · left; exact Fin.ext hE
          · right; exact hL
        · intro hOr
          rcases hOr with rfl | hL
          · exact le_rfl
          · exact Nat.le_of_lt hL
      have hNotMem : row ∉ Finset.univ.filter fun idx : Fin m => idx.val < row.val := by
        simp
      rw [hInsert, Finset.sum_insert hNotMem]
      abel
    · have hGt : col.val < row.val := by
        have hNeVal : row.val ≠ col.val := fun h => hEq (Fin.ext h)
        omega
      have hRowPos : 0 < row.val := by omega
      have hColSucc : col.val + 1 < m := by omega
      rw [dif_pos hRowPos, dif_pos hColSucc]
      simp only [lowerShiftCommWitness, Matrix.of_apply]
      have hNotEqLeft : col.val ≠ row.val - 1 + 1 := by omega
      have hLeLeft : col.val ≤ row.val - 1 := by omega
      have hNotEqRight : col.val + 1 ≠ row.val + 1 := by omega
      have hLeRight : col.val + 1 ≤ row.val := by omega
      rw [if_neg hNotEqLeft, dif_pos hLeLeft, if_neg hNotEqRight, dif_pos hLeRight]
      have hLen : m - 1 - (row.val - 1) = (m - 1 - row.val) + 1 := by omega
      have hReindex :
          (∑ step : Fin (m - 1 - (row.val - 1)),
              target ⟨row.val - 1 + 1 + step.val, by omega⟩ ⟨col.val + step.val, by omega⟩) =
          (∑ step : Fin ((m - 1 - row.val) + 1),
              target ⟨row.val + step.val, by omega⟩ ⟨col.val + step.val, by omega⟩) := by
        refine Fintype.sum_equiv (finCongr hLen) _ _ ?_
        intro step
        congr 1
        ext; dsimp [finCongr]; omega
      rw [hReindex, Fin.sum_univ_succ]
      have hZero :
          target ⟨row.val + (0 : Fin ((m - 1 - row.val) + 1)).val, by omega⟩
            ⟨col.val + (0 : Fin ((m - 1 - row.val) + 1)).val, by omega⟩ = target row col := by
        rfl
      have hTail :
          (∑ step : Fin (m - 1 - row.val),
              target ⟨row.val + step.succ.val, by omega⟩ ⟨col.val + step.succ.val, by omega⟩) =
          (∑ step : Fin (m - 1 - row.val),
              target ⟨row.val + 1 + step.val, by omega⟩ ⟨col.val + 1 + step.val, by omega⟩) := by
        refine Finset.sum_congr rfl ?_
        intro step _
        congr 1
        · ext; simp [Fin.val_succ]; omega
        · ext; simp [Fin.val_succ]; omega
      rw [hZero, hTail]
      abel

lemma solveUpperShiftComm {F : Type*} [CommRing F] {r : ℕ}
    (target : Matrix (Fin r) (Fin r) F)
    (hUpper : ∀ row col : Fin r, col < row → target row col = 0)
    (hTrace : target.trace = 0) :
    ∃ witness : Matrix (Fin r) (Fin r) F,
      upperShift F r * witness - witness * upperShift F r = target := by
  let flipped : Matrix (Fin r) (Fin r) F := -targetᵀ
  have hFlippedLower : ∀ row col : Fin r, row < col → flipped row col = 0 := by
    intro row col hLt
    simp only [flipped, Matrix.neg_apply, Matrix.transpose_apply, hUpper col row hLt, neg_zero]
  have hFlippedTrace : flipped.trace = 0 := by
    simp [flipped, Matrix.trace_neg, Matrix.trace_transpose, hTrace]
  let lowerWitness := lowerShiftCommWitness flipped
  have hLowerEq := solveLowerShiftComm flipped hFlippedLower hFlippedTrace
  refine ⟨lowerWitnessᵀ, ?_⟩
  have hTrans := congrArg Matrix.transpose hLowerEq
  simp only [Matrix.transpose_sub, Matrix.transpose_mul, flipped, Matrix.transpose_neg,
    Matrix.transpose_transpose] at hTrans
  change lowerWitnessᵀ * upperShift F r - upperShift F r * lowerWitnessᵀ = -target at hTrans
  have hNeg := congrArg Neg.neg hTrans
  simpa [neg_sub] using hNeg

end ShiftCommutators

section SylvesterSeries

/-- Nilpotent Sylvester operator `Z ↦ L_m * Z - Z * U_r`. -/
def sylvesterLowerUpperOp {F : Type*} [Ring F] (m r : ℕ)
    (mat : Matrix (Fin m) (Fin r) F) : Matrix (Fin m) (Fin r) F :=
  lowerShift F m * mat - mat * upperShift F r

lemma sylvesterLowerUpperOp_add {F : Type*} [Ring F] {m r : ℕ}
    (leftMat rightMat : Matrix (Fin m) (Fin r) F) :
    sylvesterLowerUpperOp m r (leftMat + rightMat) =
      sylvesterLowerUpperOp m r leftMat + sylvesterLowerUpperOp m r rightMat := by
  simp only [sylvesterLowerUpperOp, Matrix.mul_add, Matrix.add_mul]
  abel

lemma sylvesterLowerUpperOp_zero {F : Type*} [Ring F] {m r : ℕ} :
    sylvesterLowerUpperOp (F := F) m r 0 = 0 := by
  simp [sylvesterLowerUpperOp]

lemma sylvesterLowerUpperOp_sum {F : Type*} [Ring F] {m r : ℕ} {ι : Type*}
    (indices : Finset ι) (family : ι → Matrix (Fin m) (Fin r) F) :
    sylvesterLowerUpperOp m r (∑ idx ∈ indices, family idx) =
      ∑ idx ∈ indices, sylvesterLowerUpperOp m r (family idx) := by
  classical
  induction indices using Finset.induction_on with
  | empty => simp [sylvesterLowerUpperOp_zero]
  | insert head tail hNotMem ih =>
      rw [Finset.sum_insert hNotMem, sylvesterLowerUpperOp_add, ih, Finset.sum_insert hNotMem]

lemma sylvesterLowerUpperOp_iterate_eq_zero {F : Type*} [Ring F] {m r : ℕ} :
    ∀ (steps : ℕ) (mat : Matrix (Fin m) (Fin r) F) (row : Fin m) (col : Fin r),
      row.val + col.val < steps →
      ((sylvesterLowerUpperOp m r)^[steps] mat) row col = 0
  | 0, _, row, col, hLt => by omega
  | steps + 1, mat, row, col, hLt => by
      rw [Function.iterate_succ_apply']
      simp only [sylvesterLowerUpperOp, Matrix.sub_apply, lowerShift_mul_apply,
        mul_upperShift_apply]
      have hLeft :
          (if hRow : 0 < row.val then
            ((sylvesterLowerUpperOp m r)^[steps] mat) ⟨row.val - 1, by omega⟩ col else 0) = 0 := by
        split_ifs with hRow
        · exact sylvesterLowerUpperOp_iterate_eq_zero steps mat ⟨row.val - 1, by omega⟩ col
            (by dsimp; omega)
        · rfl
      have hRight :
          (if hCol : 0 < col.val then
            ((sylvesterLowerUpperOp m r)^[steps] mat) row ⟨col.val - 1, by omega⟩ else 0) = 0 := by
        split_ifs with hCol
        · exact sylvesterLowerUpperOp_iterate_eq_zero steps mat row ⟨col.val - 1, by omega⟩
            (by dsimp; omega)
        · rfl
      rw [hLeft, hRight, sub_zero]

lemma sylvesterLowerUpperOp_nilpotent {F : Type*} [Ring F] {m r : ℕ}
    (mat : Matrix (Fin m) (Fin r) F) :
    (sylvesterLowerUpperOp m r)^[m + r] mat = 0 := by
  ext row col
  exact sylvesterLowerUpperOp_iterate_eq_zero (m + r) mat row col (by omega)

lemma solveSylvesterLowerUpper {F : Type*} [Ring F] {m r : ℕ}
    (rhs : Matrix (Fin m) (Fin r) F) :
    ∃ sol : Matrix (Fin m) (Fin r) F,
      lowerShift F m * sol - sol * (1 + upperShift F r) = rhs := by
  let series : Matrix (Fin m) (Fin r) F :=
    ∑ step ∈ Finset.range (m + r), (sylvesterLowerUpperOp m r)^[step] rhs
  refine ⟨-series, ?_⟩
  have hRewrite :
      lowerShift F m * (-series) - (-series) * (1 + upperShift F r) =
        series - sylvesterLowerUpperOp m r series := by
    simp only [sylvesterLowerUpperOp, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add,
      Matrix.mul_one]
    abel
  rw [hRewrite]
  have hOpSeries :
      sylvesterLowerUpperOp m r series =
        ∑ step ∈ Finset.range (m + r), (sylvesterLowerUpperOp m r)^[step + 1] rhs := by
    dsimp [series]
    rw [sylvesterLowerUpperOp_sum]
    refine Finset.sum_congr rfl ?_
    intro step _
    exact (Function.iterate_succ_apply' (sylvesterLowerUpperOp m r) step rhs).symm
  rw [hOpSeries]
  have hTele :
      (∑ step ∈ Finset.range (m + r), (sylvesterLowerUpperOp m r)^[step] rhs) -
        (∑ step ∈ Finset.range (m + r), (sylvesterLowerUpperOp m r)^[step + 1] rhs) =
        (sylvesterLowerUpperOp m r)^[0] rhs - (sylvesterLowerUpperOp m r)^[m + r] rhs := by
    have hSub :=
      Finset.sum_range_sub' (fun step => (sylvesterLowerUpperOp m r)^[step] rhs) (m + r)
    simpa [Finset.sum_sub_distrib] using hSub
  rw [hTele, Function.iterate_zero_apply, sylvesterLowerUpperOp_nilpotent, sub_zero]

/-- Nilpotent Sylvester operator `Z ↦ Z * L_m - U_r * Z`. -/
def sylvesterUpperLowerOp {F : Type*} [Ring F] (r m : ℕ)
    (mat : Matrix (Fin r) (Fin m) F) : Matrix (Fin r) (Fin m) F :=
  mat * lowerShift F m - upperShift F r * mat

lemma sylvesterUpperLowerOp_add {F : Type*} [Ring F] {r m : ℕ}
    (leftMat rightMat : Matrix (Fin r) (Fin m) F) :
    sylvesterUpperLowerOp r m (leftMat + rightMat) =
      sylvesterUpperLowerOp r m leftMat + sylvesterUpperLowerOp r m rightMat := by
  simp only [sylvesterUpperLowerOp, Matrix.mul_add, Matrix.add_mul]
  abel

lemma sylvesterUpperLowerOp_zero {F : Type*} [Ring F] {r m : ℕ} :
    sylvesterUpperLowerOp (F := F) r m 0 = 0 := by
  simp [sylvesterUpperLowerOp]

lemma sylvesterUpperLowerOp_sum {F : Type*} [Ring F] {r m : ℕ} {ι : Type*}
    (indices : Finset ι) (family : ι → Matrix (Fin r) (Fin m) F) :
    sylvesterUpperLowerOp r m (∑ idx ∈ indices, family idx) =
      ∑ idx ∈ indices, sylvesterUpperLowerOp r m (family idx) := by
  classical
  induction indices using Finset.induction_on with
  | empty => simp [sylvesterUpperLowerOp_zero]
  | insert head tail hNotMem ih =>
      rw [Finset.sum_insert hNotMem, sylvesterUpperLowerOp_add, ih, Finset.sum_insert hNotMem]

lemma sylvesterUpperLowerOp_iterate_eq_zero {F : Type*} [Ring F] {r m : ℕ} :
    ∀ (steps : ℕ) (mat : Matrix (Fin r) (Fin m) F) (row : Fin r) (col : Fin m),
      m + r ≤ row.val + col.val + steps →
      ((sylvesterUpperLowerOp r m)^[steps] mat) row col = 0
  | 0, _, row, col, hGe => by omega
  | steps + 1, mat, row, col, hGe => by
      rw [Function.iterate_succ_apply']
      simp only [sylvesterUpperLowerOp, Matrix.sub_apply, mul_lowerShift_apply,
        upperShift_mul_apply]
      have hLeft :
          (if hCol : col.val + 1 < m then
            ((sylvesterUpperLowerOp r m)^[steps] mat) row ⟨col.val + 1, hCol⟩ else 0) = 0 := by
        split_ifs with hCol
        · exact sylvesterUpperLowerOp_iterate_eq_zero steps mat row ⟨col.val + 1, hCol⟩
            (by dsimp; omega)
        · rfl
      have hRight :
          (if hRow : row.val + 1 < r then
            ((sylvesterUpperLowerOp r m)^[steps] mat) ⟨row.val + 1, hRow⟩ col else 0) = 0 := by
        split_ifs with hRow
        · exact sylvesterUpperLowerOp_iterate_eq_zero steps mat ⟨row.val + 1, hRow⟩ col
            (by dsimp; omega)
        · rfl
      rw [hLeft, hRight, sub_zero]

lemma sylvesterUpperLowerOp_nilpotent {F : Type*} [Ring F] {r m : ℕ}
    (mat : Matrix (Fin r) (Fin m) F) :
    (sylvesterUpperLowerOp r m)^[m + r] mat = 0 := by
  ext row col
  exact sylvesterUpperLowerOp_iterate_eq_zero (m + r) mat row col (by omega)

lemma solveSylvesterUpperLower {F : Type*} [Ring F] {r m : ℕ}
    (rhs : Matrix (Fin r) (Fin m) F) :
    ∃ sol : Matrix (Fin r) (Fin m) F,
      (1 + upperShift F r) * sol - sol * lowerShift F m = rhs := by
  let series : Matrix (Fin r) (Fin m) F :=
    ∑ step ∈ Finset.range (m + r), (sylvesterUpperLowerOp r m)^[step] rhs
  refine ⟨series, ?_⟩
  have hRewrite :
      (1 + upperShift F r) * series - series * lowerShift F m =
        series - sylvesterUpperLowerOp r m series := by
    simp only [sylvesterUpperLowerOp, Matrix.add_mul, Matrix.one_mul]
    abel
  rw [hRewrite]
  have hOpSeries :
      sylvesterUpperLowerOp r m series =
        ∑ step ∈ Finset.range (m + r), (sylvesterUpperLowerOp r m)^[step + 1] rhs := by
    dsimp [series]
    rw [sylvesterUpperLowerOp_sum]
    refine Finset.sum_congr rfl ?_
    intro step _
    exact (Function.iterate_succ_apply' (sylvesterUpperLowerOp r m) step rhs).symm
  rw [hOpSeries]
  have hTele :
      (∑ step ∈ Finset.range (m + r), (sylvesterUpperLowerOp r m)^[step] rhs) -
        (∑ step ∈ Finset.range (m + r), (sylvesterUpperLowerOp r m)^[step + 1] rhs) =
        (sylvesterUpperLowerOp r m)^[0] rhs - (sylvesterUpperLowerOp r m)^[m + r] rhs := by
    have hSub :=
      Finset.sum_range_sub' (fun step => (sylvesterUpperLowerOp r m)^[step] rhs) (m + r)
    simpa [Finset.sum_sub_distrib] using hSub
  rw [hTele, Function.iterate_zero_apply, sylvesterUpperLowerOp_nilpotent, sub_zero]

end SylvesterSeries

section KrylovBlockBasis

/-- A partial list of Krylov chains for an endomorphism `endMap` on `Fin n → F`, where each entry
records a basis vector together with whether it terminates its chain. -/
private structure KrylovState {F : Type*} [Field F] {n : ℕ}
    (endMap : (Fin n → F) →ₗ[F] (Fin n → F)) where
  entries : List ((Fin n → F) × Bool)
  linIndep : LinearIndependent F (fun idx : Fin entries.length => entries[idx.val].1)
  step_nonLast : ∀ idx : Fin entries.length, entries[idx.val].2 = false →
    ∃ hNext : idx.val + 1 < entries.length,
      endMap entries[idx.val].1 = entries[idx.val + 1].1
  step_last : ∀ idx : Fin entries.length, entries[idx.val].2 = true →
    endMap entries[idx.val].1 ∈
      Submodule.span F (Set.range fun prev : Fin (idx.val + 1) =>
        entries[prev.val].1)

private def KrylovState.span {F : Type*} [Field F] {n : ℕ}
    {endMap : (Fin n → F) →ₗ[F] (Fin n → F)} (state : KrylovState endMap) :
    Submodule F (Fin n → F) :=
  Submodule.span F (Set.range fun idx : Fin state.entries.length => state.entries[idx.val].1)

private lemma KrylovState.length_le {F : Type*} [Field F] {n : ℕ}
    {endMap : (Fin n → F) →ₗ[F] (Fin n → F)} (state : KrylovState endMap) :
    state.entries.length ≤ n := by
  have hCard := state.linIndep.fintype_card_le_finrank
  simpa [Fintype.card_fin, Module.finrank_fin_fun] using hCard

/-- Span of the current Krylov state together with the first `len` iterates of `seed`. -/
private def orbitSpan {F : Type*} [Field F] {n : ℕ}
    (endMap : (Fin n → F) →ₗ[F] (Fin n → F)) (base : Submodule F (Fin n → F))
    (seed : Fin n → F) (len : ℕ) : Submodule F (Fin n → F) :=
  base ⊔ Submodule.span F (Set.range fun step : Fin len => endMap^[step.val] seed)

private lemma orbitSpan_zero {F : Type*} [Field F] {n : ℕ}
    (endMap : (Fin n → F) →ₗ[F] (Fin n → F)) (base : Submodule F (Fin n → F))
    (seed : Fin n → F) :
    orbitSpan endMap base seed 0 = base := by
  simp [orbitSpan]

private lemma orbitSpan_succ {F : Type*} [Field F] {n : ℕ}
    (endMap : (Fin n → F) →ₗ[F] (Fin n → F)) (base : Submodule F (Fin n → F))
    (seed : Fin n → F) (len : ℕ) :
    orbitSpan endMap base seed (len + 1) =
      orbitSpan endMap base seed len ⊔ Submodule.span F {endMap^[len] seed} := by
  unfold orbitSpan
  rw [sup_assoc]
  congr 1
  rw [← Submodule.span_union]
  congr 1
  ext vec
  simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro ⟨step, rfl⟩
    by_cases hLast : step.val = len
    · right; simp [hLast]
    · left; exact ⟨⟨step.val, by omega⟩, rfl⟩
  · rintro (⟨step, rfl⟩ | rfl)
    · exact ⟨⟨step.val, by omega⟩, rfl⟩
    · exact ⟨⟨len, by omega⟩, rfl⟩

private lemma finrank_orbitSpan_of_not_mem {F : Type*} [Field F] {n : ℕ}
    (endMap : (Fin n → F) →ₗ[F] (Fin n → F)) (base : Submodule F (Fin n → F))
    (seed : Fin n → F) :
    ∀ len : ℕ,
      (∀ step < len, endMap^[step] seed ∉ orbitSpan endMap base seed step) →
      Module.finrank F (orbitSpan endMap base seed len) = Module.finrank F base + len
  | 0, _ => by rw [orbitSpan_zero, add_zero]
  | len + 1, hNotMem => by
      have ih := finrank_orbitSpan_of_not_mem endMap base seed len
        (fun step hStep => hNotMem step (by omega))
      rw [orbitSpan_succ]
      have hSeedNotMem : endMap^[len] seed ∉ orbitSpan endMap base seed len :=
        hNotMem len (Nat.lt_succ_self len)
      have hSeedNe : endMap^[len] seed ≠ 0 := by
        intro hZero
        apply hSeedNotMem
        rw [hZero]
        exact Submodule.zero_mem _
      have hInf :
          orbitSpan endMap base seed len ⊓ Submodule.span F {endMap^[len] seed} = ⊥ := by
        rw [eq_bot_iff]
        intro vec hVec
        rcases Submodule.mem_inf.mp hVec with ⟨hInOrb, hInSpan⟩
        rcases Submodule.mem_span_singleton.mp hInSpan with ⟨coeff, rfl⟩
        by_cases hCoeff : coeff = 0
        · simp [hCoeff]
        · exfalso
          apply hSeedNotMem
          have hScaled := Submodule.smul_mem _ coeff⁻¹ hInOrb
          simpa [smul_smul, inv_mul_cancel₀ hCoeff] using hScaled
      have hAdd := Submodule.finrank_sup_add_finrank_inf_eq
        (orbitSpan endMap base seed len) (Submodule.span F {endMap^[len] seed})
      rw [hInf, finrank_bot, add_zero, finrank_span_singleton hSeedNe, ih] at hAdd
      omega

private lemma exists_orbit_dep {F : Type*} [Field F] {n : ℕ}
    (endMap : (Fin n → F) →ₗ[F] (Fin n → F)) (base : Submodule F (Fin n → F))
    (seed : Fin n → F) (hSeed : seed ∉ base) :
    ∃ step : ℕ, endMap^[step + 1] seed ∈ orbitSpan endMap base seed (step + 1) := by
  by_contra hNone
  push Not at hNone
  have hAll : ∀ step < n + 1, endMap^[step] seed ∉ orbitSpan endMap base seed step := by
    intro step _
    cases step with
    | zero => simpa [orbitSpan_zero] using hSeed
    | succ prev => exact hNone prev
  have hDim := finrank_orbitSpan_of_not_mem endMap base seed (n + 1) hAll
  have hLe : Module.finrank F (orbitSpan endMap base seed (n + 1)) ≤ n := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le (orbitSpan endMap base seed (n + 1))
  omega

private lemma linearIndependent_snoc {F : Type*} [Field F] {V : Type*}
    [AddCommGroup V] [Module F V] {len : ℕ} (prev : Fin len → V) (vec : V)
    (hPrev : LinearIndependent F prev)
    (hNotMem : vec ∉ Submodule.span F (Set.range prev)) :
    LinearIndependent F (Fin.snoc prev vec) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro coeffs hSum
  rw [Fin.sum_univ_castSucc] at hSum
  simp only [Fin.snoc_last, Fin.snoc_castSucc] at hSum
  have hLastCoeff : coeffs (Fin.last len) = 0 := by
    by_contra hNe
    apply hNotMem
    have hNeg : coeffs (Fin.last len) • vec = -(∑ idx : Fin len, coeffs idx.castSucc • prev idx) :=
      eq_neg_of_add_eq_zero_right hSum
    have hVecEq :
        vec = (coeffs (Fin.last len))⁻¹ • -(∑ idx : Fin len, coeffs idx.castSucc • prev idx) := by
      rw [← hNeg, smul_smul, inv_mul_cancel₀ hNe, one_smul]
    rw [hVecEq]
    refine Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.sum_mem _ ?_))
    intro idx _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨idx, rfl⟩)
  rw [hLastCoeff, zero_smul, add_zero] at hSum
  have hPrevZero : ∀ idx : Fin len, coeffs idx.castSucc = 0 :=
    (Fintype.linearIndependent_iff.mp hPrev) (fun idx => coeffs idx.castSucc) hSum
  intro idx
  refine Fin.lastCases hLastCoeff hPrevZero idx

/-- Append one maximal Krylov chain starting from a vector `seed` outside `state.span`. -/
private noncomputable def KrylovState.extendChain {F : Type*} [Field F] {n : ℕ}
    {endMap : (Fin n → F) →ₗ[F] (Fin n → F)} (state : KrylovState endMap)
    (seed : Fin n → F) (hSeed : seed ∉ state.span) : KrylovState endMap := by
  classical
  let hEx := exists_orbit_dep endMap state.span seed hSeed
  let lastStep : ℕ := Nat.find hEx
  have hDep : endMap^[lastStep + 1] seed ∈ orbitSpan endMap state.span seed (lastStep + 1) :=
    Nat.find_spec hEx
  have hMin : ∀ step < lastStep,
      endMap^[step + 1] seed ∉ orbitSpan endMap state.span seed (step + 1) :=
    fun step hStep => Nat.find_min hEx hStep
  let chain : List ((Fin n → F) × Bool) :=
    (List.finRange (lastStep + 1)).map fun step =>
      (endMap^[step.val] seed, decide (step.val = lastStep))
  have hChainLen : chain.length = lastStep + 1 := by simp [chain]
  let prefixVec (len : ℕ) (idx : Fin (state.entries.length + len)) : Fin n → F :=
    if hOld : idx.val < state.entries.length then
      state.entries[idx.val].1
    else
      endMap^[idx.val - state.entries.length] seed
  have hPrefixSpan : ∀ len : ℕ,
      Submodule.span F (Set.range (prefixVec len)) = orbitSpan endMap state.span seed len := by
    intro len
    unfold orbitSpan KrylovState.span
    rw [← Submodule.span_union]
    congr 1
    ext vec
    simp only [Set.mem_range, Set.mem_union]
    constructor
    · rintro ⟨idx, rfl⟩
      by_cases hOld : idx.val < state.entries.length
      · left
        exact ⟨⟨idx.val, hOld⟩, by simp [prefixVec, hOld]⟩
      · right
        exact ⟨⟨idx.val - state.entries.length, by omega⟩, by simp [prefixVec, hOld]⟩
    · rintro (⟨idx, rfl⟩ | ⟨step, rfl⟩)
      · exact ⟨⟨idx.val, by omega⟩, by simp [prefixVec, idx.isLt]⟩
      · refine ⟨⟨state.entries.length + step.val, by omega⟩, ?_⟩
        have hNotLt : ¬ state.entries.length + step.val < state.entries.length := by omega
        simp [prefixVec, hNotLt]
  have hPrefixIndep : ∀ len ≤ lastStep + 1, LinearIndependent F (prefixVec len) := by
    intro len
    induction len with
    | zero =>
        intro _
        have hEq : prefixVec 0 = fun idx : Fin (state.entries.length + 0) => state.entries[idx.val].1 := by
          funext idx
          simp [prefixVec]
        rw [hEq]
        exact state.linIndep
    | succ prevLen ih =>
        intro hLe
        have hPrev := ih (by omega)
        have hNotMem : endMap^[prevLen] seed ∉ Submodule.span F (Set.range (prefixVec prevLen)) := by
          rw [hPrefixSpan prevLen]
          cases prevLen with
          | zero => simpa [orbitSpan_zero] using hSeed
          | succ inner => exact hMin inner (by omega)
        have hSnoc := linearIndependent_snoc (prefixVec prevLen) (endMap^[prevLen] seed) hPrev hNotMem
        have hEqSnoc : prefixVec (prevLen + 1) = Fin.snoc (prefixVec prevLen) (endMap^[prevLen] seed) := by
          funext idx
          refine Fin.lastCases ?_ ?_ idx
          · have hNotLt : ¬ state.entries.length + prevLen < state.entries.length := by omega
            simp [Fin.snoc_last, prefixVec, hNotLt]
          · intro initIdx
            simp only [Fin.snoc_castSucc, prefixVec, Fin.val_castSucc]
        rw [hEqSnoc]
        exact hSnoc
  have hTotalLen : (state.entries ++ chain).length = state.entries.length + (lastStep + 1) := by
    simp [hChainLen]
  have hLinIndep :
      LinearIndependent F (fun idx : Fin (state.entries ++ chain).length =>
        (state.entries ++ chain)[idx.val].1) := by
    have hComp := (hPrefixIndep (lastStep + 1) le_rfl).comp (finCongr hTotalLen)
      (finCongr hTotalLen).injective
    have hFunEq :
        (fun idx : Fin (state.entries ++ chain).length => (state.entries ++ chain)[idx.val].1) =
          prefixVec (lastStep + 1) ∘ finCongr hTotalLen := by
      funext idx
      simp only [Function.comp_apply, finCongr_apply, prefixVec, Fin.val_cast]
      by_cases hOld : idx.val < state.entries.length
      · simp [hOld, List.getElem_append_left hOld]
      · have hGe : state.entries.length ≤ idx.val := by omega
        simp [hOld, List.getElem_append_right hGe, chain]
    rw [hFunEq]
    exact hComp
  refine ⟨state.entries ++ chain, hLinIndep, ?_, ?_⟩
  · intro idx hFlag
    by_cases hOld : idx.val < state.entries.length
    · rw [List.getElem_append_left hOld] at hFlag
      rcases state.step_nonLast ⟨idx.val, hOld⟩ hFlag with ⟨hNext, hEq⟩
      refine ⟨by simp; omega, ?_⟩
      rw [List.getElem_append_left hOld, hEq, List.getElem_append_left hNext]
    · have hGe : state.entries.length ≤ idx.val := by omega
      have hGetNew :
          (state.entries ++ chain)[idx.val] =
            (endMap^[idx.val - state.entries.length] seed,
              decide (idx.val - state.entries.length = lastStep)) := by
        simp [List.getElem_append_right hGe, chain]
      rw [hGetNew] at hFlag
      have hNeLast : idx.val - state.entries.length ≠ lastStep := by
        simpa using hFlag
      have hNextLt : idx.val + 1 < (state.entries ++ chain).length := by
        simp only [List.length_append, hChainLen]
        have hIsLt := idx.isLt
        simp only [List.length_append, hChainLen] at hIsLt
        omega
      refine ⟨hNextLt, ?_⟩
      rw [hGetNew]
      have hGeNext : state.entries.length ≤ idx.val + 1 := by omega
      have hGetNext :
          ((state.entries ++ chain)[idx.val + 1]'hNextLt).1 =
            endMap^[idx.val + 1 - state.entries.length] seed := by
        simp [List.getElem_append_right hGeNext, chain]
      rw [hGetNext]
      have hSubEq : idx.val + 1 - state.entries.length = (idx.val - state.entries.length) + 1 := by
        omega
      rw [hSubEq]
      exact (Function.iterate_succ_apply' endMap (idx.val - state.entries.length) seed).symm
  · intro idx hFlag
    by_cases hOld : idx.val < state.entries.length
    · rw [List.getElem_append_left hOld] at hFlag ⊢
      have hMem := state.step_last ⟨idx.val, hOld⟩ hFlag
      refine Submodule.span_mono ?_ hMem
      rintro vec ⟨prev, rfl⟩
      refine ⟨prev, ?_⟩
      have hPrevOld : prev.val < state.entries.length := by omega
      simp [List.getElem_append_left hPrevOld]
    · have hGe : state.entries.length ≤ idx.val := by omega
      have hGetNew :
          (state.entries ++ chain)[idx.val] =
            (endMap^[idx.val - state.entries.length] seed,
              decide (idx.val - state.entries.length = lastStep)) := by
        simp [List.getElem_append_right hGe, chain]
      rw [hGetNew] at hFlag ⊢
      have hIsLast : idx.val - state.entries.length = lastStep := by
        simpa using hFlag
      change endMap (endMap^[idx.val - state.entries.length] seed) ∈ _
      rw [hIsLast]
      rw [← Function.iterate_succ_apply' endMap lastStep seed]
      have hSubEq :
          orbitSpan endMap state.span seed (lastStep + 1) ≤
            Submodule.span F (Set.range fun prev : Fin (idx.val + 1) =>
              ((state.entries ++ chain)[prev.val]'(by omega)).1) := by
        unfold orbitSpan KrylovState.span
        refine sup_le ?_ ?_
        · refine Submodule.span_mono ?_
          rintro vec ⟨oldIdx, rfl⟩
          refine ⟨⟨oldIdx.val, by omega⟩, ?_⟩
          simp [List.getElem_append_left oldIdx.isLt]
        · refine Submodule.span_mono ?_
          rintro vec ⟨step, rfl⟩
          refine ⟨⟨state.entries.length + step.val, by omega⟩, ?_⟩
          have hGeStep : state.entries.length ≤ state.entries.length + step.val := by omega
          simp [List.getElem_append_right hGeStep, chain]
      exact hSubEq hDep

private lemma KrylovState.extendChain_length_gt {F : Type*} [Field F] {n : ℕ}
    {endMap : (Fin n → F) →ₗ[F] (Fin n → F)} (state : KrylovState endMap)
    (seed : Fin n → F) (hSeed : seed ∉ state.span) :
    state.entries.length < (state.extendChain seed hSeed).entries.length := by
  dsimp [KrylovState.extendChain]
  simp

private lemma exists_complete_krylovState {F : Type*} [Field F] {n : ℕ}
    (endMap : (Fin n → F) →ₗ[F] (Fin n → F)) :
    ∃ state : KrylovState endMap, state.span = ⊤ := by
  suffices hRec : ∀ remaining : ℕ, ∀ state : KrylovState endMap,
      n - state.entries.length ≤ remaining →
      ∃ full : KrylovState endMap, full.span = ⊤ by
    let emptyState : KrylovState endMap :=
      { entries := []
        linIndep := Fintype.linearIndependent_iff.mpr fun _ _ idx => Fin.elim0 idx
        step_nonLast := fun idx => Fin.elim0 idx
        step_last := fun idx => Fin.elim0 idx }
    exact hRec n emptyState (by simp [emptyState])
  intro remaining
  induction remaining with
  | zero =>
      intro state hRem
      have hLenEq : state.entries.length = n := by
        have hLe := state.length_le
        omega
      refine ⟨state, ?_⟩
      apply Submodule.eq_top_of_finrank_eq
      rw [KrylovState.span, finrank_span_eq_card state.linIndep, Fintype.card_fin, hLenEq,
        Module.finrank_fin_fun]
  | succ rem ih =>
      intro state hRem
      by_cases hTop : state.span = ⊤
      · exact ⟨state, hTop⟩
      · have hExists : ∃ seed : Fin n → F, seed ∉ state.span := by
          by_contra hAll
          push Not at hAll
          apply hTop
          rw [eq_top_iff]
          intro vec _
          exact hAll vec
        rcases hExists with ⟨seed, hSeed⟩
        have hGt := state.extendChain_length_gt seed hSeed
        exact ih (state.extendChain seed hSeed) (by omega)

/-- Reorder a complete Krylov basis into non-last chain vectors (`Fin nonLastCount`) followed by
last chain vectors (`Fin lastCount`), producing a basis in which `endMap` has a strictly lower
triangular top-left block and an upper triangular bottom-right block. -/
private lemma exists_krylov_block_basis {F : Type*} [Field F] {n : ℕ}
    (endMap : (Fin n → F) →ₗ[F] (Fin n → F)) :
    ∃ (nonLastCount lastCount : ℕ)
      (basis : Module.Basis (Fin nonLastCount ⊕ Fin lastCount) F (Fin n → F)),
      (∀ row col : Fin nonLastCount, row ≤ col →
        LinearMap.toMatrix basis basis endMap (Sum.inl row) (Sum.inl col) = 0) ∧
      (∀ row col : Fin lastCount, col < row →
        LinearMap.toMatrix basis basis endMap (Sum.inr row) (Sum.inr col) = 0) := by
  classical
  rcases exists_complete_krylovState endMap with ⟨state, hSpanTop⟩
  let fullLen : ℕ := state.entries.length
  let origBasis : Module.Basis (Fin fullLen) F (Fin n → F) :=
    Module.Basis.mk state.linIndep (by
      rw [le_iff_eq_or_lt]
      left
      exact hSpanTop.symm)
  have hOrigBasisApply : ∀ idx : Fin fullLen, origBasis idx = state.entries[idx.val].1 := by
    intro idx
    simp [origBasis]
  let nonLastList : List (Fin fullLen) :=
    (List.finRange fullLen).filter fun idx => !state.entries[idx.val].2
  let lastList : List (Fin fullLen) :=
    (List.finRange fullLen).filter fun idx => state.entries[idx.val].2
  have hPairwiseFinRange : (List.finRange fullLen).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro first second hFirst hSecond hLt
    simpa [Fin.lt_def] using hLt
  have hNonLastSorted : nonLastList.Pairwise (· < ·) := hPairwiseFinRange.filter _
  have hLastSorted : lastList.Pairwise (· < ·) := hPairwiseFinRange.filter _
  have hNonLastNodup : nonLastList.Nodup := hNonLastSorted.imp ne_of_lt
  have hLastNodup : lastList.Nodup := hLastSorted.imp ne_of_lt
  have hDisjoint : List.Disjoint nonLastList lastList := by
    intro idx hInLeft hInRight
    simp only [nonLastList, lastList, List.mem_filter, List.mem_finRange, true_and,
      Bool.not_eq_true'] at hInLeft hInRight
    rw [hInLeft] at hInRight
    exact Bool.false_ne_true hInRight
  let toOrig : Fin nonLastList.length ⊕ Fin lastList.length → Fin fullLen
    | Sum.inl pos => nonLastList.get pos
    | Sum.inr pos => lastList.get pos
  have hToOrigInj : Function.Injective toOrig := by
    intro leftIdx rightIdx hEq
    cases leftIdx with
    | inl leftPos =>
        cases rightIdx with
        | inl rightPos =>
            congr 1
            exact hNonLastNodup.get_inj_iff.mp hEq
        | inr rightPos =>
            exfalso
            dsimp only [toOrig] at hEq
            exact hDisjoint (List.get_mem nonLastList leftPos) (hEq ▸ List.get_mem lastList rightPos)
    | inr leftPos =>
        cases rightIdx with
        | inl rightPos =>
            exfalso
            dsimp only [toOrig] at hEq
            exact hDisjoint (hEq ▸ List.get_mem nonLastList rightPos) (List.get_mem lastList leftPos)
        | inr rightPos =>
            congr 1
            exact hLastNodup.get_inj_iff.mp hEq
  have hToOrigSurj : Function.Surjective toOrig := by
    intro idx
    cases hFlag : state.entries[idx.val].2 with
    | false =>
        have hMem : idx ∈ nonLastList := by
          simp [nonLastList, hFlag]
        rcases List.mem_iff_get.mp hMem with ⟨pos, hPos⟩
        exact ⟨Sum.inl pos, hPos⟩
    | true =>
        have hMem : idx ∈ lastList := by
          simp [lastList, hFlag]
        rcases List.mem_iff_get.mp hMem with ⟨pos, hPos⟩
        exact ⟨Sum.inr pos, hPos⟩
  let perm : Fin nonLastList.length ⊕ Fin lastList.length ≃ Fin fullLen :=
    Equiv.ofBijective toOrig ⟨hToOrigInj, hToOrigSurj⟩
  let basis : Module.Basis (Fin nonLastList.length ⊕ Fin lastList.length) F (Fin n → F) :=
    origBasis.reindex perm.symm
  refine ⟨nonLastList.length, lastList.length, basis, ?_, ?_⟩
  · intro row col hLe
    rw [LinearMap.toMatrix_apply]
    have hBasisCol : basis (Sum.inl col) = origBasis (nonLastList.get col) := by
      simp [basis, perm, toOrig]
    rw [hBasisCol, hOrigBasisApply]
    have hColFlag : state.entries[(nonLastList.get col).val].2 = false := by
      have hMem := List.get_mem nonLastList col
      simp only [nonLastList, List.mem_filter, List.mem_finRange, true_and,
        Bool.not_eq_true'] at hMem
      exact hMem
    rcases state.step_nonLast (nonLastList.get col) hColFlag with ⟨hNext, hStepEq⟩
    rw [hStepEq, ← hOrigBasisApply ⟨(nonLastList.get col).val + 1, hNext⟩]
    have hReprBasis :
        basis.repr (origBasis ⟨(nonLastList.get col).val + 1, hNext⟩) =
          Finsupp.single (perm.symm ⟨(nonLastList.get col).val + 1, hNext⟩) (1 : F) := by
      have hEqBasis :
          origBasis ⟨(nonLastList.get col).val + 1, hNext⟩ =
            basis (perm.symm ⟨(nonLastList.get col).val + 1, hNext⟩) := by
        simp [basis]
      rw [hEqBasis, basis.repr_self]
    rw [hReprBasis, Finsupp.single_apply]
    split_ifs with hMatch
    · exfalso
      have hApplied := congrArg perm hMatch
      simp only [Equiv.apply_symm_apply] at hApplied
      have hValEq : (nonLastList.get col).val + 1 = (nonLastList.get row).val := by
        simpa [perm, toOrig] using congrArg Fin.val hApplied
      have hRowLeCol : (nonLastList.get row).val ≤ (nonLastList.get col).val := by
        rcases eq_or_lt_of_le hLe with rfl | hLt
        · exact le_rfl
        · exact Nat.le_of_lt ((List.pairwise_iff_get.mp hNonLastSorted) row col hLt)
      omega
    · rfl
  · intro row col hLt
    rw [LinearMap.toMatrix_apply]
    have hBasisCol : basis (Sum.inr col) = origBasis (lastList.get col) := by
      simp [basis, perm, toOrig]
    rw [hBasisCol, hOrigBasisApply]
    have hColFlag : state.entries[(lastList.get col).val].2 = true := by
      have hMem := List.get_mem lastList col
      simp only [lastList, List.mem_filter, List.mem_finRange, true_and] at hMem
      exact hMem
    have hInSpan := state.step_last (lastList.get col) hColFlag
    have hVanish :
        ∀ vec ∈ Submodule.span F (Set.range fun prev : Fin ((lastList.get col).val + 1) =>
            state.entries[prev.val].1),
          basis.repr vec (Sum.inr row) = 0 := by
      intro vec hVec
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hVec
      · rintro _ ⟨prev, rfl⟩
        dsimp only
        rw [← hOrigBasisApply ⟨prev.val, by omega⟩]
        have hEqBasis :
            origBasis ⟨prev.val, by omega⟩ = basis (perm.symm ⟨prev.val, by omega⟩) := by
          simp [basis]
        rw [hEqBasis, basis.repr_self, Finsupp.single_apply]
        split_ifs with hMatch
        · exfalso
          have hApplied := congrArg perm hMatch
          simp only [Equiv.apply_symm_apply] at hApplied
          have hValEq : prev.val = (lastList.get row).val := by
            simpa [perm, toOrig] using congrArg Fin.val hApplied
          have hColLtRow : (lastList.get col).val < (lastList.get row).val :=
            (List.pairwise_iff_get.mp hLastSorted) col row hLt
          omega
        · rfl
      · simp
      · intro leftVec rightVec _ _ hLeft hRight
        simp [hLeft, hRight]
      · intro scalar vec _ hZero
        simp [hZero]
    exact hVanish _ hInSpan

end KrylovBlockBasis

section MainResults

private lemma toMatrix_std_mulVecLin {F : Type*} [Field F] {n : ℕ}
    (mat : Matrix (Fin n) (Fin n) F) :
    LinearMap.toMatrix (Pi.basisFun F (Fin n)) (Pi.basisFun F (Fin n)) (Matrix.mulVecLin mat) =
      mat := by
  ext row col
  simp [Matrix.mulVec_single]

/-- **Albert-Muckenhoupt-Shoda Theorem**: over an arbitrary field `F` (any characteristic) and for
every `n : ℕ`, every trace-zero `n × n` matrix is a commutator `X * Y - Y * X`. -/
theorem exists_commutator_of_trace_eq_zero {F : Type*} [Field F] {n : ℕ}
    (mat : Matrix (Fin n) (Fin n) F) (hTrace : mat.trace = 0) :
    ∃ leftMat rightMat : Matrix (Fin n) (Fin n) F, leftMat * rightMat - rightMat * leftMat = mat := by
  let endMap : (Fin n → F) →ₗ[F] (Fin n → F) := Matrix.mulVecLin mat
  rcases exists_krylov_block_basis endMap with
    ⟨nonLastCount, lastCount, basis, hTopLeftStrict, hBottomRightUpper⟩
  let blockMat : Matrix (Fin nonLastCount ⊕ Fin lastCount) (Fin nonLastCount ⊕ Fin lastCount) F :=
    LinearMap.toMatrix basis basis endMap
  let topLeft : Matrix (Fin nonLastCount) (Fin nonLastCount) F := Matrix.toBlocks₁₁ blockMat
  let topRight : Matrix (Fin nonLastCount) (Fin lastCount) F := Matrix.toBlocks₁₂ blockMat
  let bottomLeft : Matrix (Fin lastCount) (Fin nonLastCount) F := Matrix.toBlocks₂₁ blockMat
  let bottomRight : Matrix (Fin lastCount) (Fin lastCount) F := Matrix.toBlocks₂₂ blockMat
  have hTopLeftLower : ∀ row col : Fin nonLastCount, row < col → topLeft row col = 0 :=
    fun row col hLt => hTopLeftStrict row col (le_of_lt hLt)
  have hTopLeftTrace : topLeft.trace = 0 := by
    simp only [Matrix.trace, Matrix.diag]
    apply Finset.sum_eq_zero
    intro idx _
    exact hTopLeftStrict idx idx le_rfl
  have hBlockTrace : blockMat.trace = 0 := by
    have hLinTrace : LinearMap.trace F (Fin n → F) endMap = blockMat.trace :=
      LinearMap.trace_eq_matrix_trace F basis endMap
    have hStdTrace : LinearMap.trace F (Fin n → F) endMap = mat.trace := by
      have hStd := LinearMap.trace_eq_matrix_trace F (Pi.basisFun F (Fin n)) endMap
      rwa [toMatrix_std_mulVecLin] at hStd
    rw [← hLinTrace, hStdTrace, hTrace]
  have hBottomRightTrace : bottomRight.trace = 0 := by
    have hSplitTrace : blockMat.trace = topLeft.trace + bottomRight.trace := by
      simp [Matrix.trace, Matrix.diag, topLeft, bottomRight, Matrix.toBlocks₁₁, Matrix.toBlocks₂₂]
    rw [hTopLeftTrace, zero_add] at hSplitTrace
    rw [← hSplitTrace, hBlockTrace]
  have hSolveTL := solveLowerShiftComm topLeft hTopLeftLower hTopLeftTrace
  rcases solveUpperShiftComm bottomRight hBottomRightUpper hBottomRightTrace with
    ⟨witnessBR, hSolveBR⟩
  rcases solveSylvesterLowerUpper topRight with ⟨witnessTR, hSolveTR⟩
  rcases solveSylvesterUpperLower bottomLeft with ⟨witnessBL, hSolveBL⟩
  let blockLeft : Matrix (Fin nonLastCount ⊕ Fin lastCount) (Fin nonLastCount ⊕ Fin lastCount) F :=
    Matrix.fromBlocks (lowerShift F nonLastCount) 0 0 (1 + upperShift F lastCount)
  let blockRight : Matrix (Fin nonLastCount ⊕ Fin lastCount) (Fin nonLastCount ⊕ Fin lastCount) F :=
    Matrix.fromBlocks (lowerShiftCommWitness topLeft) witnessTR witnessBL witnessBR
  have hBlockComm : blockLeft * blockRight - blockRight * blockLeft = blockMat := by
    have hDecomp : Matrix.fromBlocks topLeft topRight bottomLeft bottomRight = blockMat :=
      Matrix.fromBlocks_toBlocks blockMat
    rw [← hDecomp]
    have hIdCancel :
        (1 + upperShift F lastCount) * witnessBR - witnessBR * (1 + upperShift F lastCount) =
          bottomRight := by
      have hEq :
          (1 + upperShift F lastCount) * witnessBR - witnessBR * (1 + upperShift F lastCount) =
            upperShift F lastCount * witnessBR - witnessBR * upperShift F lastCount := by
        simp only [add_mul, mul_add, one_mul, mul_one]
        abel
      rw [hEq, hSolveBR]
    ext (row | row) (col | col)
    · simpa [blockLeft, blockRight, Matrix.fromBlocks_multiply] using
        congrArg (fun m => m row col) hSolveTL
    · simpa [blockLeft, blockRight, Matrix.fromBlocks_multiply] using
        congrArg (fun m => m row col) hSolveTR
    · simpa [blockLeft, blockRight, Matrix.fromBlocks_multiply] using
        congrArg (fun m => m row col) hSolveBL
    · simpa [blockLeft, blockRight, Matrix.fromBlocks_multiply] using
        congrArg (fun m => m row col) hIdCancel
  let equivEndToBlock :
      Module.End F (Fin n → F) ≃ₐ[F]
        Matrix (Fin nonLastCount ⊕ Fin lastCount) (Fin nonLastCount ⊕ Fin lastCount) F :=
    LinearMap.toMatrixAlgEquiv basis
  let equivEndToStd : Module.End F (Fin n → F) ≃ₐ[F] Matrix (Fin n) (Fin n) F :=
    LinearMap.toMatrixAlgEquiv (Pi.basisFun F (Fin n))
  let algIso :
      Matrix (Fin nonLastCount ⊕ Fin lastCount) (Fin nonLastCount ⊕ Fin lastCount) F ≃ₐ[F]
        Matrix (Fin n) (Fin n) F :=
    equivEndToBlock.symm.trans equivEndToStd
  refine ⟨algIso blockLeft, algIso blockRight, ?_⟩
  rw [← map_mul, ← map_mul, ← map_sub, hBlockComm]
  change equivEndToStd (equivEndToBlock.symm (equivEndToBlock endMap)) = mat
  rw [AlgEquiv.symm_apply_apply]
  exact toMatrix_std_mulVecLin mat

/-- If `leftMat` is singular, then every right multiple `leftMat * target` equals
`leftMat * (X * Y - Y * X)` for some matrices `X, Y`. -/
theorem exists_leftMul_commutator_of_not_isUnit {F : Type*} [Field F] {n : ℕ}
    (leftMat target : Matrix (Fin n) (Fin n) F) (hSingular : ¬ IsUnit leftMat) :
    ∃ xMat yMat : Matrix (Fin n) (Fin n) F,
      leftMat * (xMat * yMat - yMat * xMat) = leftMat * target := by
  have hDetZero : leftMat.det = 0 := by
    by_contra hDetNe
    exact hSingular ((Matrix.isUnit_iff_isUnit_det leftMat).mpr (isUnit_iff_ne_zero.mpr hDetNe))
  rcases Matrix.exists_mulVec_eq_zero_iff.mpr hDetZero with ⟨kerVec, hKerNe, hKerZero⟩
  have hExistsPivot : ∃ pivot : Fin n, kerVec pivot ≠ 0 := by
    by_contra hAllZero
    push Not at hAllZero
    exact hKerNe (funext hAllZero)
  rcases hExistsPivot with ⟨pivot, hPivotNe⟩
  let rankOne : Matrix (Fin n) (Fin n) F :=
    Matrix.of fun row col => if col = pivot then (kerVec pivot)⁻¹ * kerVec row else 0
  have hAnnihilate : leftMat * rankOne = 0 := by
    ext row col
    rw [Matrix.mul_apply, Matrix.zero_apply]
    by_cases hCol : col = pivot
    · subst hCol
      have hMul :
          (∑ idx : Fin n, leftMat row idx * rankOne idx col) =
            (kerVec col)⁻¹ * (leftMat *ᵥ kerVec) row := by
        simp only [rankOne, Matrix.of_apply, ↓reduceIte, Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro idx _
        ring
      rw [hMul, hKerZero, Pi.zero_apply, mul_zero]
    · apply Finset.sum_eq_zero
      intro idx _
      simp [rankOne, hCol]
  have hRankOneTrace : rankOne.trace = 1 := by
    simp only [Matrix.trace, Matrix.diag, rankOne, Matrix.of_apply]
    rw [Finset.sum_eq_single pivot]
    · simp [inv_mul_cancel₀ hPivotNe]
    · intro idx _ hNe
      simp [hNe]
    · intro hMem
      exact absurd (Finset.mem_univ _) hMem
  let shifted : Matrix (Fin n) (Fin n) F := target - target.trace • rankOne
  have hShiftedTrace : shifted.trace = 0 := by
    simp [shifted, Matrix.trace_sub, Matrix.trace_smul, hRankOneTrace]
  rcases exists_commutator_of_trace_eq_zero shifted hShiftedTrace with ⟨xMat, yMat, hComm⟩
  refine ⟨xMat, yMat, ?_⟩
  rw [hComm]
  simp [shifted, mul_sub, hAnnihilate]

end MainResults

end TruthMines.Results.MatrixGeneralizedCommutator
