module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import TruthMines.Results.LefschetzMatrixDeterminantDegree.Defs

/-!
# Factorial-Toeplitz Determinant and Strict Tie-Point Ratio

This module evaluates the determinant of the `size × size` factorial-Toeplitz matrix
`(row, col) ↦ 1 / (offset + row - col)!` (with `0` when `offset + row < col`) via factorial row
scaling and `Matrix.det_vandermonde`, and proves that at every tie point `S = 6 * shift + 3`
the product of the three factorial-Toeplitz block determinants strictly increases from `shift`
to `shift + 1`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.LefschetzMatrixDeterminantDegree

open Matrix Polynomial

universe u

/-- The `size × size` factorial-Toeplitz matrix with `(row, col)` entry
`((offset + row - col)! : F)⁻¹` when `col ≤ offset + row`, and `0` otherwise. -/
noncomputable def factorialToeplitz (F : Type u) [Field F] (offset size : ℕ) :
    Matrix (Fin size) (Fin size) F :=
  fun row col =>
    if (offset : ℤ) + (row.val : ℤ) - (col.val : ℤ) < 0 then 0
    else ((((offset : ℤ) + (row.val : ℤ) - (col.val : ℤ)).toNat.factorial : F)⁻¹)

/-- Product of the three positive rational factorial-Toeplitz block determinants (`TR`, `TL`, `BM`)
for parameter triple `(boundK, boundL, tailCount)` and block shift `shift`. -/
def blockDetRat (boundK boundL tailCount shift : ℕ) : ℚ :=
  (∏ idx ∈ Finset.range shift,
      ((idx.factorial : ℚ) / ((tailCount - shift + idx).factorial : ℚ))) *
    (∏ idx ∈ Finset.range (boundL - shift),
      ((idx.factorial : ℚ) / ((boundK + shift + idx).factorial : ℚ))) *
    (∏ idx ∈ Finset.range (boundL - tailCount + shift),
      ((idx.factorial : ℚ) / ((gapDelta boundK boundL - shift + idx).factorial : ℚ)))

section FactorialToeplitzProofs

variable {F : Type u} [Field F]

private lemma prod_sub_Ioi_eq_prod_factorial (size : ℕ) :
    ∏ row : Fin size, ∏ col ∈ Finset.Ioi row, ((col.val : F) - (row.val : F)) =
      ∏ idx : Fin size, (idx.val.factorial : F) := by
  induction size with
  | zero =>
    simp
  | succ size ih =>
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    have hApexEmpty : (Finset.Ioi (Fin.last size)).prod
        (fun col : Fin (size + 1) => ((col.val : F) - ((Fin.last size).val : F))) = 1 := by
      have hEmp : Finset.Ioi (Fin.last size) = ∅ := by
        ext col
        simp only [Finset.mem_Ioi, Finset.notMem_empty, iff_false, not_lt]
        exact Fin.le_last col
      rw [hEmp, Finset.prod_empty]
    rw [hApexEmpty, mul_one]
    have hSplit :
        ∀ row : Fin size,
          ∏ col ∈ Finset.Ioi row.castSucc, ((col.val : F) - (row.castSucc.val : F)) =
            (∏ col ∈ Finset.Ioi row, ((col.val : F) - (row.val : F))) *
              ((size : F) - (row.val : F)) := by
      intro row
      have hMemApex : Fin.last size ∈ Finset.Ioi row.castSucc :=
        Finset.mem_Ioi.mpr (Fin.castSucc_lt_last row)
      rw [← Finset.mul_prod_erase _ _ hMemApex, mul_comm]
      congr 1
      symm
      refine Finset.prod_bij (fun col _ => col.castSucc) ?_ ?_ ?_ ?_
      · intro col hMem
        exact Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last col,
          Finset.mem_Ioi.mpr (Fin.castSucc_lt_castSucc_iff.mpr (Finset.mem_Ioi.mp hMem))⟩
      · intro colA _ colB _ hEq
        exact Fin.castSucc_injective _ hEq
      · intro col hMem
        rcases Finset.mem_erase.mp hMem with ⟨hNeApex, hGt⟩
        obtain ⟨predCol, rfl⟩ := Fin.exists_castSucc_eq.mpr hNeApex
        exact ⟨predCol, Finset.mem_Ioi.mpr (Fin.castSucc_lt_castSucc_iff.mp (Finset.mem_Ioi.mp hGt)),
          rfl⟩
      · intro col _
        rfl
    simp_rw [hSplit]
    rw [Finset.prod_mul_distrib, ih]
    congr 1
    have hFacProd :
        ∏ row : Fin size, ((size : F) - (row.val : F)) = (size.factorial : F) := by
      rw [Fin.prod_univ_eq_prod_range (fun idx => (size : F) - (idx : F))]
      rw [← Finset.prod_range_reflect]
      have hRewrite :
          ∏ idx ∈ Finset.range size, ((size : F) - ((size - 1 - idx : ℕ) : F)) =
            ∏ idx ∈ Finset.range size, ((idx + 1 : ℕ) : F) := by
        refine Finset.prod_congr rfl fun idx hMem => ?_
        have hLt : idx < size := Finset.mem_range.mp hMem
        have hNat : (size - 1 - idx) + (idx + 1) = size := by omega
        have hCast : ((size - 1 - idx : ℕ) : F) + ((idx + 1 : ℕ) : F) = (size : F) := by
          rw [← Nat.cast_add, hNat]
        exact (eq_sub_of_add_eq' hCast).symm
      rw [hRewrite, ← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
    simpa [Fin.val_last] using hFacProd

theorem det_factorialToeplitz [CharZero F] (offset size : ℕ) :
    (factorialToeplitz F offset size).det =
      ∏ idx : Fin size, ((idx.val.factorial : F) / ((offset + idx.val).factorial : F)) := by
  let rowScale : Fin size → F := fun row => ((offset + row.val).factorial : F)
  let basisChange : Matrix (Fin size) (Fin size) F :=
    fun degIdx colIdx => (descPochhammer F colIdx.val).coeff degIdx.val
  let nodes : Fin size → F := fun row => ((offset + row.val : ℕ) : F)
  have hBasisUpper : basisChange.IsUpperTriangular := by
    intro row col hLt
    dsimp [basisChange]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by
      rw [descPochhammer_natDegree]
      exact hLt)
  have hBasisDet : basisChange.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hBasisUpper]
    refine Finset.prod_eq_one fun idx _ => ?_
    dsimp [basisChange]
    have hMonic := (monic_descPochhammer F idx.val).leadingCoeff
    rw [Polynomial.leadingCoeff, descPochhammer_natDegree] at hMonic
    exact hMonic
  have hMatEq :
      Matrix.diagonal rowScale * factorialToeplitz F offset size =
        Matrix.vandermonde nodes * basisChange := by
    ext row col
    rw [Matrix.diagonal_mul, Matrix.mul_apply]
    have hRhs :
        ∑ degIdx : Fin size, Matrix.vandermonde nodes row degIdx * basisChange degIdx col =
          (descPochhammer F col.val).eval (nodes row) := by
      rw [Polynomial.eval_eq_sum_range' (n := size) (by
        rw [descPochhammer_natDegree]
        exact col.isLt)]
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun degIdx _ => ?_
      simp [Matrix.vandermonde_apply, basisChange, mul_comm]
    rw [hRhs]
    dsimp only [nodes, rowScale, factorialToeplitz]
    rw [descPochhammer_eval_eq_descFactorial]
    by_cases hLt : offset + row.val < col.val
    · have hNeg : (offset : ℤ) + (row.val : ℤ) - (col.val : ℤ) < 0 := by omega
      simp [hNeg, Nat.descFactorial_eq_zero_iff_lt.mpr hLt]
    · have hLe : col.val ≤ offset + row.val := Nat.le_of_not_lt hLt
      have hNotNeg : ¬ (offset : ℤ) + (row.val : ℤ) - (col.val : ℤ) < 0 := by omega
      have hToNat : ((offset : ℤ) + (row.val : ℤ) - (col.val : ℤ)).toNat = offset + row.val - col.val := by
        omega
      simp only [hNotNeg, ↓reduceIte, hToNat]
      have hDenNe : ((offset + row.val - col.val).factorial : F) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [mul_inv_eq_iff_eq_mul₀ hDenNe]
      have hDescChoose := Nat.descFactorial_eq_factorial_mul_choose (offset + row.val) col.val
      have hChooseFac := Nat.choose_mul_factorial_mul_factorial hLe
      have hNatId :
          (offset + row.val).factorial =
            (offset + row.val).descFactorial col.val * (offset + row.val - col.val).factorial := by
        rw [hDescChoose]
        linarith [show col.val.factorial * (offset + row.val).choose col.val *
            (offset + row.val - col.val).factorial =
            (offset + row.val).choose col.val * (offset + row.val - col.val).factorial *
              col.val.factorial by ring]
      exact_mod_cast hNatId
  have hDetEq := congr_arg Matrix.det hMatEq
  rw [Matrix.det_mul, Matrix.det_diagonal, Matrix.det_mul, hBasisDet, mul_one,
    Matrix.det_vandermonde] at hDetEq
  have hVandEq :
      ∏ row : Fin size, ∏ col ∈ Finset.Ioi row, (nodes col - nodes row) =
        ∏ idx : Fin size, (idx.val.factorial : F) := by
    have hSub :
        ∀ row col : Fin size, nodes col - nodes row = (col.val : F) - (row.val : F) := by
      intro row col
      simp only [nodes, Nat.cast_add]
      ring
    simp_rw [hSub]
    exact prod_sub_Ioi_eq_prod_factorial size
  rw [hVandEq] at hDetEq
  have hScaleNe : (∏ idx : Fin size, rowScale idx) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun idx _ => ?_
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [Finset.prod_div_distrib]
  exact eq_div_of_mul_eq hScaleNe (by simpa [mul_comm] using hDetEq)

lemma blockDetRat_pos (boundK boundL tailCount shift : ℕ) :
    0 < blockDetRat boundK boundL tailCount shift := by
  unfold blockDetRat
  refine mul_pos (mul_pos ?_ ?_) ?_ <;>
    exact Finset.prod_pos fun idx _ =>
      div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))

private lemma prod_factorial_shift_left (base count : ℕ) :
    ∏ idx ∈ Finset.range (count + 1), ((base + idx).factorial : ℚ) =
      (base.factorial : ℚ) * ∏ idx ∈ Finset.range count, ((base + 1 + idx).factorial : ℚ) := by
  rw [Finset.prod_range_succ']
  simp only [add_zero, mul_comm (base.factorial : ℚ)]
  congr 1
  refine Finset.prod_congr rfl fun idx _ => ?_
  congr 2
  omega

private lemma prod_range_consec_factorial (start len : ℕ) :
    (start.factorial : ℕ) * ∏ idx ∈ Finset.range len, (start + 1 + idx) =
      (start + len).factorial := by
  induction len with
  | zero =>
    simp
  | succ len ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, show start + (len + 1) = (start + len) + 1 by omega,
      Nat.factorial_succ]
    ring

private lemma prod_range_desc_factorial (start len : ℕ) :
    (start.factorial : ℕ) * ∏ idx ∈ Finset.range len, (start + len - idx) =
      (start + len).factorial := by
  rw [← Finset.prod_range_reflect]
  have hEq :
      ∏ idx ∈ Finset.range len, (start + len - (len - 1 - idx)) =
        ∏ idx ∈ Finset.range len, (start + 1 + idx) := by
    refine Finset.prod_congr rfl fun idx hMem => ?_
    have hLt : idx < len := Finset.mem_range.mp hMem
    omega
  rw [hEq]
  exact prod_range_consec_factorial start len

private lemma prod_range_paired_factorial (start halfLen : ℕ) :
    (start.factorial : ℕ) *
        ∏ idx ∈ Finset.range halfLen, ((start + 1 + idx) * (start + 2 * halfLen - idx)) =
      (start + 2 * halfLen).factorial := by
  rw [Finset.prod_mul_distrib, ← mul_assoc, prod_range_consec_factorial]
  have hShift :
      ∏ idx ∈ Finset.range halfLen, (start + 2 * halfLen - idx) =
        ∏ idx ∈ Finset.range halfLen, ((start + halfLen) + halfLen - idx) := by
    refine Finset.prod_congr rfl fun idx _ => ?_
    omega
  rw [hShift, prod_range_desc_factorial]
  congr 1
  omega

/-- At every tie point `S = 6 * shift + 3` under the `(K, L)`-conditions, the block-determinant
product strictly increases from `shift` to `shift + 1`. -/
theorem blockDetRat_lt_succ
    (boundK boundL tailCount shift : ℕ)
    (hK : 1 ≤ boundK) (hTail : 1 ≤ tailCount)
    (hLower : boundK + tailCount ≤ boundL) (hUpper : boundL ≤ 2 * boundK)
    (hTie : linearSlope boundK boundL tailCount = 6 * (shift : ℤ) + 3) :
    blockDetRat boundK boundL tailCount shift <
      blockDetRat boundK boundL tailCount (shift + 1) := by
  set delta := gapDelta boundK boundL
  have hDeltaDef : delta = boundL - boundK := rfl
  have hDeltaGe : tailCount ≤ delta := by omega
  have hDeltaLe : delta ≤ boundK := by omega
  have hSlopeEq : (delta : ℤ) - (boundK : ℤ) + 2 * (tailCount : ℤ) = 6 * (shift : ℤ) + 3 := by
    dsimp [linearSlope] at hTie
    omega
  have hPairCountPos : 1 ≤ tailCount - 1 - 2 * shift := by omega
  set pairCount := tailCount - 1 - 2 * shift
  have hPairCountDef : pairCount = tailCount - 1 - 2 * shift := rfl
  have hShiftSuccLe : shift + 1 ≤ tailCount := by omega
  have hShiftSuccLeL : shift + 1 ≤ boundL := by omega
  have hShiftSuccLeDelta : shift + 1 ≤ delta := by omega
  -- Exact rational ratio between `blockDetRat (shift + 1)` and `blockDetRat shift`.
  have hTrRatio :
      (∏ idx ∈ Finset.range (shift + 1),
          ((idx.factorial : ℚ) / ((tailCount - (shift + 1) + idx).factorial : ℚ))) =
        (∏ idx ∈ Finset.range shift,
          ((idx.factorial : ℚ) / ((tailCount - shift + idx).factorial : ℚ))) *
        ((shift.factorial : ℚ) / ((tailCount - 1 - shift).factorial : ℚ)) := by
    simp only [Finset.prod_div_distrib]
    rw [Finset.prod_range_succ (fun idx => (idx.factorial : ℚ)) shift]
    have hDen :
        ∏ idx ∈ Finset.range (shift + 1), ((tailCount - (shift + 1) + idx).factorial : ℚ) =
          ((tailCount - 1 - shift).factorial : ℚ) *
            ∏ idx ∈ Finset.range shift, ((tailCount - shift + idx).factorial : ℚ) := by
      rw [show tailCount - (shift + 1) = tailCount - 1 - shift by omega,
        prod_factorial_shift_left]
      congr 1
      refine Finset.prod_congr rfl fun idx _ => ?_
      congr 2
      omega
    rw [hDen]
    ring
  have hTlRatio :
      (∏ idx ∈ Finset.range (boundL - (shift + 1)),
          ((idx.factorial : ℚ) / ((boundK + (shift + 1) + idx).factorial : ℚ))) =
        (∏ idx ∈ Finset.range (boundL - shift),
          ((idx.factorial : ℚ) / ((boundK + shift + idx).factorial : ℚ))) *
        (((boundK + shift).factorial : ℚ) / ((boundL - 1 - shift).factorial : ℚ)) := by
    simp only [Finset.prod_div_distrib]
    have hSubSucc : boundL - shift = (boundL - (shift + 1)) + 1 := by omega
    rw [hSubSucc, Finset.prod_range_succ (fun idx => (idx.factorial : ℚ)),
      prod_factorial_shift_left (boundK + shift)]
    have hTopEq : boundL - (shift + 1) = boundL - 1 - shift := by omega
    have hDenEq :
        ∏ idx ∈ Finset.range (boundL - (shift + 1)), ((boundK + shift + 1 + idx).factorial : ℚ) =
          ∏ idx ∈ Finset.range (boundL - (shift + 1)),
            ((boundK + (shift + 1) + idx).factorial : ℚ) := by
      refine Finset.prod_congr rfl fun idx _ => ?_
      rw [add_assoc boundK shift 1]
    rw [hDenEq, hTopEq]
    have hFacA : ((boundL - 1 - shift).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hFacB : ((boundK + shift).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hDenNe :
        (∏ idx ∈ Finset.range (boundL - 1 - shift),
          ((boundK + (shift + 1) + idx).factorial : ℚ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hFacA, hFacB, hDenNe]
  have hBmRatio :
      (∏ idx ∈ Finset.range (boundL - tailCount + (shift + 1)),
          ((idx.factorial : ℚ) / ((delta - (shift + 1) + idx).factorial : ℚ))) =
        (∏ idx ∈ Finset.range (boundL - tailCount + shift),
          ((idx.factorial : ℚ) / ((delta - shift + idx).factorial : ℚ))) *
        (((boundL - tailCount + shift).factorial : ℚ) / ((delta - 1 - shift).factorial : ℚ)) := by
    simp only [Finset.prod_div_distrib]
    have hAddSucc : boundL - tailCount + (shift + 1) = (boundL - tailCount + shift) + 1 := by omega
    rw [hAddSucc, Finset.prod_range_succ (fun idx => (idx.factorial : ℚ)),
      show delta - (shift + 1) = delta - 1 - shift by omega, prod_factorial_shift_left]
    have hDenEq :
        ∏ idx ∈ Finset.range (boundL - tailCount + shift),
            ((delta - 1 - shift + 1 + idx).factorial : ℚ) =
          ∏ idx ∈ Finset.range (boundL - tailCount + shift),
            ((delta - shift + idx).factorial : ℚ) := by
      refine Finset.prod_congr rfl fun idx _ => ?_
      congr 2
      omega
    rw [hDenEq]
    ring
  have hFullRatio :
      blockDetRat boundK boundL tailCount (shift + 1) =
        blockDetRat boundK boundL tailCount shift *
          (((shift.factorial : ℚ) * ((boundK + shift).factorial : ℚ) *
              ((boundL - tailCount + shift).factorial : ℚ)) /
            (((tailCount - 1 - shift).factorial : ℚ) * ((boundL - 1 - shift).factorial : ℚ) *
              ((delta - 1 - shift).factorial : ℚ))) := by
    unfold blockDetRat
    rw [hTrRatio, hTlRatio, hBmRatio]
    ring
  rw [hFullRatio]
  refine lt_mul_of_one_lt_right (blockDetRat_pos boundK boundL tailCount shift) ?_
  rw [one_lt_div (by positivity)]
  -- Prove the strict factorial inequality in `ℕ` via the `pairCount`-factor pairing with sum `boundL`.
  suffices hNatLt :
      (tailCount - 1 - shift).factorial * (boundL - 1 - shift).factorial *
          (delta - 1 - shift).factorial <
        shift.factorial * (boundK + shift).factorial * (boundL - tailCount + shift).factorial by
    exact_mod_cast hNatLt
  have hNumFac :
      (delta - 1 - shift).factorial *
          ∏ idx ∈ Finset.range pairCount,
            ((delta - shift + idx) * (boundK + shift - idx)) =
        (boundK + shift).factorial := by
    have hSum : (delta - 1 - shift) + 2 * pairCount = boundK + shift := by omega
    have hBase := prod_range_paired_factorial (delta - 1 - shift) pairCount
    rw [hSum] at hBase
    rw [← hBase]
    congr 1
    refine Finset.prod_congr rfl fun idx _ => ?_
    congr 1
    omega
  have hDenFacLeft :
      shift.factorial * ∏ idx ∈ Finset.range pairCount, (shift + 1 + idx) =
        (tailCount - 1 - shift).factorial := by
    have hSum : shift + pairCount = tailCount - 1 - shift := by omega
    simpa [hSum] using prod_range_consec_factorial shift pairCount
  have hDenFacRight :
      (boundL - tailCount + shift).factorial *
          ∏ idx ∈ Finset.range pairCount, (boundL - 1 - shift - idx) =
        (boundL - 1 - shift).factorial := by
    have hSum : (boundL - tailCount + shift) + pairCount = boundL - 1 - shift := by omega
    simpa [hSum] using prod_range_desc_factorial (boundL - tailCount + shift) pairCount
  have hProdStrict :
      ∏ idx ∈ Finset.range pairCount, ((shift + 1 + idx) * (boundL - 1 - shift - idx)) <
        ∏ idx ∈ Finset.range pairCount, ((delta - shift + idx) * (boundK + shift - idx)) := by
    have hProdStrictZ :
        (∏ idx ∈ Finset.range pairCount,
          (((shift + 1 + idx) * (boundL - 1 - shift - idx) : ℕ) : ℤ)) <
        (∏ idx ∈ Finset.range pairCount,
          (((delta - shift + idx) * (boundK + shift - idx) : ℕ) : ℤ)) := by
      apply Finset.prod_lt_prod_of_nonempty₀
      · intro idx hMem
        have hIdxLt : idx < pairCount := Finset.mem_range.mp hMem
        have hIdxLt' : idx < tailCount - 1 - 2 * shift := by
          simpa [hPairCountDef] using hIdxLt
        have hFirstPos : 0 < shift + 1 + idx := by omega
        have hSecondPos : 0 < boundL - 1 - shift - idx := by omega
        exact_mod_cast (Nat.mul_pos hFirstPos hSecondPos)
      · intro idx hMem
        have hIdxLt : idx < pairCount := Finset.mem_range.mp hMem
        have hTermLt :
            ((shift + 1 + idx : ℤ) * (boundL - 1 - shift - idx : ℤ)) <
              ((delta - shift + idx : ℤ) * (boundK + shift - idx : ℤ) : ℤ) := by
          have hDiff :
              ((delta - shift + idx : ℤ) * (boundK + shift - idx : ℤ)) -
                ((shift + 1 + idx : ℤ) * (boundL - 1 - shift - idx : ℤ)) =
              ((delta : ℤ) - 2 * (shift : ℤ) - 1) * ((boundK : ℤ) - 1 - 2 * (idx : ℤ)) := by
            have hL : (boundL : ℤ) = (boundK : ℤ) + (delta : ℤ) := by omega
            rw [hL]
            ring
          have hFacPosA : (0 : ℤ) < (delta : ℤ) - 2 * (shift : ℤ) - 1 := by omega
          have hFacPosB : (0 : ℤ) < (boundK : ℤ) - 1 - 2 * (idx : ℤ) := by omega
          nlinarith
        have hIntLt :
            (((shift + 1 + idx) * (boundL - 1 - shift - idx) : ℕ) : ℤ) <
              (((delta - shift + idx) * (boundK + shift - idx) : ℕ) : ℤ) := by
          rw [Nat.cast_mul, Nat.cast_mul]
          have hSubA : ((boundL - 1 - shift - idx : ℕ) : ℤ) =
              (boundL : ℤ) - 1 - (shift : ℤ) - (idx : ℤ) := by omega
          have hSubB : ((delta - shift + idx : ℕ) : ℤ) =
              (delta : ℤ) - (shift : ℤ) + (idx : ℤ) := by omega
          have hSubC : ((boundK + shift - idx : ℕ) : ℤ) =
              (boundK : ℤ) + (shift : ℤ) - (idx : ℤ) := by omega
          rw [hSubA, hSubB, hSubC]
          push_cast
          exact hTermLt
        exact hIntLt
      · exact ⟨0, Finset.mem_range.mpr (by omega)⟩
    exact_mod_cast hProdStrictZ
  have hCommonPos :
      0 < shift.factorial * (boundL - tailCount + shift).factorial *
        (delta - 1 - shift).factorial := by
    positivity
  have hMulLt := Nat.mul_lt_mul_of_pos_left hProdStrict hCommonPos
  have hLhsEq :
      shift.factorial * (boundL - tailCount + shift).factorial * (delta - 1 - shift).factorial *
          ∏ idx ∈ Finset.range pairCount, ((shift + 1 + idx) * (boundL - 1 - shift - idx)) =
        (tailCount - 1 - shift).factorial * (boundL - 1 - shift).factorial *
          (delta - 1 - shift).factorial := by
    rw [Finset.prod_mul_distrib]
    calc
      shift.factorial * (boundL - tailCount + shift).factorial * (delta - 1 - shift).factorial *
            ((∏ idx ∈ Finset.range pairCount, (shift + 1 + idx)) *
              ∏ idx ∈ Finset.range pairCount, (boundL - 1 - shift - idx))
          = (shift.factorial * ∏ idx ∈ Finset.range pairCount, (shift + 1 + idx)) *
            ((boundL - tailCount + shift).factorial *
              ∏ idx ∈ Finset.range pairCount, (boundL - 1 - shift - idx)) *
            (delta - 1 - shift).factorial := by ring
      _ = (tailCount - 1 - shift).factorial * (boundL - 1 - shift).factorial *
            (delta - 1 - shift).factorial := by rw [hDenFacLeft, hDenFacRight]
  have hRhsEq :
      shift.factorial * (boundL - tailCount + shift).factorial * (delta - 1 - shift).factorial *
          ∏ idx ∈ Finset.range pairCount, ((delta - shift + idx) * (boundK + shift - idx)) =
        shift.factorial * (boundK + shift).factorial * (boundL - tailCount + shift).factorial := by
    calc
      shift.factorial * (boundL - tailCount + shift).factorial * (delta - 1 - shift).factorial *
            ∏ idx ∈ Finset.range pairCount, ((delta - shift + idx) * (boundK + shift - idx))
          = shift.factorial *
            ((delta - 1 - shift).factorial *
              ∏ idx ∈ Finset.range pairCount, ((delta - shift + idx) * (boundK + shift - idx))) *
            (boundL - tailCount + shift).factorial := by ring
      _ = shift.factorial * (boundK + shift).factorial * (boundL - tailCount + shift).factorial := by
        rw [hNumFac]
  rw [hLhsEq, hRhsEq] at hMulLt
  exact hMulLt

end FactorialToeplitzProofs

end TruthMines.Results.LefschetzMatrixDeterminantDegree
