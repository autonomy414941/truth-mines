module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import TruthMines.Results.LefschetzMatrixDeterminantDegree.FactorialToeplitz
public import TruthMines.Results.LefschetzMatrixDeterminantDegree.PascalReduction

/-!
# Exact Universal Determinant Degree Theorem

This module proves that for every characteristic-zero field `F`, every valid triple
`(boundK, boundL, tailCount)` satisfying the `(K, L)`-conditions
`1 ≤ boundK ∧ 1 ≤ tailCount ∧ boundK + tailCount ≤ boundL ∧ boundL ≤ 2 * boundK`,
and every parity `parity : Bool`, the polynomial determinant
`(lefschetzMatrix F boundK boundL tailCount parity).det` is nonzero and has exact degree
`exactDetDegree boundK boundL tailCount`.

The proof combines:
1. A general weighted polynomial-matrix determinant degree engine (`det_coeff_of_weighted_bound`)
   coupled with `X ↦ X ^ scale` substitution (`scale = 8` for non-tie regimes, `scale = 1` for
   tie regimes `S ≥ 3` with `S ≡ 3 (mod 6)`, i.e., `S = 6 * shift + 3` for `shift : ℕ`).
2. The `QuadBlock` four-block partition (`topRight`, `topLeft`, `botMid`, `botRight`) and a
   unified block-triangular determinant theorem reducing all four blocks to `blockDetRat`.
3. In non-tie regimes, strict off-diagonal inequalities make the leading matrix block-diagonal
   with determinant `± blockDetRat shift ≠ 0`.
4. In tie regimes `S = 6 * shift + 3`, splitting column `2 * boundL - tailCount + shift` by
   linearity yields a lower block-triangular matrix at `shift` plus an upper block-triangular
   matrix at `shift + 1`, whose determinant is `± blockDetRat shift ± blockDetRat (shift + 1) ≠ 0`
   by `blockDetRat_lt_succ`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.LefschetzMatrixDeterminantDegree

open Polynomial Matrix

universe u

section WeightedDetEngine

variable {F : Type u} [Field F]

/-- Leading coefficient of a polynomial product under per-factor degree bounds. -/
lemma coeff_prod_of_bound {ι : Type*} (idxSet : Finset ι)
    (polyFn : ι → Polynomial F) (degBound : ι → ℕ)
    (hBound : ∀ idx ∈ idxSet, ∀ degIdx, degBound idx < degIdx → (polyFn idx).coeff degIdx = 0) :
    (∀ degIdx, (∑ idx ∈ idxSet, degBound idx) < degIdx →
        (∏ idx ∈ idxSet, polyFn idx).coeff degIdx = 0) ∧
    (∏ idx ∈ idxSet, polyFn idx).coeff (∑ idx ∈ idxSet, degBound idx) =
      ∏ idx ∈ idxSet, (polyFn idx).coeff (degBound idx) := by
  classical
  induction idxSet using Finset.induction_on with
  | empty =>
    refine ⟨fun degIdx hGt => ?_, by simp⟩
    simp only [Finset.sum_empty] at hGt
    simp [Polynomial.coeff_one, Nat.ne_of_gt hGt]
  | @insert head tail hNotMem ih =>
    have hTail := ih (fun idx hMem => hBound idx (Finset.mem_insert_of_mem hMem))
    have hHead := hBound head (Finset.mem_insert_self head tail)
    rw [Finset.sum_insert hNotMem, Finset.prod_insert hNotMem, Finset.prod_insert hNotMem]
    refine ⟨?_, ?_⟩
    · intro degIdx hGt
      rw [Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun pair hMem => ?_
      have hAdd : pair.1 + pair.2 = degIdx := Finset.mem_antidiagonal.mp hMem
      by_cases hLeft : degBound head < pair.1
      · rw [hHead pair.1 hLeft, zero_mul]
      · have hRight : ∑ idx ∈ tail, degBound idx < pair.2 := by omega
        rw [hTail.1 pair.2 hRight, mul_zero]
    · rw [Polynomial.coeff_mul]
      have hTargetMem :
          (degBound head, ∑ idx ∈ tail, degBound idx) ∈
            Finset.antidiagonal (degBound head + ∑ idx ∈ tail, degBound idx) :=
        Finset.mem_antidiagonal.mpr rfl
      rw [Finset.sum_eq_single (degBound head, ∑ idx ∈ tail, degBound idx)]
      · rw [hTail.2]
      · intro pair hMem hNe
        have hAdd : pair.1 + pair.2 = degBound head + ∑ idx ∈ tail, degBound idx :=
          Finset.mem_antidiagonal.mp hMem
        by_cases hLeft : degBound head < pair.1
        · rw [hHead pair.1 hLeft, zero_mul]
        · by_cases hRight : ∑ idx ∈ tail, degBound idx < pair.2
          · rw [hTail.1 pair.2 hRight, mul_zero]
          · exfalso
            apply hNe
            exact Prod.ext (by omega) (by omega)
      · intro hAbs
        exact False.elim (hAbs hTargetMem)

/-- Scalar leading-coefficient matrix extracted from a polynomial matrix and integer row/column
weights. -/
noncomputable def weightedLeadMatrix {dim : ℕ}
    (polyMat : Matrix (Fin dim) (Fin dim) (Polynomial F))
    (rowW colW : Fin dim → ℤ) : Matrix (Fin dim) (Fin dim) F :=
  fun row col =>
    if 0 ≤ rowW row + colW col then
      (polyMat row col).coeff (rowW row + colW col).toNat
    else 0

lemma det_coeff_of_weighted_bound {dim : ℕ}
    (polyMat : Matrix (Fin dim) (Fin dim) (Polynomial F))
    (rowW colW : Fin dim → ℤ) (totDeg : ℕ)
    (hTot : (totDeg : ℤ) = (∑ row : Fin dim, rowW row) + ∑ col : Fin dim, colW col)
    (hEntry : ∀ row col : Fin dim,
      (rowW row + colW col < 0 → polyMat row col = 0) ∧
      (0 ≤ rowW row + colW col →
        ∀ degIdx, (rowW row + colW col).toNat < degIdx → (polyMat row col).coeff degIdx = 0)) :
    (∀ degIdx, totDeg < degIdx → polyMat.det.coeff degIdx = 0) ∧
    polyMat.det.coeff totDeg = (weightedLeadMatrix polyMat rowW colW).det := by
  have hPerm :
      ∀ perm : Equiv.Perm (Fin dim),
        (∀ degIdx, totDeg < degIdx →
            (∏ row : Fin dim, polyMat (perm row) row).coeff degIdx = 0) ∧
        (∏ row : Fin dim, polyMat (perm row) row).coeff totDeg =
          ∏ row : Fin dim, weightedLeadMatrix polyMat rowW colW (perm row) row := by
    intro perm
    by_cases hNeg : ∃ row : Fin dim, rowW (perm row) + colW row < 0
    · rcases hNeg with ⟨badRow, hBad⟩
      have hPolyNil : polyMat (perm badRow) badRow = 0 := (hEntry _ _).1 hBad
      have hLeadNil : weightedLeadMatrix polyMat rowW colW (perm badRow) badRow = 0 := by
        simp [weightedLeadMatrix, not_le.mpr hBad]
      have hProdPoly : ∏ row : Fin dim, polyMat (perm row) row = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ badRow) hPolyNil
      have hProdLead :
          ∏ row : Fin dim, weightedLeadMatrix polyMat rowW colW (perm row) row = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ badRow) hLeadNil
      simp [hProdPoly, hProdLead]
    · push Not at hNeg
      let degBound : Fin dim → ℕ := fun row => (rowW (perm row) + colW row).toNat
      have hSumEq : ∑ row : Fin dim, degBound row = totDeg := by
        have hIntEq : ((∑ row : Fin dim, degBound row : ℕ) : ℤ) = (totDeg : ℤ) := by
          rw [Nat.cast_sum]
          calc
            ∑ row : Fin dim, (degBound row : ℤ)
                = ∑ row : Fin dim, (rowW (perm row) + colW row) := by
                  refine Finset.sum_congr rfl fun row _ => Int.toNat_of_nonneg (hNeg row)
            _ = (∑ row : Fin dim, rowW (perm row)) + ∑ row : Fin dim, colW row :=
                  Finset.sum_add_distrib
            _ = (∑ row : Fin dim, rowW row) + ∑ col : Fin dim, colW col := by
                  rw [Equiv.sum_comp perm rowW]
            _ = (totDeg : ℤ) := hTot.symm
        exact_mod_cast hIntEq
      have hRes := coeff_prod_of_bound (Finset.univ : Finset (Fin dim))
        (fun row => polyMat (perm row) row) degBound
        (fun row _ => (hEntry (perm row) row).2 (hNeg row))
      rw [hSumEq] at hRes
      refine ⟨hRes.1, ?_⟩
      rw [hRes.2]
      refine Finset.prod_congr rfl fun row _ => ?_
      simp [weightedLeadMatrix, hNeg row, degBound]
  refine ⟨?_, ?_⟩
  · intro degIdx hGt
    rw [Matrix.det_apply, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun perm _ => ?_
    rw [Polynomial.coeff_smul, (hPerm perm).1 degIdx hGt, smul_zero]
  · rw [Matrix.det_apply, Matrix.det_apply, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun perm _ => ?_
    rw [Polynomial.coeff_smul, (hPerm perm).2]

lemma coeff_comp_X_pow (poly : Polynomial F) (scale : ℕ) (hScale : 0 < scale) (degIdx : ℕ) :
    (poly.comp (Polynomial.X ^ scale)).coeff degIdx =
      if scale ∣ degIdx then poly.coeff (degIdx / scale) else 0 := by
  conv_lhs => rw [poly.as_sum_support_C_mul_X_pow]
  rw [Polynomial.sum_comp, Polynomial.finsetSum_coeff]
  have hTerm :
      ∀ deg ∈ poly.support,
        ((Polynomial.C (poly.coeff deg) * Polynomial.X ^ deg).comp (Polynomial.X ^ scale)).coeff
            degIdx =
          if degIdx = scale * deg then poly.coeff deg else 0 := by
    intro deg _
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      ← pow_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hTerm]
  by_cases hDiv : scale ∣ degIdx
  · rcases hDiv with ⟨quotVal, hQuot⟩
    have hDivEq : degIdx / scale = quotVal := by
      rw [hQuot, Nat.mul_div_cancel_left quotVal hScale]
    simp only [show scale ∣ degIdx from ⟨quotVal, hQuot⟩, ↓reduceIte, hDivEq]
    by_cases hMem : quotVal ∈ poly.support
    · rw [Finset.sum_eq_single quotVal]
      · simp [hQuot]
      · intro deg _ hNe
        have hNeMul : degIdx ≠ scale * deg := by
          intro hEq
          apply hNe
          exact Nat.eq_of_mul_eq_mul_left hScale (hEq.symm.trans hQuot)
        simp [hNeMul]
      · intro hAbs
        exact False.elim (hAbs hMem)
    · have hCoeffNil : poly.coeff quotVal = 0 := Polynomial.notMem_support_iff.mp hMem
      rw [hCoeffNil]
      refine Finset.sum_eq_zero fun deg hDegMem => ?_
      have hNe : deg ≠ quotVal := fun hEq => hMem (hEq ▸ hDegMem)
      have hNeMul : degIdx ≠ scale * deg := by
        intro hEq
        apply hNe
        exact Nat.eq_of_mul_eq_mul_left hScale (hEq.symm.trans hQuot)
      simp [hNeMul]
  · simp only [hDiv, ↓reduceIte]
    refine Finset.sum_eq_zero fun deg _ => ?_
    have hNeMul : degIdx ≠ scale * deg := fun hEq => hDiv ⟨deg, hEq⟩
    simp [hNeMul]

/-- Degree and nonvanishing extraction for `reducedLefschetzMatrix` from any valid scaled weight
system whose leading scalar matrix has nonzero determinant. -/
lemma reducedLefschetzMatrix_det_natDegree_of_weights [CharZero F]
    (boundK boundL tailCount : ℕ) (parity : Bool)
    (scale targetDeg : ℕ) (hScale : 0 < scale)
    (rowW colW : Fin (2 * boundL) → ℤ)
    (hTot : ((scale * targetDeg : ℕ) : ℤ) =
      (∑ row : Fin (2 * boundL), rowW row) + ∑ col : Fin (2 * boundL), colW col)
    (hBound : ∀ row col : Fin (2 * boundL),
      0 ≤ entryDegree boundK boundL tailCount row col →
        (scale : ℤ) * entryDegree boundK boundL tailCount row col ≤ rowW row + colW col)
    (leadMat : Matrix (Fin (2 * boundL)) (Fin (2 * boundL)) F)
    (hLeadEq : ∀ row col : Fin (2 * boundL),
      leadMat row col =
        if 0 ≤ entryDegree boundK boundL tailCount row col ∧
            rowW row + colW col = (scale : ℤ) * entryDegree boundK boundL tailCount row col
        then entryLeadCoeff F boundK boundL tailCount parity row col
        else 0)
    (hDetNe : leadMat.det ≠ 0) :
    (reducedLefschetzMatrix F boundK boundL tailCount parity).det ≠ 0 ∧
    (reducedLefschetzMatrix F boundK boundL tailCount parity).det.natDegree = targetDeg := by
  let subHom : Polynomial F →+* Polynomial F :=
    Polynomial.compRingHom (Polynomial.X ^ scale)
  let scaledMat : Matrix (Fin (2 * boundL)) (Fin (2 * boundL)) (Polynomial F) :=
    (reducedLefschetzMatrix F boundK boundL tailCount parity).map subHom
  have hDetScaled :
      scaledMat.det =
        (reducedLefschetzMatrix F boundK boundL tailCount parity).det.comp (Polynomial.X ^ scale) :=
    (RingHom.map_det subHom _).symm
  have hEntry :
      ∀ row col : Fin (2 * boundL),
        (rowW row + colW col < 0 → scaledMat row col = 0) ∧
        (0 ≤ rowW row + colW col →
          ∀ degIdx, (rowW row + colW col).toNat < degIdx → (scaledMat row col).coeff degIdx = 0) := by
    intro row col
    by_cases hDegNeg : entryDegree boundK boundL tailCount row col < 0
    · have hNil : reducedLefschetzMatrix F boundK boundL tailCount parity row col = 0 :=
        reducedLefschetzMatrix_eq_nil_of_entryDegree_neg boundK boundL tailCount parity row col hDegNeg
      have hScaledNil : scaledMat row col = 0 := by
        simp [scaledMat, subHom, hNil]
      refine ⟨fun _ => hScaledNil, fun _ degIdx _ => by simp [hScaledNil]⟩
    · have hDegNonneg : 0 ≤ entryDegree boundK boundL tailCount row col := not_lt.mp hDegNeg
      have hWGe := hBound row col hDegNonneg
      have hWNonneg : 0 ≤ rowW row + colW col := by nlinarith
      refine ⟨fun hLt => False.elim (not_lt.mpr hWNonneg hLt), fun _ degIdx hGt => ?_⟩
      change ((reducedLefschetzMatrix F boundK boundL tailCount parity row col).comp
        (Polynomial.X ^ scale)).coeff degIdx = 0
      rw [coeff_comp_X_pow _ scale hScale degIdx]
      split_ifs with hDiv
      · apply reducedLefschetzMatrix_coeff_gt boundK boundL tailCount parity row col hDegNonneg
        rcases hDiv with ⟨quotVal, hQuot⟩
        rw [hQuot, Nat.mul_div_cancel_left quotVal hScale]
        have hCast :
            ((scale : ℤ) * ((entryDegree boundK boundL tailCount row col).toNat : ℤ)) ≤
              ((rowW row + colW col).toNat : ℤ) := by
          rw [Int.toNat_of_nonneg hDegNonneg, Int.toNat_of_nonneg hWNonneg]
          exact hWGe
        have hNatMul :
            scale * (entryDegree boundK boundL tailCount row col).toNat ≤
              (rowW row + colW col).toNat := by
          exact_mod_cast hCast
        have hProdLt :
            scale * (entryDegree boundK boundL tailCount row col).toNat < scale * quotVal := by
          omega
        exact Nat.lt_of_mul_lt_mul_left hProdLt
      · rfl
  have hLeadMatEq : weightedLeadMatrix scaledMat rowW colW = leadMat := by
    ext row col
    rw [hLeadEq row col]
    by_cases hDegNeg : entryDegree boundK boundL tailCount row col < 0
    · have hNil : reducedLefschetzMatrix F boundK boundL tailCount parity row col = 0 :=
        reducedLefschetzMatrix_eq_nil_of_entryDegree_neg boundK boundL tailCount parity row col hDegNeg
      have hNotNonneg : ¬ 0 ≤ entryDegree boundK boundL tailCount row col := not_le.mpr hDegNeg
      simp [weightedLeadMatrix, scaledMat, subHom, hNil, hNotNonneg]
    · have hDegNonneg : 0 ≤ entryDegree boundK boundL tailCount row col := not_lt.mp hDegNeg
      have hWGe := hBound row col hDegNonneg
      have hWNonneg : 0 ≤ rowW row + colW col := by nlinarith
      dsimp only [weightedLeadMatrix]
      rw [ite_eq_left hWNonneg]
      simp only [hDegNonneg, true_and]
      change ((reducedLefschetzMatrix F boundK boundL tailCount parity row col).comp
        (Polynomial.X ^ scale)).coeff (rowW row + colW col).toNat = _
      rw [coeff_comp_X_pow _ scale hScale]
      by_cases hTight :
          rowW row + colW col = (scale : ℤ) * entryDegree boundK boundL tailCount row col
      · rw [ite_eq_left hTight]
        have hToNat :
            (rowW row + colW col).toNat =
              scale * (entryDegree boundK boundL tailCount row col).toNat := by
          rw [hTight]
          have hIntEq :
              (((scale * (entryDegree boundK boundL tailCount row col).toNat : ℕ) : ℤ)) =
                (scale : ℤ) * entryDegree boundK boundL tailCount row col := by
            rw [Nat.cast_mul, Int.toNat_of_nonneg hDegNonneg]
          rw [← hIntEq, Int.toNat_natCast]
        rw [hToNat]
        simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left _ hScale]
        exact reducedLefschetzMatrix_coeff_top boundK boundL tailCount parity row col hDegNonneg
      · rw [ite_eq_right hTight]
        split_ifs with hDiv
        · apply reducedLefschetzMatrix_coeff_gt boundK boundL tailCount parity row col hDegNonneg
          rcases hDiv with ⟨quotVal, hQuot⟩
          rw [hQuot, Nat.mul_div_cancel_left quotVal hScale]
          have hStrict :
              (scale : ℤ) * entryDegree boundK boundL tailCount row col < rowW row + colW col :=
            lt_of_le_of_ne hWGe (Ne.symm hTight)
          have hCast :
              ((scale : ℤ) * ((entryDegree boundK boundL tailCount row col).toNat : ℤ)) <
                ((rowW row + colW col).toNat : ℤ) := by
            rw [Int.toNat_of_nonneg hDegNonneg, Int.toNat_of_nonneg hWNonneg]
            exact hStrict
          have hNatLt :
              scale * (entryDegree boundK boundL tailCount row col).toNat < scale * quotVal := by
            rw [← hQuot]
            exact_mod_cast hCast
          exact Nat.lt_of_mul_lt_mul_left hNatLt
        · rfl
  have hDetInfo := det_coeff_of_weighted_bound scaledMat rowW colW (scale * targetDeg) hTot hEntry
  rw [hDetScaled, hLeadMatEq] at hDetInfo
  have hTopCoeffNe :
      (reducedLefschetzMatrix F boundK boundL tailCount parity).det.coeff targetDeg ≠ 0 := by
    have hEq := hDetInfo.2
    rw [coeff_comp_X_pow _ scale hScale (scale * targetDeg)] at hEq
    simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left _ hScale] at hEq
    rw [hEq]
    exact hDetNe
  have hPolyNe : (reducedLefschetzMatrix F boundK boundL tailCount parity).det ≠ 0 := by
    intro hNil
    apply hTopCoeffNe
    simp [hNil]
  refine ⟨hPolyNe, le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero hTopCoeffNe)⟩
  by_contra hNotLe
  have hGt : targetDeg < (reducedLefschetzMatrix F boundK boundL tailCount parity).det.natDegree :=
    Nat.lt_of_not_ge hNotLe
  have hLeadNe :
      (reducedLefschetzMatrix F boundK boundL tailCount parity).det.coeff
        (reducedLefschetzMatrix F boundK boundL tailCount parity).det.natDegree ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr hPolyNe
  have hScaledGt :
      scale * targetDeg <
        scale * (reducedLefschetzMatrix F boundK boundL tailCount parity).det.natDegree :=
    Nat.mul_lt_mul_of_pos_left hGt hScale
  have hNil := hDetInfo.1 _ hScaledGt
  rw [coeff_comp_X_pow _ scale hScale] at hNil
  simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left _ hScale] at hNil
  exact hLeadNe hNil

end WeightedDetEngine

section QuadBlockStructure

/-- The four ordered block groups (`topRight < topLeft < botMid < botRight`). -/
inductive QuadBlock : Type
  | topRight
  | topLeft
  | botMid
  | botRight
  deriving DecidableEq, Repr

/-- Rank of each `QuadBlock` in `Fin 4`. -/
def QuadBlock.rank : QuadBlock → Fin 4
  | .topRight => ⟨0, by decide⟩
  | .topLeft => ⟨1, by decide⟩
  | .botMid => ⟨2, by decide⟩
  | .botRight => ⟨3, by decide⟩

lemma QuadBlock.rank_injective : Function.Injective QuadBlock.rank := by
  intro blkA blkB hEq
  cases blkA <;> cases blkB <;> simp_all [QuadBlock.rank]

instance : LinearOrder QuadBlock :=
  LinearOrder.lift' QuadBlock.rank QuadBlock.rank_injective

instance : Fintype QuadBlock where
  elems := {.topRight, .topLeft, .botMid, .botRight}
  complete blk := by cases blk <;> simp

lemma QuadBlock.prod_univ {α : Type*} [CommMonoid α] (fn : QuadBlock → α) :
    ∏ blk : QuadBlock, fn blk =
      fn .topRight * fn .topLeft * fn .botMid * fn .botRight := by
  change ({QuadBlock.topRight, .topLeft, .botMid, .botRight} : Finset QuadBlock).prod fn = _
  simp [Finset.prod_insert, mul_assoc]

/-- Row block assignment for block shift `shift`. -/
def rowBlock (boundL tailCount shift : ℕ) (row : Fin (2 * boundL)) : QuadBlock :=
  if row.val < shift then .topRight
  else if row.val < boundL then .topLeft
  else if row.val < 2 * boundL - tailCount + shift then .botMid
  else .botRight

lemma rowBlock_eq_topRight_iff (boundL tailCount shift : ℕ) (row : Fin (2 * boundL)) :
    rowBlock boundL tailCount shift row = .topRight ↔ row.val < shift := by
  unfold rowBlock
  split_ifs <;> simp_all

lemma rowBlock_eq_topLeft_iff (boundL tailCount shift : ℕ) (row : Fin (2 * boundL)) :
    rowBlock boundL tailCount shift row = .topLeft ↔ shift ≤ row.val ∧ row.val < boundL := by
  unfold rowBlock
  split_ifs <;> simp_all

lemma rowBlock_eq_botMid_iff (boundL tailCount shift : ℕ) (row : Fin (2 * boundL))
    (hShift : shift ≤ boundL) :
    rowBlock boundL tailCount shift row = .botMid ↔
      boundL ≤ row.val ∧ row.val < 2 * boundL - tailCount + shift := by
  unfold rowBlock
  split_ifs <;> (simp_all; try omega)

lemma rowBlock_eq_botRight_iff (boundL tailCount shift : ℕ) (row : Fin (2 * boundL))
    (hTail : tailCount ≤ boundL) :
    rowBlock boundL tailCount shift row = .botRight ↔
      2 * boundL - tailCount + shift ≤ row.val := by
  unfold rowBlock
  split_ifs <;> (simp_all; try omega)

/-- Column bijection aligning `(topRight, topLeft, botMid, botRight)` columns with `rowBlock`. -/
def blockColPerm (boundL tailCount shift : ℕ)
    (hShift : shift ≤ tailCount) (hTail : tailCount ≤ boundL) :
    Equiv.Perm (Fin (2 * boundL)) where
  toFun idx :=
    if hA : idx.val < shift then
      ⟨2 * boundL - tailCount + idx.val, by omega⟩
    else if hB : idx.val < 2 * boundL - tailCount + shift then
      ⟨idx.val - shift, by omega⟩
    else
      idx
  invFun col :=
    if hA : col.val < 2 * boundL - tailCount then
      ⟨col.val + shift, by omega⟩
    else if hB : col.val < 2 * boundL - tailCount + shift then
      ⟨col.val - (2 * boundL - tailCount), by omega⟩
    else
      col
  left_inv idx := by
    apply Fin.ext
    by_cases hA : idx.val < shift
    · simp only [dite_eq_left hA, Fin.val_mk]
      have hNotA : ¬ 2 * boundL - tailCount + idx.val < 2 * boundL - tailCount := by omega
      have hLtB : 2 * boundL - tailCount + idx.val < 2 * boundL - tailCount + shift := by omega
      simp only [dite_eq_right hNotA, dite_eq_left hLtB, Fin.val_mk]
      omega
    · by_cases hB : idx.val < 2 * boundL - tailCount + shift
      · simp only [dite_eq_right hA, dite_eq_left hB, Fin.val_mk]
        have hLtA : idx.val - shift < 2 * boundL - tailCount := by omega
        simp only [dite_eq_left hLtA, Fin.val_mk]
        omega
      · simp only [dite_eq_right hA, dite_eq_right hB]
        have hNotA : ¬ idx.val < 2 * boundL - tailCount := by omega
        simp only [dite_eq_right hNotA]
  right_inv col := by
    apply Fin.ext
    by_cases hA : col.val < 2 * boundL - tailCount
    · simp only [dite_eq_left hA, Fin.val_mk]
      have hNotA : ¬ col.val + shift < shift := by omega
      have hLtB : col.val + shift < 2 * boundL - tailCount + shift := by omega
      simp only [dite_eq_right hNotA, dite_eq_left hLtB, Fin.val_mk]
      omega
    · by_cases hB : col.val < 2 * boundL - tailCount + shift
      · simp only [dite_eq_right hA, dite_eq_left hB, Fin.val_mk]
        have hLtA : col.val - (2 * boundL - tailCount) < shift := by omega
        simp only [dite_eq_left hLtA, Fin.val_mk]
        omega
      · simp only [dite_eq_right hA, dite_eq_right hB]
        have hNotA : ¬ col.val < shift := by omega
        simp only [dite_eq_right hNotA]

lemma blockColPerm_val_lt (boundL tailCount shift : ℕ)
    (hShift : shift ≤ tailCount) (hTail : tailCount ≤ boundL)
    (idx : Fin (2 * boundL)) (hLt : idx.val < shift) :
    (blockColPerm boundL tailCount shift hShift hTail idx).val =
      2 * boundL - tailCount + idx.val := by
  dsimp [blockColPerm]
  rw [dite_eq_left hLt]

lemma blockColPerm_val_mid (boundL tailCount shift : ℕ)
    (hShift : shift ≤ tailCount) (hTail : tailCount ≤ boundL)
    (idx : Fin (2 * boundL)) (hGe : shift ≤ idx.val)
    (hLt : idx.val < 2 * boundL - tailCount + shift) :
    (blockColPerm boundL tailCount shift hShift hTail idx).val = idx.val - shift := by
  dsimp [blockColPerm]
  rw [dite_eq_right (not_lt.mpr hGe)]
  simp [hLt]

lemma blockColPerm_val_ge (boundL tailCount shift : ℕ)
    (hShift : shift ≤ tailCount) (hTail : tailCount ≤ boundL)
    (idx : Fin (2 * boundL)) (hGe : 2 * boundL - tailCount + shift ≤ idx.val) :
    (blockColPerm boundL tailCount shift hShift hTail idx).val = idx.val := by
  dsimp [blockColPerm]
  rw [dite_eq_right (by omega)]
  simp [not_lt.mpr hGe]

/-- General scaled dual row potential parameterized by `(scale, betaS, cS, cRS)` and `shift`. -/
def dualRowWeight (boundL tailCount shift : ℕ) (scale betaS cS cRS : ℤ)
    (row : Fin (2 * boundL)) : ℤ :=
  if row.val < shift then
    scale * ((tailCount : ℤ) - ((row.val : ℤ) + 1)) - cRS
  else if row.val < boundL then
    scale * ((row.val : ℤ) + 1) + cS
  else if row.val < 2 * boundL - tailCount + shift then
    scale * (((2 * boundL - tailCount + shift : ℕ) : ℤ) - ((row.val : ℤ) + 1)) + betaS
  else
    0

/-- General scaled dual column potential parameterized by `(scale, betaS, cS, cRS)` and `shift`. -/
def dualColWeight (boundK boundL tailCount shift : ℕ) (scale betaS cS cRS : ℤ)
    (col : Fin (2 * boundL)) : ℤ :=
  if col.val < boundL - shift then
    scale * ((boundK : ℤ) - ((col.val : ℤ) + 1)) - cS
  else if col.val < 2 * boundL - tailCount then
    scale * (((col.val : ℤ) + 1) + (gapDelta boundK boundL : ℤ) -
      ((2 * boundL - tailCount + shift : ℕ) : ℤ)) - betaS
  else if col.val < 2 * boundL - tailCount + shift then
    cRS - scale * ((col.val - (2 * boundL - tailCount) : ℕ) : ℤ)
  else
    0

private lemma sum_linear_odd_prefix (tailCount shift : ℕ) :
    ∑ idx ∈ Finset.range shift, ((tailCount : ℤ) - 1 - 2 * (idx : ℤ)) =
      (shift : ℤ) * ((tailCount : ℤ) - (shift : ℤ)) := by
  induction shift with
  | zero =>
    simp
  | succ shift ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

lemma sum_dualWeights_eq_quadTerm
    (boundK boundL tailCount shift : ℕ) (scale betaS cS cRS : ℤ)
    (hK : boundK ≤ boundL) (hShift : shift ≤ tailCount) (hTail : tailCount ≤ boundL) :
    (∑ row : Fin (2 * boundL), dualRowWeight boundL tailCount shift scale betaS cS cRS row) +
      (∑ col : Fin (2 * boundL),
        dualColWeight boundK boundL tailCount shift scale betaS cS cRS col) =
      scale * quadTerm boundK boundL tailCount shift := by
  let perm := blockColPerm boundL tailCount shift hShift hTail
  rw [← Equiv.sum_comp perm (dualColWeight boundK boundL tailCount shift scale betaS cS cRS),
    ← Finset.sum_add_distrib]
  have hPair :
      ∀ row : Fin (2 * boundL),
        dualRowWeight boundL tailCount shift scale betaS cS cRS row +
          dualColWeight boundK boundL tailCount shift scale betaS cS cRS (perm row) =
        scale *
          (if row.val < shift then (tailCount : ℤ) - 1 - 2 * (row.val : ℤ)
          else if row.val < boundL then (boundK : ℤ) + (shift : ℤ)
          else if row.val < 2 * boundL - tailCount + shift then
            (gapDelta boundK boundL : ℤ) - (shift : ℤ)
          else 0) := by
    intro row
    by_cases hA : row.val < shift
    · have hPermVal : (perm row).val = 2 * boundL - tailCount + row.val :=
        blockColPerm_val_lt boundL tailCount shift hShift hTail row hA
      dsimp only [dualRowWeight, dualColWeight]
      rw [ite_eq_left hA, ite_eq_left hA, hPermVal]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
      ring
    · by_cases hB : row.val < boundL
      · have hPermVal : (perm row).val = row.val - shift :=
          blockColPerm_val_mid boundL tailCount shift hShift hTail row (not_lt.mp hA) (by omega)
        dsimp only [dualRowWeight, dualColWeight]
        rw [ite_eq_right hA, ite_eq_left hB, ite_eq_right hA, ite_eq_left hB, hPermVal, ite_eq_left (by omega)]
        have hSubCast : ((row.val - shift : ℕ) : ℤ) = (row.val : ℤ) - (shift : ℤ) := by omega
        rw [hSubCast]
        ring
      · by_cases hC : row.val < 2 * boundL - tailCount + shift
        · have hPermVal : (perm row).val = row.val - shift :=
            blockColPerm_val_mid boundL tailCount shift hShift hTail row (not_lt.mp hA) hC
          dsimp only [dualRowWeight, dualColWeight]
          rw [ite_eq_right hA, ite_eq_right hB, ite_eq_left hC, ite_eq_right hA, ite_eq_right hB, ite_eq_left hC, hPermVal,
            ite_eq_right (by omega), ite_eq_left (by omega)]
          have hSubCast : ((row.val - shift : ℕ) : ℤ) = (row.val : ℤ) - (shift : ℤ) := by omega
          rw [hSubCast]
          ring
        · have hPermVal : (perm row).val = row.val :=
            blockColPerm_val_ge boundL tailCount shift hShift hTail row (not_lt.mp hC)
          dsimp only [dualRowWeight, dualColWeight]
          rw [ite_eq_right hA, ite_eq_right hB, ite_eq_right hC, ite_eq_right hA, ite_eq_right hB, ite_eq_right hC, hPermVal,
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          ring
  rw [Finset.sum_congr rfl fun row _ => hPair row, ← Finset.mul_sum]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun idx =>
    if idx < shift then (tailCount : ℤ) - 1 - 2 * (idx : ℤ)
    else if idx < boundL then (boundK : ℤ) + (shift : ℤ)
    else if idx < 2 * boundL - tailCount + shift then
      (gapDelta boundK boundL : ℤ) - (shift : ℤ)
    else 0)]
  have hSplitA :
      ∑ idx ∈ Finset.range (2 * boundL),
          (if idx < shift then (tailCount : ℤ) - 1 - 2 * (idx : ℤ)
          else if idx < boundL then (boundK : ℤ) + (shift : ℤ)
          else if idx < 2 * boundL - tailCount + shift then
            (gapDelta boundK boundL : ℤ) - (shift : ℤ)
          else 0) =
      (∑ idx ∈ Finset.range shift, ((tailCount : ℤ) - 1 - 2 * (idx : ℤ))) +
      (∑ idx ∈ Finset.Ico shift boundL, ((boundK : ℤ) + (shift : ℤ))) +
      (∑ idx ∈ Finset.Ico boundL (2 * boundL - tailCount + shift),
        ((gapDelta boundK boundL : ℤ) - (shift : ℤ))) := by
    have hLeA : shift ≤ boundL := by omega
    have hLeB : boundL ≤ 2 * boundL - tailCount + shift := by omega
    have hLeC : 2 * boundL - tailCount + shift ≤ 2 * boundL := by omega
    rw [← Finset.sum_range_add_sum_Ico _ hLeC]
    have hCornerNil :
        ∑ idx ∈ Finset.Ico (2 * boundL - tailCount + shift) (2 * boundL),
          (if idx < shift then (tailCount : ℤ) - 1 - 2 * (idx : ℤ)
          else if idx < boundL then (boundK : ℤ) + (shift : ℤ)
          else if idx < 2 * boundL - tailCount + shift then
            (gapDelta boundK boundL : ℤ) - (shift : ℤ)
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun idx hMem => ?_
      have hGe : 2 * boundL - tailCount + shift ≤ idx := (Finset.mem_Ico.mp hMem).1
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [hCornerNil, add_zero, ← Finset.sum_range_add_sum_Ico _ hLeB,
      ← Finset.sum_range_add_sum_Ico _ hLeA]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun idx hMem => ?_
        rw [ite_eq_left (Finset.mem_range.mp hMem)]
      · refine Finset.sum_congr rfl fun idx hMem => ?_
        rcases Finset.mem_Ico.mp hMem with ⟨hGe, hLt⟩
        rw [ite_eq_right (not_lt.mpr hGe), ite_eq_left hLt]
    · refine Finset.sum_congr rfl fun idx hMem => ?_
      rcases Finset.mem_Ico.mp hMem with ⟨hGe, hLt⟩
      rw [ite_eq_right (by omega), ite_eq_right (not_lt.mpr hGe), ite_eq_left hLt]
  rw [hSplitA, sum_linear_odd_prefix, Finset.sum_const, Finset.sum_const, Nat.card_Ico,
    Nat.card_Ico, nsmul_eq_mul, nsmul_eq_mul]
  have hSubL : ((boundL - shift : ℕ) : ℤ) = (boundL : ℤ) - (shift : ℤ) := by omega
  have hSubMid :
      ((2 * boundL - tailCount + shift - boundL : ℕ) : ℤ) =
        (boundL : ℤ) - (tailCount : ℤ) + (shift : ℤ) := by omega
  have hDeltaCast : (gapDelta boundK boundL : ℤ) = (boundL : ℤ) - (boundK : ℤ) := by
    dsimp [gapDelta]; omega
  rw [hSubL, hSubMid, hDeltaCast]
  dsimp [quadTerm, linearSlope]
  ring

section BlockDetEvaluation

variable {F : Type u} [Field F]

private lemma isUnitSign_mul {valA valB : ℤ}
    (hA : valA = 1 ∨ valA = -1) (hB : valB = 1 ∨ valB = -1) :
    valA * valB = 1 ∨ valA * valB = -1 := by
  rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;> norm_num

private lemma prod_sign_pow (size : ℕ) (expFn : Fin size → ℕ) :
    ∃ sign : ℤ, (sign = 1 ∨ sign = -1) ∧
      ∏ idx : Fin size, ((-1 : F) ^ expFn idx) = (sign : F) := by
  induction size with
  | zero =>
    exact ⟨1, Or.inl rfl, by simp⟩
  | succ size ih =>
    rw [Fin.prod_univ_castSucc]
    obtain ⟨signRest, hSignRest, hEqRest⟩ := ih (fun idx => expFn idx.castSucc)
    have hCorner : ∃ signCorner : ℤ, (signCorner = 1 ∨ signCorner = -1) ∧
        ((-1 : F) ^ expFn (Fin.last size)) = (signCorner : F) := by
      rcases Nat.even_or_odd (expFn (Fin.last size)) with ⟨half, hEven⟩ | ⟨half, hOdd⟩
      · refine ⟨1, Or.inl rfl, ?_⟩
        rw [hEven, show half + half = 2 * half by omega, pow_mul]
        norm_num
      · refine ⟨-1, Or.inr rfl, ?_⟩
        rw [hOdd, pow_add, pow_mul]
        norm_num
    obtain ⟨signCorner, hSignCorner, hEqCorner⟩ := hCorner
    refine ⟨signRest * signCorner, isUnitSign_mul hSignRest hSignCorner, ?_⟩
    rw [hEqRest, hEqCorner, Int.cast_mul]

private lemma unitsInt_sign_dichotomy (unitVal : ℤˣ) :
    (unitVal : ℤ) = 1 ∨ (unitVal : ℤ) = -1 :=
  Int.units_eq_one_or unitVal |>.imp (fun h => by simp [h]) (fun h => by simp [h])

/-- Unified block-triangular determinant evaluator: if a `2L × 2L` scalar matrix `mat` becomes
either upper or lower block-triangular under `blockColPerm shift` and agrees with `entryLeadCoeff`
on all four diagonal blocks, then `mat.det = ± (blockDetRat shift : F)`. -/
lemma det_eq_signed_blockDetRat_of_blockTriangular [CharZero F]
    (boundK boundL tailCount shift : ℕ) (parity : Bool)
    (hShiftLe : shift ≤ tailCount) (hDoubleShift : 2 * shift ≤ tailCount + 1)
    (hLower : boundK + tailCount ≤ boundL)
    (mat : Matrix (Fin (2 * boundL)) (Fin (2 * boundL)) F)
    (hTri :
      (mat.submatrix id (blockColPerm boundL tailCount shift hShiftLe (by omega))).BlockTriangular
          (rowBlock boundL tailCount shift) ∨
      (mat.submatrix id (blockColPerm boundL tailCount shift hShiftLe (by omega)))ᵀ.BlockTriangular
          (rowBlock boundL tailCount shift))
    (hDiag : ∀ row col : Fin (2 * boundL),
      rowBlock boundL tailCount shift row = rowBlock boundL tailCount shift col →
        mat row (blockColPerm boundL tailCount shift hShiftLe (by omega) col) =
          entryLeadCoeff F boundK boundL tailCount parity row
            (blockColPerm boundL tailCount shift hShiftLe (by omega) col)) :
    ∃ sign : ℤ, (sign = 1 ∨ sign = -1) ∧
      mat.det = (((sign : ℚ) * blockDetRat boundK boundL tailCount shift : ℚ) : F) := by
  let perm := blockColPerm boundL tailCount shift hShiftLe (by omega)
  let aligned : Matrix (Fin (2 * boundL)) (Fin (2 * boundL)) F := mat.submatrix id perm
  have hDetRel : aligned.det = ((Equiv.Perm.sign perm : ℤ) : F) * mat.det := by
    simpa [aligned, Units.smul_def, zsmul_eq_mul] using Matrix.det_permute' perm mat
  have hBlockProd :
      aligned.det =
        (aligned.toSquareBlock (rowBlock boundL tailCount shift) .topRight).det *
        (aligned.toSquareBlock (rowBlock boundL tailCount shift) .topLeft).det *
        (aligned.toSquareBlock (rowBlock boundL tailCount shift) .botMid).det *
        (aligned.toSquareBlock (rowBlock boundL tailCount shift) .botRight).det := by
    rcases hTri with hUp | hLo
    · rw [Matrix.BlockTriangular.det_fintype hUp, QuadBlock.prod_univ]
    · rw [← Matrix.det_transpose aligned, Matrix.BlockTriangular.det_fintype hLo, QuadBlock.prod_univ]
      have hSqT : ∀ blk : QuadBlock,
          (alignedᵀ.toSquareBlock (rowBlock boundL tailCount shift) blk).det =
            (aligned.toSquareBlock (rowBlock boundL tailCount shift) blk).det := fun blk =>
        Matrix.det_transpose (aligned.toSquareBlock (rowBlock boundL tailCount shift) blk)
      rw [hSqT .topRight, hSqT .topLeft, hSqT .botMid, hSqT .botRight]
  -- 1. Evaluate `topRight` block (`shift × shift`)
  have hDetTR :
      ∃ signTR : ℤ, (signTR = 1 ∨ signTR = -1) ∧
        (aligned.toSquareBlock (rowBlock boundL tailCount shift) .topRight).det =
          (signTR : F) *
            ((∏ idx ∈ Finset.range shift,
                ((idx.factorial : ℚ) / ((tailCount - shift + idx).factorial : ℚ)) : ℚ) : F) := by
    let equivTR : Fin shift ≃ {row : Fin (2 * boundL) // rowBlock boundL tailCount shift row = .topRight} :=
      { toFun := fun idx => ⟨⟨idx.val, by omega⟩,
          (rowBlock_eq_topRight_iff boundL tailCount shift _).mpr idx.isLt⟩
        invFun := fun row => ⟨row.1.val,
          (rowBlock_eq_topRight_iff boundL tailCount shift row.1).mp row.2⟩
        left_inv := fun idx => Fin.ext rfl
        right_inv := fun row => Subtype.ext (Fin.ext rfl) }
    let subTR : Matrix (Fin shift) (Fin shift) F :=
      (aligned.toSquareBlock (rowBlock boundL tailCount shift) .topRight).submatrix equivTR equivTR
    have hDetReidx :
        (aligned.toSquareBlock (rowBlock boundL tailCount shift) .topRight).det = subTR.det :=
      (Matrix.det_reindex_self equivTR.symm _).symm
    let colSigns : Fin shift → F := fun col => (-1 : F) ^ (gapDelta boundK boundL + 1 + col.val)
    have hSubEq :
        subTR =
          (factorialToeplitz F (tailCount - shift) shift).submatrix Fin.revPerm id *
            Matrix.diagonal colSigns := by
      ext row col
      rw [Matrix.mul_diagonal]
      dsimp only [subTR, Matrix.submatrix_apply, Matrix.toSquareBlock_def, Matrix.of_apply, equivTR,
        Equiv.coe_fn_mk, aligned, id_eq]
      have hRowBlk : rowBlock boundL tailCount shift ⟨row.val, by omega⟩ = .topRight :=
        (rowBlock_eq_topRight_iff boundL tailCount shift _).mpr row.isLt
      have hColBlk : rowBlock boundL tailCount shift ⟨col.val, by omega⟩ = .topRight :=
        (rowBlock_eq_topRight_iff boundL tailCount shift _).mpr col.isLt
      rw [hDiag ⟨row.val, by omega⟩ ⟨col.val, by omega⟩ (hRowBlk.trans hColBlk.symm)]
      have hPermCol :
          (perm ⟨col.val, by omega⟩).val = 2 * boundL - tailCount + col.val :=
        blockColPerm_val_lt boundL tailCount shift hShiftLe (by omega) ⟨col.val, by omega⟩ col.isLt
      dsimp only [entryLeadCoeff, factorialToeplitz, colSigns]
      rw [hPermCol]
      have hNotLeft : ¬ 2 * boundL - tailCount + col.val < 2 * boundL - tailCount := by omega
      have hTopRow : row.val < boundL := by omega
      have hDegNonneg :
          0 ≤ ((tailCount - 1 : ℕ) : ℤ) - (col.val : ℤ) - (row.val : ℤ) := by omega
      have hNotDegNeg :
          ¬ ((tailCount - 1 : ℕ) : ℤ) - (col.val : ℤ) - (row.val : ℤ) < 0 := not_lt.mpr hDegNonneg
      have hRevVal : (Fin.revPerm row).val = shift - (row.val + 1) := by
        simp [Fin.revPerm, Fin.val_rev]
      have hToepEq :
          ((tailCount - shift : ℕ) : ℤ) + ((Fin.revPerm row).val : ℤ) - (col.val : ℤ) =
            ((tailCount - 1 : ℕ) : ℤ) - (col.val : ℤ) - (row.val : ℤ) := by
        rw [hRevVal]
        omega
      rw [ite_eq_right hNotLeft, ite_eq_left hTopRow, Nat.add_sub_cancel_left, ite_eq_right hNotDegNeg, hToepEq,
        ite_eq_right hNotDegNeg]
      ring
    have hDetRev :
        ((factorialToeplitz F (tailCount - shift) shift).submatrix Fin.revPerm id).det =
          ((Equiv.Perm.sign (Fin.revPerm (n := shift)) : ℤ) : F) *
            (factorialToeplitz F (tailCount - shift) shift).det := by
      rw [← Matrix.det_transpose]
      have hT : ((factorialToeplitz F (tailCount - shift) shift).submatrix Fin.revPerm id)ᵀ =
          (factorialToeplitz F (tailCount - shift) shift)ᵀ.submatrix id Fin.revPerm := rfl
      rw [hT, Matrix.det_permute' Fin.revPerm, Matrix.det_transpose]
    rw [hDetReidx, hSubEq, Matrix.det_mul, Matrix.det_diagonal, hDetRev, det_factorialToeplitz]
    obtain ⟨signCols, hSignCols, hColsEq⟩ :=
      prod_sign_pow (F := F) shift (fun col => gapDelta boundK boundL + 1 + col.val)
    have hRevSign := unitsInt_sign_dichotomy (Equiv.Perm.sign (Fin.revPerm (n := shift)))
    refine ⟨(Equiv.Perm.sign (Fin.revPerm (n := shift)) : ℤ) * signCols,
      isUnitSign_mul hRevSign hSignCols, ?_⟩
    rw [hColsEq, Fin.prod_univ_eq_prod_range
      (fun idx => ((idx.factorial : F) / ((tailCount - shift + idx).factorial : F)))]
    push_cast
    ring
  -- 2. Evaluate `topLeft` block (`(boundL - shift) × (boundL - shift)`)
  have hDetTL :
      (aligned.toSquareBlock (rowBlock boundL tailCount shift) .topLeft).det =
        ((∏ idx ∈ Finset.range (boundL - shift),
            ((idx.factorial : ℚ) / ((boundK + shift + idx).factorial : ℚ)) : ℚ) : F) := by
    let equivTL : Fin (boundL - shift) ≃
        {row : Fin (2 * boundL) // rowBlock boundL tailCount shift row = .topLeft} :=
      { toFun := fun idx => ⟨⟨shift + idx.val, by omega⟩,
          (rowBlock_eq_topLeft_iff boundL tailCount shift _).mpr
            ⟨by dsimp; omega, by dsimp; omega⟩⟩
        invFun := fun row => ⟨row.1.val - shift, by
          have hBounds := (rowBlock_eq_topLeft_iff boundL tailCount shift row.1).mp row.2
          omega⟩
        left_inv := fun idx => Fin.ext (by simp)
        right_inv := fun row => by
          apply Subtype.ext
          apply Fin.ext
          have hBounds := (rowBlock_eq_topLeft_iff boundL tailCount shift row.1).mp row.2
          dsimp only
          omega }
    let subTL : Matrix (Fin (boundL - shift)) (Fin (boundL - shift)) F :=
      (aligned.toSquareBlock (rowBlock boundL tailCount shift) .topLeft).submatrix equivTL equivTL
    have hDetReidx :
        (aligned.toSquareBlock (rowBlock boundL tailCount shift) .topLeft).det = subTL.det :=
      (Matrix.det_reindex_self equivTL.symm _).symm
    have hMatEq : subTL = factorialToeplitz F (boundK + shift) (boundL - shift) := by
      ext row col
      dsimp only [subTL, Matrix.submatrix_apply, Matrix.toSquareBlock_def, Matrix.of_apply, equivTL,
        Equiv.coe_fn_mk, aligned, id_eq]
      have hRowBlk : rowBlock boundL tailCount shift ⟨shift + row.val, by omega⟩ = .topLeft :=
        (rowBlock_eq_topLeft_iff boundL tailCount shift _).mpr ⟨by dsimp; omega, by dsimp; omega⟩
      have hColBlk : rowBlock boundL tailCount shift ⟨shift + col.val, by omega⟩ = .topLeft :=
        (rowBlock_eq_topLeft_iff boundL tailCount shift _).mpr ⟨by dsimp; omega, by dsimp; omega⟩
      rw [hDiag ⟨shift + row.val, by omega⟩ ⟨shift + col.val, by omega⟩
        (hRowBlk.trans hColBlk.symm)]
      have hPermCol : (perm ⟨shift + col.val, by omega⟩).val = col.val := by
        have hVal := blockColPerm_val_mid boundL tailCount shift hShiftLe (by omega)
          ⟨shift + col.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        simpa using hVal
      dsimp only [entryLeadCoeff, entryDegree, factorialToeplitz]
      rw [hPermCol]
      have hLeftCol : col.val < 2 * boundL - tailCount := by omega
      have hTopRow : shift + row.val < boundL := by omega
      have hDegEq :
          ((shift + row.val : ℕ) : ℤ) - (col.val : ℤ) + (boundK : ℤ) =
            ((boundK + shift : ℕ) : ℤ) + (row.val : ℤ) - (col.val : ℤ) := by
        push_cast; ring
      rw [ite_eq_left hLeftCol, ite_eq_left hLeftCol, ite_eq_left hTopRow, hDegEq]
    rw [hDetReidx, hMatEq, det_factorialToeplitz, Fin.prod_univ_eq_prod_range
      (fun idx => ((idx.factorial : F) / ((boundK + shift + idx).factorial : F)))]
    push_cast
    rfl
  -- 3. Evaluate `botMid` block (`(boundL - tailCount + shift) × (boundL - tailCount + shift)`)
  have hDetBM :
      (aligned.toSquareBlock (rowBlock boundL tailCount shift) .botMid).det =
        ((∏ idx ∈ Finset.range (boundL - tailCount + shift),
            ((idx.factorial : ℚ) / ((gapDelta boundK boundL - shift + idx).factorial : ℚ)) : ℚ) : F) := by
    let equivBM : Fin (boundL - tailCount + shift) ≃
        {row : Fin (2 * boundL) // rowBlock boundL tailCount shift row = .botMid} :=
      { toFun := fun idx => ⟨⟨boundL + idx.val, by omega⟩,
          (rowBlock_eq_botMid_iff boundL tailCount shift _ (by omega)).mpr
            ⟨by dsimp; omega, by dsimp; omega⟩⟩
        invFun := fun row => ⟨row.1.val - boundL, by
          have hBounds :=
            (rowBlock_eq_botMid_iff boundL tailCount shift row.1 (by omega)).mp row.2
          omega⟩
        left_inv := fun idx => Fin.ext (by simp)
        right_inv := fun row => by
          apply Subtype.ext
          apply Fin.ext
          have hBounds :=
            (rowBlock_eq_botMid_iff boundL tailCount shift row.1 (by omega)).mp row.2
          dsimp only
          omega }
    let subBM : Matrix (Fin (boundL - tailCount + shift)) (Fin (boundL - tailCount + shift)) F :=
      (aligned.toSquareBlock (rowBlock boundL tailCount shift) .botMid).submatrix equivBM equivBM
    have hDetReidx :
        (aligned.toSquareBlock (rowBlock boundL tailCount shift) .botMid).det = subBM.det :=
      (Matrix.det_reindex_self equivBM.symm _).symm
    have hMatEq :
        subBM =
          (factorialToeplitz F (gapDelta boundK boundL - shift) (boundL - tailCount + shift))ᵀ := by
      ext row col
      dsimp only [subBM, Matrix.submatrix_apply, Matrix.toSquareBlock_def, Matrix.of_apply, equivBM,
        Equiv.coe_fn_mk, aligned, id_eq, Matrix.transpose_apply]
      have hRowBlk : rowBlock boundL tailCount shift ⟨boundL + row.val, by omega⟩ = .botMid :=
        (rowBlock_eq_botMid_iff boundL tailCount shift _ (by omega)).mpr
          ⟨by dsimp; omega, by dsimp; omega⟩
      have hColBlk : rowBlock boundL tailCount shift ⟨boundL + col.val, by omega⟩ = .botMid :=
        (rowBlock_eq_botMid_iff boundL tailCount shift _ (by omega)).mpr
          ⟨by dsimp; omega, by dsimp; omega⟩
      rw [hDiag ⟨boundL + row.val, by omega⟩ ⟨boundL + col.val, by omega⟩
        (hRowBlk.trans hColBlk.symm)]
      have hPermCol : (perm ⟨boundL + col.val, by omega⟩).val = boundL + col.val - shift :=
        blockColPerm_val_mid boundL tailCount shift hShiftLe (by omega)
          ⟨boundL + col.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      dsimp only [entryLeadCoeff, entryDegree, factorialToeplitz]
      rw [hPermCol]
      have hLeftCol : boundL + col.val - shift < 2 * boundL - tailCount := by omega
      have hNotTopRow : ¬ boundL + row.val < boundL := by omega
      have hDegEq :
          ((boundL + col.val - shift : ℕ) : ℤ) - ((boundL + row.val : ℕ) : ℤ) +
              (gapDelta boundK boundL : ℤ) =
            ((gapDelta boundK boundL - shift : ℕ) : ℤ) + (col.val : ℤ) - (row.val : ℤ) := by
        have hShiftDelta : shift ≤ gapDelta boundK boundL := by
          dsimp [gapDelta]; omega
        omega
      rw [ite_eq_left hLeftCol, ite_eq_left hLeftCol, ite_eq_right hNotTopRow, hDegEq]
    rw [hDetReidx, hMatEq, Matrix.det_transpose, det_factorialToeplitz, Fin.prod_univ_eq_prod_range
      (fun idx => ((idx.factorial : F) / ((gapDelta boundK boundL - shift + idx).factorial : F)))]
    push_cast
    rfl
  -- 4. Evaluate `botRight` block (`(tailCount - shift) × (tailCount - shift)`, upper triangular `±1`)
  have hDetBR :
      ∃ signBR : ℤ, (signBR = 1 ∨ signBR = -1) ∧
        (aligned.toSquareBlock (rowBlock boundL tailCount shift) .botRight).det = (signBR : F) := by
    let equivBR : Fin (tailCount - shift) ≃
        {row : Fin (2 * boundL) // rowBlock boundL tailCount shift row = .botRight} :=
      { toFun := fun idx => ⟨⟨2 * boundL - tailCount + shift + idx.val, by omega⟩,
          (rowBlock_eq_botRight_iff boundL tailCount shift _ (by omega)).mpr
            (by dsimp; omega)⟩
        invFun := fun row => ⟨row.1.val - (2 * boundL - tailCount + shift), by
          have hBounds :=
            (rowBlock_eq_botRight_iff boundL tailCount shift row.1 (by omega)).mp row.2
          omega⟩
        left_inv := fun idx => Fin.ext (by simp)
        right_inv := fun row => by
          apply Subtype.ext
          apply Fin.ext
          have hBounds :=
            (rowBlock_eq_botRight_iff boundL tailCount shift row.1 (by omega)).mp row.2
          dsimp only
          omega }
    let subBR : Matrix (Fin (tailCount - shift)) (Fin (tailCount - shift)) F :=
      (aligned.toSquareBlock (rowBlock boundL tailCount shift) .botRight).submatrix equivBR equivBR
    have hDetReidx :
        (aligned.toSquareBlock (rowBlock boundL tailCount shift) .botRight).det = subBR.det :=
      (Matrix.det_reindex_self equivBR.symm _).symm
    have hBRUpper : subBR.IsUpperTriangular := by
      intro row col hLt
      have hLtVal : col.val < row.val := hLt
      dsimp only [subBR, Matrix.submatrix_apply, Matrix.toSquareBlock_def, Matrix.of_apply, equivBR,
        Equiv.coe_fn_mk, aligned, id_eq]
      have hRowBlk :
          rowBlock boundL tailCount shift ⟨2 * boundL - tailCount + shift + row.val, by omega⟩ =
            .botRight :=
        (rowBlock_eq_botRight_iff boundL tailCount shift _ (by omega)).mpr (by dsimp; omega)
      have hColBlk :
          rowBlock boundL tailCount shift ⟨2 * boundL - tailCount + shift + col.val, by omega⟩ =
            .botRight :=
        (rowBlock_eq_botRight_iff boundL tailCount shift _ (by omega)).mpr (by dsimp; omega)
      rw [hDiag _ _ (hRowBlk.trans hColBlk.symm)]
      have hPermCol :
          (perm ⟨2 * boundL - tailCount + shift + col.val, by omega⟩).val =
            2 * boundL - tailCount + shift + col.val :=
        blockColPerm_val_ge boundL tailCount shift hShiftLe (by omega) _ (by dsimp; omega)
      dsimp only [entryLeadCoeff]
      rw [hPermCol]
      have hNotLeft : ¬ 2 * boundL - tailCount + shift + col.val < 2 * boundL - tailCount := by omega
      have hNotTop : ¬ 2 * boundL - tailCount + shift + row.val < boundL := by omega
      rw [ite_eq_right hNotLeft, ite_eq_right hNotTop]
      have hChooseLt :
          2 * boundL - 1 - (2 * boundL - tailCount + shift + row.val) <
            tailCount - 1 - (2 * boundL - tailCount + shift + col.val - (2 * boundL - tailCount)) := by
        omega
      rw [Nat.choose_eq_zero_of_lt hChooseLt, Nat.cast_zero, mul_zero]
    rw [hDetReidx, Matrix.det_of_isUpperTriangular hBRUpper]
    have hDiagBR :
        ∀ idx : Fin (tailCount - shift),
          subBR idx idx =
            (-1 : F) ^ ((2 * boundL - tailCount + shift + idx.val) + 1 + boundK +
              (shift + idx.val) + if parity then 1 else 0) := by
      intro idx
      dsimp only [subBR, Matrix.submatrix_apply, Matrix.toSquareBlock_def, Matrix.of_apply, equivBR,
        Equiv.coe_fn_mk, aligned, id_eq]
      rw [hDiag _ _ rfl]
      have hPermCol :
          (perm ⟨2 * boundL - tailCount + shift + idx.val, by omega⟩).val =
            2 * boundL - tailCount + shift + idx.val :=
        blockColPerm_val_ge boundL tailCount shift hShiftLe (by omega) _ (by dsimp; omega)
      dsimp only [entryLeadCoeff]
      rw [hPermCol]
      have hNotLeft : ¬ 2 * boundL - tailCount + shift + idx.val < 2 * boundL - tailCount := by omega
      have hNotTop : ¬ 2 * boundL - tailCount + shift + idx.val < boundL := by omega
      have hSubIdx :
          2 * boundL - tailCount + shift + idx.val - (2 * boundL - tailCount) = shift + idx.val := by
        omega
      have hChooseEq :
          2 * boundL - 1 - (2 * boundL - tailCount + shift + idx.val) =
            tailCount - 1 - (shift + idx.val) := by omega
      rw [ite_eq_right hNotLeft, ite_eq_right hNotTop, hSubIdx, hChooseEq, Nat.choose_self, Nat.cast_one,
        mul_one]
    simp_rw [hDiagBR]
    exact prod_sign_pow (F := F) (tailCount - shift) _
  -- Combine all four blocks and `Equiv.Perm.sign perm`.
  obtain ⟨signTR, hSignTR, hEqTR⟩ := hDetTR
  obtain ⟨signBR, hSignBR, hEqBR⟩ := hDetBR
  have hPermSign := unitsInt_sign_dichotomy (Equiv.Perm.sign perm)
  have hSignProd := isUnitSign_mul hPermSign (isUnitSign_mul hSignTR hSignBR)
  refine ⟨(Equiv.Perm.sign perm : ℤ) * (signTR * signBR), hSignProd, ?_⟩
  have hPermSq : ((Equiv.Perm.sign perm : ℤ) : F) * ((Equiv.Perm.sign perm : ℤ) : F) = 1 := by
    rcases hPermSign with hVal | hVal <;> simp [hVal]
  have hMatDet : mat.det = ((Equiv.Perm.sign perm : ℤ) : F) * aligned.det := by
    rw [hDetRel, ← mul_assoc, hPermSq, one_mul]
  rw [hMatDet, hBlockProd, hEqTR, hDetTL, hDetBM, hEqBR]
  unfold blockDetRat
  push_cast
  ring

end BlockDetEvaluation

end QuadBlockStructure

section RegimeProofs

variable {F : Type u} [Field F]

private lemma entryLeadCoeff_eq_nil_of_entryDegree_neg
    (boundK boundL tailCount : ℕ) (parity : Bool) (row col : Fin (2 * boundL))
    (hNeg : entryDegree boundK boundL tailCount row col < 0) :
    entryLeadCoeff F boundK boundL tailCount parity row col = 0 := by
  dsimp only [entryLeadCoeff, entryDegree] at hNeg ⊢
  by_cases hLeft : col.val < 2 * boundL - tailCount
  · simp only [hLeft, ↓reduceIte] at hNeg ⊢
    rw [ite_eq_left hNeg]
  · simp only [hLeft, ↓reduceIte] at hNeg ⊢
    by_cases hTop : row.val < boundL
    · simp only [hTop, ↓reduceIte] at hNeg ⊢
      rw [ite_eq_left hNeg]
    · simp only [hTop, ↓reduceIte] at hNeg ⊢
      omega

/-- Helper evaluating `dualRowWeight` according to `rowBlock`. -/
private lemma dualRowWeight_by_block (boundL tailCount shift : ℕ) (scale betaS cS cRS : ℤ)
    (hShift : shift ≤ tailCount) (hTail : tailCount ≤ boundL) (row : Fin (2 * boundL)) :
    (rowBlock boundL tailCount shift row = .topRight →
      row.val < shift ∧
      dualRowWeight boundL tailCount shift scale betaS cS cRS row =
        scale * ((tailCount : ℤ) - ((row.val : ℤ) + 1)) - cRS) ∧
    (rowBlock boundL tailCount shift row = .topLeft →
      shift ≤ row.val ∧ row.val < boundL ∧
      dualRowWeight boundL tailCount shift scale betaS cS cRS row =
        scale * ((row.val : ℤ) + 1) + cS) ∧
    (rowBlock boundL tailCount shift row = .botMid →
      boundL ≤ row.val ∧ row.val < 2 * boundL - tailCount + shift ∧
      dualRowWeight boundL tailCount shift scale betaS cS cRS row =
        scale * (((2 * boundL - tailCount + shift : ℕ) : ℤ) - ((row.val : ℤ) + 1)) + betaS) ∧
    (rowBlock boundL tailCount shift row = .botRight →
      2 * boundL - tailCount + shift ≤ row.val ∧
      dualRowWeight boundL tailCount shift scale betaS cS cRS row = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hBlk
    have hLt := (rowBlock_eq_topRight_iff boundL tailCount shift row).mp hBlk
    exact ⟨hLt, by dsimp [dualRowWeight]; rw [ite_eq_left hLt]⟩
  · intro hBlk
    rcases (rowBlock_eq_topLeft_iff boundL tailCount shift row).mp hBlk with ⟨hGe, hLt⟩
    exact ⟨hGe, hLt, by dsimp [dualRowWeight]; rw [ite_eq_right (not_lt.mpr hGe), ite_eq_left hLt]⟩
  · intro hBlk
    rcases (rowBlock_eq_botMid_iff boundL tailCount shift row (by omega)).mp hBlk with ⟨hGe, hLt⟩
    exact ⟨hGe, hLt, by
      dsimp [dualRowWeight]
      rw [ite_eq_right (by omega), ite_eq_right (not_lt.mpr hGe), ite_eq_left hLt]⟩
  · intro hBlk
    have hGe := (rowBlock_eq_botRight_iff boundL tailCount shift row hTail).mp hBlk
    exact ⟨hGe, by
      dsimp [dualRowWeight]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (not_lt.mpr hGe)]⟩

/-- Helper evaluating `blockColPerm` and `dualColWeight` according to `rowBlock`. -/
private lemma dualColWeight_perm_by_block (boundK boundL tailCount shift : ℕ)
    (scale betaS cS cRS : ℤ) (hShift : shift ≤ tailCount) (hTail : tailCount ≤ boundL)
    (col : Fin (2 * boundL)) :
    let perm := blockColPerm boundL tailCount shift hShift hTail
    (rowBlock boundL tailCount shift col = .topRight →
      col.val < shift ∧
      (perm col).val = 2 * boundL - tailCount + col.val ∧
      dualColWeight boundK boundL tailCount shift scale betaS cS cRS (perm col) =
        cRS - scale * (col.val : ℤ)) ∧
    (rowBlock boundL tailCount shift col = .topLeft →
      shift ≤ col.val ∧ col.val < boundL ∧
      (perm col).val = col.val - shift ∧
      dualColWeight boundK boundL tailCount shift scale betaS cS cRS (perm col) =
        scale * ((boundK : ℤ) - ((col.val - shift : ℕ) : ℤ) - 1) - cS) ∧
    (rowBlock boundL tailCount shift col = .botMid →
      boundL ≤ col.val ∧ col.val < 2 * boundL - tailCount + shift ∧
      (perm col).val = col.val - shift ∧
      dualColWeight boundK boundL tailCount shift scale betaS cS cRS (perm col) =
        scale * (((col.val - shift : ℕ) : ℤ) + 1 + (gapDelta boundK boundL : ℤ) -
          ((2 * boundL - tailCount + shift : ℕ) : ℤ)) - betaS) ∧
    (rowBlock boundL tailCount shift col = .botRight →
      2 * boundL - tailCount + shift ≤ col.val ∧
      (perm col).val = col.val ∧
      dualColWeight boundK boundL tailCount shift scale betaS cS cRS (perm col) = 0) := by
  intro perm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hBlk
    have hLt := (rowBlock_eq_topRight_iff boundL tailCount shift col).mp hBlk
    have hVal := blockColPerm_val_lt boundL tailCount shift hShift hTail col hLt
    refine ⟨hLt, hVal, ?_⟩
    dsimp only [dualColWeight]
    rw [hVal, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
  · intro hBlk
    rcases (rowBlock_eq_topLeft_iff boundL tailCount shift col).mp hBlk with ⟨hGe, hLt⟩
    have hVal := blockColPerm_val_mid boundL tailCount shift hShift hTail col hGe (by omega)
    refine ⟨hGe, hLt, hVal, ?_⟩
    dsimp only [dualColWeight]
    rw [hVal, ite_eq_left (by omega)]
    ring
  · intro hBlk
    rcases (rowBlock_eq_botMid_iff boundL tailCount shift col (by omega)).mp hBlk with ⟨hGe, hLt⟩
    have hVal := blockColPerm_val_mid boundL tailCount shift hShift hTail col (by omega) hLt
    refine ⟨hGe, hLt, hVal, ?_⟩
    dsimp only [dualColWeight]
    rw [hVal, ite_eq_right (by omega), ite_eq_left (by omega)]
  · intro hBlk
    have hGe := (rowBlock_eq_botRight_iff boundL tailCount shift col hTail).mp hBlk
    have hVal := blockColPerm_val_ge boundL tailCount shift hShift hTail col hGe
    refine ⟨hGe, hVal, ?_⟩
    dsimp only [dualColWeight]
    rw [hVal, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Non-tie regimes (`linearSlope ≤ 2` or `3 ≤ linearSlope ∧ linearSlope % 6 ≠ 3`): explicit
denominator-8 dual weights make `leadMat` strictly block-diagonal (`BlockTriangular` in fact). -/
private lemma reducedLefschetzMatrix_det_nonTie [CharZero F]
    (boundK boundL tailCount : ℕ) (parity : Bool)
    (hK : 1 ≤ boundK) (hTail : 1 ≤ tailCount)
    (hLower : boundK + tailCount ≤ boundL) (hUpper : boundL ≤ 2 * boundK)
    (hNonTie : linearSlope boundK boundL tailCount ≤ 2 ∨
      (3 ≤ linearSlope boundK boundL tailCount ∧ linearSlope boundK boundL tailCount % 6 ≠ 3)) :
    (reducedLefschetzMatrix F boundK boundL tailCount parity).det ≠ 0 ∧
    (reducedLefschetzMatrix F boundK boundL tailCount parity).det.natDegree =
      exactDetDegree boundK boundL tailCount := by
  set delta := gapDelta boundK boundL
  set slope := linearSlope boundK boundL tailCount
  set shift := optimalShift boundK boundL tailCount
  have hDeltaCast : (delta : ℤ) = (boundL : ℤ) - (boundK : ℤ) := by
    dsimp [delta, gapDelta]; omega
  have hSlopeDelta : slope = (delta : ℤ) - (boundK : ℤ) + 2 * (tailCount : ℤ) := by
    dsimp [slope, linearSlope]; omega
  have hSlopeLe : slope ≤ 2 * (tailCount : ℤ) := by omega
  have hShiftProps :
      shift < tailCount ∧ 2 * shift ≤ tailCount ∧
      (shift = 0 ∧ slope ≤ 2 ∨
        (1 ≤ shift ∧ 6 * (shift : ℤ) - 2 ≤ slope ∧ slope ≤ 6 * (shift : ℤ) + 2)) := by
    rcases hNonTie with hLow | ⟨hGe, hMod⟩
    · have hShiftNil : shift = 0 := by
        dsimp [shift, optimalShift]
        rw [ite_eq_left hLow]
      refine ⟨by omega, by omega, Or.inl ⟨hShiftNil, hLow⟩⟩
    · have hNotLow : ¬ slope ≤ 2 := by omega
      have hShiftDef : shift = ((slope + 2) / 6).toNat := by
        dsimp [shift, optimalShift]
        rw [ite_eq_right hNotLow]
      have hDivNonneg : 0 ≤ (slope + 2) / 6 := by omega
      have hShiftCast : (shift : ℤ) = (slope + 2) / 6 := by
        rw [hShiftDef, Int.toNat_of_nonneg hDivNonneg]
      have hRange : 6 * (shift : ℤ) - 2 ≤ slope ∧ slope ≤ 6 * (shift : ℤ) + 2 := by omega
      have hShiftPos : 1 ≤ shift := by omega
      have hShiftLt : shift < tailCount := by omega
      have hDoubleShift : 2 * shift ≤ tailCount := by omega
      exact ⟨hShiftLt, hDoubleShift, Or.inr ⟨hShiftPos, hRange.1, hRange.2⟩⟩
  rcases hShiftProps with ⟨hShiftLt, hDoubleShift, hShiftRegime⟩
  let cLo : ℤ := (boundK : ℤ) - (delta : ℤ) - (tailCount : ℤ) + 3 * (shift : ℤ) - 2
  let weightNum : ℤ :=
    if shift = 0 then 6
    else max 0 (slope - 6 * (shift : ℤ) + 1) + min 4 (slope - 6 * (shift : ℤ) + 3)
  let betaS : ℤ := weightNum
  let cS : ℤ := 8 * cLo + 3 * weightNum
  let cRS : ℤ := if shift = 0 then 0 else 8 * ((shift : ℤ) - 1) + weightNum
  have hIneqs :
      (0 < betaS ∧ betaS < 8) ∧
      (8 * cLo + betaS < cS ∧ cS < 8 * cLo + 16 + betaS) ∧
      (shift = 0 → 8 * ((tailCount : ℤ) - 2) < cS) ∧
      (0 < shift →
        8 * ((shift : ℤ) - 1) < cRS ∧ cRS < 8 * (shift : ℤ) ∧
        8 * ((tailCount : ℤ) - 2 * (shift : ℤ) - 2) < cS + cRS ∧
        cS + cRS < 8 * ((tailCount : ℤ) - 2 * (shift : ℤ))) := by
    rcases hShiftRegime with ⟨hShiftNil, hLow⟩ | ⟨hShiftPos, hLo, hHi⟩
    · have hWN : weightNum = 6 := by simp [weightNum, hShiftNil]
      refine ⟨by omega, by omega, ?_, fun hPos => by omega⟩
      intro _
      dsimp only [cS, cLo]
      rw [hWN]
      omega
    · have hShiftNe : shift ≠ 0 := by omega
      have hWNDef :
          weightNum = max 0 (slope - 6 * (shift : ℤ) + 1) + min 4 (slope - 6 * (shift : ℤ) + 3) := by
        simp [weightNum, hShiftNe]
      have hCRSDef : cRS = 8 * ((shift : ℤ) - 1) + weightNum := by
        simp [cRS, hShiftNe]
      have hWNRange :
          0 < weightNum ∧ weightNum < 8 ∧
          2 * (slope - 6 * (shift : ℤ) + 1) < weightNum ∧
          weightNum < 2 * (slope - 6 * (shift : ℤ) + 3) := by
        rw [hWNDef]
        omega
      refine ⟨by omega, by omega, fun hNil => by omega, fun _ => ?_⟩
      dsimp only [cS, cLo] at *
      rw [hCRSDef]
      omega
  rcases hIneqs with ⟨⟨hBetaPos, hBetaLt⟩, ⟨hCLo, hCHi⟩, hLowShiftC, hPosShiftIneqs⟩
  let rowW := dualRowWeight boundL tailCount shift 8 betaS cS cRS
  let colW := dualColWeight boundK boundL tailCount shift 8 betaS cS cRS
  let perm := blockColPerm boundL tailCount shift (le_of_lt hShiftLt) (by omega)
  have hQuadNonneg : 0 ≤ quadTerm boundK boundL tailCount shift := by
    have hBase : 0 ≤ quadTerm boundK boundL tailCount 0 := by
      dsimp [quadTerm]
      nlinarith
    have hDiff : quadTerm boundK boundL tailCount 0 ≤ quadTerm boundK boundL tailCount shift := by
      dsimp [quadTerm]
      rcases hShiftRegime with ⟨hShiftNil, _⟩ | ⟨hShiftPos, hLo, _⟩
      · simp [hShiftNil]
      · nlinarith
    omega
  have hTot :
      ((8 * exactDetDegree boundK boundL tailCount : ℕ) : ℤ) =
        (∑ row : Fin (2 * boundL), rowW row) + ∑ col : Fin (2 * boundL), colW col := by
    rw [sum_dualWeights_eq_quadTerm boundK boundL tailCount shift 8 betaS cS cRS
      (by omega) (le_of_lt hShiftLt) (by omega)]
    dsimp [exactDetDegree]
    rw [Int.toNat_of_nonneg hQuadNonneg]
  -- Check exact tightness on diagonal blocks and strict inequality on all 12 off-diagonal blocks.
  have hBlockIneq :
      ∀ row col : Fin (2 * boundL),
        (rowBlock boundL tailCount shift row = rowBlock boundL tailCount shift col →
          rowW row + colW (perm col) =
            8 * entryDegree boundK boundL tailCount row (perm col)) ∧
        (rowBlock boundL tailCount shift row ≠ rowBlock boundL tailCount shift col →
          0 ≤ entryDegree boundK boundL tailCount row (perm col) →
            8 * entryDegree boundK boundL tailCount row (perm col) <
              rowW row + colW (perm col)) := by
    intro row col
    have hR := dualRowWeight_by_block boundL tailCount shift 8 betaS cS cRS
      (le_of_lt hShiftLt) (by omega) row
    have hC := dualColWeight_perm_by_block boundK boundL tailCount shift 8 betaS cS cRS
      (le_of_lt hShiftLt) (by omega) col
    cases hRB : rowBlock boundL tailCount shift row <;>
    cases hCB : rowBlock boundL tailCount shift col
    · -- (topRight, topRight): tight
      rcases hR.1 hRB with ⟨hRowLt, hRW⟩
      rcases hC.1 hCB with ⟨hColLt, hColVal, hCW⟩
      refine ⟨fun _ => ?_, fun hNe => False.elim (hNe rfl)⟩
      dsimp only [rowW, colW, entryDegree]
      rw [hRW, hCW, hColVal, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
      omega
    · -- (topRight, topLeft): strict
      rcases hR.1 hRB with ⟨hRowLt, hRW⟩
      rcases hC.2.1 hCB with ⟨hColGe, hColLt, hColVal, hCW⟩
      have hPI := hPosShiftIneqs (by omega)
      refine ⟨fun hEq => QuadBlock.noConfusion hEq, fun _ _ => ?_⟩
      dsimp only [rowW, colW, entryDegree]
      rw [hRW, hCW, hColVal, ite_eq_left (by omega), ite_eq_left (by omega)]
      omega
    · -- (topRight, botMid): strict
      rcases hR.1 hRB with ⟨hRowLt, hRW⟩
      rcases hC.2.2.1 hCB with ⟨hColGe, hColLt, hColVal, hCW⟩
      have hPI := hPosShiftIneqs (by omega)
      refine ⟨fun hEq => QuadBlock.noConfusion hEq, fun _ _ => ?_⟩
      dsimp only [rowW, colW, entryDegree]
      rw [hRW, hCW, hColVal, ite_eq_left (by omega), ite_eq_left (by omega)]
      dsimp only [cLo] at hCLo hCHi
      omega
    · -- (topRight, botRight): strict
      rcases hR.1 hRB with ⟨hRowLt, hRW⟩
      rcases hC.2.2.2 hCB with ⟨hColGe, hColVal, hCW⟩
      have hPI := hPosShiftIneqs (by omega)
      refine ⟨fun hEq => QuadBlock.noConfusion hEq, fun _ _ => ?_⟩
      dsimp only [rowW, colW, entryDegree]
      rw [hRW, hCW, hColVal, ite_eq_right (by omega), ite_eq_left (by omega)]
      omega
    · -- (topLeft, topRight): strict
      rcases hR.2.1 hRB with ⟨hRowGe, hRowLt, hRW⟩
      rcases hC.1 hCB with ⟨hColLt, hColVal, hCW⟩
      have hPI := hPosShiftIneqs (by omega)
      refine ⟨fun hEq => QuadBlock.noConfusion hEq, fun _ _ => ?_⟩
      dsimp only [rowW, colW, entryDegree]
      rw [hRW, hCW, hColVal, ite_eq_right (by omega), ite_eq_left hRowLt, Nat.add_sub_cancel_left]
      omega
    · -- (topLeft, topLeft): tight
      rcases hR.2.1 hRB with ⟨hRowGe, hRowLt, hRW⟩
      rcases hC.2.1 hCB with ⟨hColGe, hColLt, hColVal, hCW⟩
      refine ⟨fun _ => ?_, fun hNe => False.elim (hNe rfl)⟩
      dsimp only [rowW, colW, entryDegree]
      rw [hRW, hCW, hColVal, ite_eq_left (by omega), ite_eq_left hRowLt]
      omega
    · -- (topLeft, botMid): strict
      rcases hR.2.1 hRB with ⟨hRowGe, hRowLt, hRW⟩
      rcases hC.2.2.1 hCB with ⟨hColGe, hColLt, hColVal, hCW⟩
      refine ⟨fun hEq => QuadBlock.noConfusion hEq, fun _ _ => ?_⟩
      dsimp only [rowW, colW, entryDegree]
      rw [hRW, hCW, hColVal, ite_eq_left (by omega), ite_eq_left hRowLt]
      dsimp only [cLo] at hCLo hCHi
      omega
    · -- (topLeft, botRight): strict
      rcases hR.2.1 hRB with ⟨hRowGe, hRowLt, hRW⟩
      rcases hC.2.2.2 hCB with ⟨hColGe, hColVal, hCW⟩
      refine ⟨fun hEq => QuadBlock.noConfusion hEq, fun _ _ => ?_⟩
      dsimp only [rowW, colW, entryDegree]
      rw [hRW, hCW, hColVal, ite_eq_right (by omega), ite_eq_left hRowLt]
      by_cases hShiftNil : shift = 0
      · have hLowC := hLowShiftC hShiftNil
        omega
      · have hPI := hPosShiftIneqs (Nat.pos_of_ne_zero hShiftNil)
        omega
    · -- (botMid, topRight): strict
      rcases hR.2.2.1 hRB with ⟨hRowGe, hRowLt, hRW⟩
      rcases hC.1 hCB with ⟨hColLt, hColVal, hCW⟩
      have hPI := hPosShiftIneqs (by omega)
      refine ⟨fun hEq => QuadBlock.noConfusion hEq, fun _ _ => ?_⟩
      dsimp only [rowW, colW, entryDegree]
      rw [hRW, hCW, hColVal, ite_eq_right (by omega), ite_eq_right (not_lt.mpr hRowGe)]
      omega
    · -- (botMid, topLeft): strict
      rcases hR.2.2.1 hRB with ⟨hRowGe, hRowLt, hRW⟩
      rcases hC.2.1 hCB with ⟨hColGe, hColLt, hColVal, hCW⟩
      refine ⟨fun hEq => QuadBlock.noConfusion hEq, fun _ _ => ?_⟩
      dsimp only [rowW, colW, entryDegree]
      rw [hRW, hCW, hColVal, ite_eq_left (by omega), ite_eq_right (not_lt.mpr hRowGe)]
      dsimp only [cLo] at hCLo hCHi
      omega
    · -- (botMid, botMid): tight
      rcases hR.2.2.1 hRB with ⟨hRowGe, hRowLt, hRW⟩
      rcases hC.2.2.1 hCB with ⟨hColGe, hColLt, hColVal, hCW⟩
      refine ⟨fun _ => ?_, fun hNe => False.elim (hNe rfl)⟩
      dsimp only [rowW, colW, entryDegree]
      rw [hRW, hCW, hColVal, ite_eq_left (by omega), ite_eq_right (not_lt.mpr hRowGe)]
      omega
    · -- (botMid, botRight): strict
      rcases hR.2.2.1 hRB with ⟨hRowGe, hRowLt, hRW⟩
      rcases hC.2.2.2 hCB with ⟨hColGe, hColVal, hCW⟩
      refine ⟨fun hEq => QuadBlock.noConfusion hEq, fun _ _ => ?_⟩
      dsimp only [rowW, colW, entryDegree]
      rw [hRW, hCW, hColVal, ite_eq_right (by omega), ite_eq_right (not_lt.mpr hRowGe)]
      omega
    · -- (botRight, topRight): strict
      rcases hR.2.2.2 hRB with ⟨hRowGe, hRW⟩
      rcases hC.1 hCB with ⟨hColLt, hColVal, hCW⟩
      have hPI := hPosShiftIneqs (by omega)
      refine ⟨fun hEq => QuadBlock.noConfusion hEq, fun _ _ => ?_⟩
      dsimp only [rowW, colW, entryDegree]
      rw [hRW, hCW, hColVal, ite_eq_right (by omega), ite_eq_right (by omega)]
      omega
    · -- (botRight, topLeft): strict
      rcases hR.2.2.2 hRB with ⟨hRowGe, hRW⟩
      rcases hC.2.1 hCB with ⟨hColGe, hColLt, hColVal, hCW⟩
      refine ⟨fun hEq => QuadBlock.noConfusion hEq, fun _ _ => ?_⟩
      dsimp only [rowW, colW, entryDegree]
      rw [hRW, hCW, hColVal, ite_eq_left (by omega), ite_eq_right (by omega)]
      dsimp only [cLo] at hCLo hCHi
      omega
    · -- (botRight, botMid): strict
      rcases hR.2.2.2 hRB with ⟨hRowGe, hRW⟩
      rcases hC.2.2.1 hCB with ⟨hColGe, hColLt, hColVal, hCW⟩
      refine ⟨fun hEq => QuadBlock.noConfusion hEq, fun _ _ => ?_⟩
      dsimp only [rowW, colW, entryDegree]
      rw [hRW, hCW, hColVal, ite_eq_left (by omega), ite_eq_right (by omega)]
      omega
    · -- (botRight, botRight): tight
      rcases hR.2.2.2 hRB with ⟨hRowGe, hRW⟩
      rcases hC.2.2.2 hCB with ⟨hColGe, hColVal, hCW⟩
      refine ⟨fun _ => ?_, fun hNe => False.elim (hNe rfl)⟩
      dsimp only [rowW, colW, entryDegree]
      rw [hRW, hCW, hColVal, ite_eq_right (by omega), ite_eq_right (by omega)]
      omega
  let leadMat : Matrix (Fin (2 * boundL)) (Fin (2 * boundL)) F :=
    fun row col =>
      if 0 ≤ entryDegree boundK boundL tailCount row col ∧
          rowW row + colW col = 8 * entryDegree boundK boundL tailCount row col
      then entryLeadCoeff F boundK boundL tailCount parity row col
      else 0
  have hBound :
      ∀ row col : Fin (2 * boundL),
        0 ≤ entryDegree boundK boundL tailCount row col →
          (8 : ℤ) * entryDegree boundK boundL tailCount row col ≤ rowW row + colW col := by
    intro row col hNonneg
    have hPre := hBlockIneq row (perm.symm col)
    rw [Equiv.apply_symm_apply] at hPre
    by_cases hSame :
        rowBlock boundL tailCount shift row = rowBlock boundL tailCount shift (perm.symm col)
    · exact le_of_eq (hPre.1 hSame).symm
    · exact le_of_lt (hPre.2 hSame hNonneg)
  have hLeadTri :
      (leadMat.submatrix id perm).BlockTriangular (rowBlock boundL tailCount shift) := by
    intro row col hLt
    rw [Matrix.submatrix_apply]
    dsimp only [id_eq, leadMat]
    split_ifs with hCond
    · exfalso
      have hStrict := (hBlockIneq row col).2 (ne_of_gt hLt) hCond.1
      omega
    · rfl
  have hLeadDiag :
      ∀ row col : Fin (2 * boundL),
        rowBlock boundL tailCount shift row = rowBlock boundL tailCount shift col →
          leadMat row (perm col) =
            entryLeadCoeff F boundK boundL tailCount parity row (perm col) := by
    intro row col hSame
    dsimp only [leadMat]
    have hTight := (hBlockIneq row col).1 hSame
    split_ifs with hCond
    · rfl
    · have hDegNeg : entryDegree boundK boundL tailCount row (perm col) < 0 := by
        by_contra hNotNeg
        exact hCond ⟨not_lt.mp hNotNeg, hTight⟩
      exact (entryLeadCoeff_eq_nil_of_entryDegree_neg boundK boundL tailCount parity row
        (perm col) hDegNeg).symm
  obtain ⟨sign, hSign, hDetEq⟩ :=
    det_eq_signed_blockDetRat_of_blockTriangular boundK boundL tailCount shift parity
      (le_of_lt hShiftLt) (by omega) hLower leadMat (Or.inl hLeadTri) hLeadDiag
  have hDetNe : leadMat.det ≠ 0 := by
    rw [hDetEq]
    have hRatNe : (sign : ℚ) * blockDetRat boundK boundL tailCount shift ≠ 0 := by
      refine mul_ne_zero ?_ (ne_of_gt (blockDetRat_pos boundK boundL tailCount shift))
      rcases hSign with rfl | rfl <;> norm_num
    exact Rat.cast_ne_zero.mpr hRatNe
  exact reducedLefschetzMatrix_det_natDegree_of_weights boundK boundL tailCount parity
    8 (exactDetDegree boundK boundL tailCount) (by decide) rowW colW hTot hBound leadMat
    (fun _ _ => rfl) hDetNe

/-- Tie-regime dual weight inequality `entryDegree ≤ rowW + colW`. -/
private lemma tie_dual_bound
    (boundK boundL tailCount shift : ℕ)
    (hK : 1 ≤ boundK) (hTail : 1 ≤ tailCount)
    (hLower : boundK + tailCount ≤ boundL) (hUpper : boundL ≤ 2 * boundK)
    (hTieEq : linearSlope boundK boundL tailCount = 6 * (shift : ℤ) + 3) :
    let delta := gapDelta boundK boundL
    let cInt : ℤ := (boundK : ℤ) - (delta : ℤ) - (tailCount : ℤ) + 3 * (shift : ℤ) + 1
    let rowW := dualRowWeight boundL tailCount shift 1 1 cInt (shift : ℤ)
    let colW := dualColWeight boundK boundL tailCount shift 1 1 cInt (shift : ℤ)
    ∀ row col : Fin (2 * boundL),
      0 ≤ entryDegree boundK boundL tailCount row col →
        (1 : ℤ) * entryDegree boundK boundL tailCount row col ≤ rowW row + colW col := by
  intro delta cInt rowW colW
  have hDeltaCast : (delta : ℤ) = (boundL : ℤ) - (boundK : ℤ) := by
    dsimp [delta, gapDelta]; omega
  have hSlopeDelta : (delta : ℤ) - (boundK : ℤ) + 2 * (tailCount : ℤ) = 6 * (shift : ℤ) + 3 := by
    dsimp [linearSlope] at hTieEq; omega
  have hShiftLe : shift ≤ tailCount := by omega
  let permLo := blockColPerm boundL tailCount shift hShiftLe (by omega)
  suffices hPerm :
      ∀ row col : Fin (2 * boundL),
        0 ≤ entryDegree boundK boundL tailCount row (permLo col) →
          entryDegree boundK boundL tailCount row (permLo col) ≤ rowW row + colW (permLo col) by
    intro row col hNonneg
    rw [one_mul]
    have hPre := hPerm row (permLo.symm col)
    rw [Equiv.apply_symm_apply] at hPre
    exact hPre hNonneg
  intro row col _
  have hR := dualRowWeight_by_block boundL tailCount shift 1 1 cInt (shift : ℤ)
    hShiftLe (by omega) row
  have hC := dualColWeight_perm_by_block boundK boundL tailCount shift 1 1 cInt (shift : ℤ)
    hShiftLe (by omega) col
  cases hRB : rowBlock boundL tailCount shift row <;>
  cases hCB : rowBlock boundL tailCount shift col
  · rcases hR.1 hRB with ⟨hRL, hRW⟩; rcases hC.1 hCB with ⟨hCL, hCV, hCW⟩
    dsimp only [rowW, colW, entryDegree, cInt]; rw [hRW, hCW, hCV, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]; omega
  · rcases hR.1 hRB with ⟨hRL, hRW⟩; rcases hC.2.1 hCB with ⟨hCG, hCL, hCV, hCW⟩
    dsimp only [rowW, colW, entryDegree, cInt]; rw [hRW, hCW, hCV, ite_eq_left (by omega), ite_eq_left (by omega)]; omega
  · rcases hR.1 hRB with ⟨hRL, hRW⟩; rcases hC.2.2.1 hCB with ⟨hCG, hCL, hCV, hCW⟩
    dsimp only [rowW, colW, entryDegree, cInt]; rw [hRW, hCW, hCV, ite_eq_left (by omega), ite_eq_left (by omega)]; omega
  · rcases hR.1 hRB with ⟨hRL, hRW⟩; rcases hC.2.2.2 hCB with ⟨hCG, hCV, hCW⟩
    dsimp only [rowW, colW, entryDegree, cInt]; rw [hRW, hCW, hCV, ite_eq_right (by omega), ite_eq_left (by omega)]; omega
  · rcases hR.2.1 hRB with ⟨hRG, hRL, hRW⟩; rcases hC.1 hCB with ⟨hCL, hCV, hCW⟩
    dsimp only [rowW, colW, entryDegree, cInt]; rw [hRW, hCW, hCV, ite_eq_right (by omega), ite_eq_left hRL, Nat.add_sub_cancel_left]; omega
  · rcases hR.2.1 hRB with ⟨hRG, hRL, hRW⟩; rcases hC.2.1 hCB with ⟨hCG, hCL, hCV, hCW⟩
    dsimp only [rowW, colW, entryDegree, cInt]; rw [hRW, hCW, hCV, ite_eq_left (by omega), ite_eq_left hRL]; omega
  · rcases hR.2.1 hRB with ⟨hRG, hRL, hRW⟩; rcases hC.2.2.1 hCB with ⟨hCG, hCL, hCV, hCW⟩
    dsimp only [rowW, colW, entryDegree, cInt]; rw [hRW, hCW, hCV, ite_eq_left (by omega), ite_eq_left hRL]; omega
  · rcases hR.2.1 hRB with ⟨hRG, hRL, hRW⟩; rcases hC.2.2.2 hCB with ⟨hCG, hCV, hCW⟩
    dsimp only [rowW, colW, entryDegree, cInt]; rw [hRW, hCW, hCV, ite_eq_right (by omega), ite_eq_left hRL]; omega
  · rcases hR.2.2.1 hRB with ⟨hRG, hRL, hRW⟩; rcases hC.1 hCB with ⟨hCL, hCV, hCW⟩
    dsimp only [rowW, colW, entryDegree, cInt]; rw [hRW, hCW, hCV, ite_eq_right (by omega), ite_eq_right (not_lt.mpr hRG)]; omega
  · rcases hR.2.2.1 hRB with ⟨hRG, hRL, hRW⟩; rcases hC.2.1 hCB with ⟨hCG, hCL, hCV, hCW⟩
    dsimp only [rowW, colW, entryDegree, cInt]; rw [hRW, hCW, hCV, ite_eq_left (by omega), ite_eq_right (not_lt.mpr hRG)]; omega
  · rcases hR.2.2.1 hRB with ⟨hRG, hRL, hRW⟩; rcases hC.2.2.1 hCB with ⟨hCG, hCL, hCV, hCW⟩
    dsimp only [rowW, colW, entryDegree, cInt]; rw [hRW, hCW, hCV, ite_eq_left (by omega), ite_eq_right (not_lt.mpr hRG)]; omega
  · rcases hR.2.2.1 hRB with ⟨hRG, hRL, hRW⟩; rcases hC.2.2.2 hCB with ⟨hCG, hCV, hCW⟩
    dsimp only [rowW, colW, entryDegree, cInt]; rw [hRW, hCW, hCV, ite_eq_right (by omega), ite_eq_right (not_lt.mpr hRG)]; omega
  · rcases hR.2.2.2 hRB with ⟨hRG, hRW⟩; rcases hC.1 hCB with ⟨hCL, hCV, hCW⟩
    dsimp only [rowW, colW, entryDegree, cInt]; rw [hRW, hCW, hCV, ite_eq_right (by omega), ite_eq_right (by omega)]; omega
  · rcases hR.2.2.2 hRB with ⟨hRG, hRW⟩; rcases hC.2.1 hCB with ⟨hCG, hCL, hCV, hCW⟩
    dsimp only [rowW, colW, entryDegree, cInt]; rw [hRW, hCW, hCV, ite_eq_left (by omega), ite_eq_right (by omega)]; omega
  · rcases hR.2.2.2 hRB with ⟨hRG, hRW⟩; rcases hC.2.2.1 hCB with ⟨hCG, hCL, hCV, hCW⟩
    dsimp only [rowW, colW, entryDegree, cInt]; rw [hRW, hCW, hCV, ite_eq_left (by omega), ite_eq_right (by omega)]; omega
  · rcases hR.2.2.2 hRB with ⟨hRG, hRW⟩; rcases hC.2.2.2 hCB with ⟨hCG, hCV, hCW⟩
    dsimp only [rowW, colW, entryDegree, cInt]; rw [hRW, hCW, hCV, ite_eq_right (by omega), ite_eq_right (by omega)]; omega

/-- Lower block-triangularity and diagonal blocks of `matBot` at a tie point. -/
private lemma tie_matBot_blockProps
    (boundK boundL tailCount shift : ℕ) (parity : Bool)
    (hK : 1 ≤ boundK) (hTail : 1 ≤ tailCount)
    (hLower : boundK + tailCount ≤ boundL) (hUpper : boundL ≤ 2 * boundK)
    (hTieEq : linearSlope boundK boundL tailCount = 6 * (shift : ℤ) + 3) :
    let delta := gapDelta boundK boundL
    let cInt : ℤ := (boundK : ℤ) - (delta : ℤ) - (tailCount : ℤ) + 3 * (shift : ℤ) + 1
    let rowW := dualRowWeight boundL tailCount shift 1 1 cInt (shift : ℤ)
    let colW := dualColWeight boundK boundL tailCount shift 1 1 cInt (shift : ℤ)
    let leadMat : Matrix (Fin (2 * boundL)) (Fin (2 * boundL)) F :=
      fun row col =>
        if 0 ≤ entryDegree boundK boundL tailCount row col ∧
            rowW row + colW col = (1 : ℤ) * entryDegree boundK boundL tailCount row col
        then entryLeadCoeff F boundK boundL tailCount parity row col
        else 0
    let pivCol : Fin (2 * boundL) := ⟨2 * boundL - tailCount + shift, by
      dsimp [linearSlope] at hTieEq; omega⟩
    let colBot : Fin (2 * boundL) → F :=
      fun row => if row.val < boundL then 0 else leadMat row pivCol
    let matBot := leadMat.updateCol pivCol colBot
    let hShiftLe : shift ≤ tailCount := by dsimp [linearSlope] at hTieEq; omega
    let permLo := blockColPerm boundL tailCount shift hShiftLe (by omega)
    (matBot.submatrix id permLo)ᵀ.BlockTriangular (rowBlock boundL tailCount shift) ∧
    (∀ row col : Fin (2 * boundL),
      rowBlock boundL tailCount shift row = rowBlock boundL tailCount shift col →
        matBot row (permLo col) =
          entryLeadCoeff F boundK boundL tailCount parity row (permLo col)) := by
  intro delta cInt rowW colW leadMat pivCol colBot matBot hShiftLe permLo
  have hDeltaCast : (delta : ℤ) = (boundL : ℤ) - (boundK : ℤ) := by
    dsimp [delta, gapDelta]; omega
  have hSlopeDelta : (delta : ℤ) - (boundK : ℤ) + 2 * (tailCount : ℤ) = 6 * (shift : ℤ) + 3 := by
    dsimp [linearSlope] at hTieEq; omega
  refine ⟨?_, ?_⟩
  · intro col row hLt
    dsimp only [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, matBot]
    have hR := dualRowWeight_by_block boundL tailCount shift 1 1 cInt (shift : ℤ)
      hShiftLe (by omega) row
    have hC := dualColWeight_perm_by_block boundK boundL tailCount shift 1 1 cInt (shift : ℤ)
      hShiftLe (by omega) col
    by_cases hPiv : permLo col = pivCol
    · rw [hPiv, Matrix.updateCol_self]
      dsimp only [colBot]
      by_cases hTop : row.val < boundL
      · rw [ite_eq_left hTop]
      · rw [ite_eq_right hTop]
        dsimp only [leadMat]
        split_ifs with hCond
        · exfalso
          have hPivVal : (blockColPerm boundL tailCount shift hShiftLe (by omega) col).val =
              2 * boundL - tailCount + shift := by
            simpa [pivCol, permLo] using congr_arg Fin.val hPiv
          have hColBlk : rowBlock boundL tailCount shift col = .botRight := by
            cases hCB : rowBlock boundL tailCount shift col
            · rcases hC.1 hCB with ⟨hCL, hCV, _⟩; omega
            · rcases hC.2.1 hCB with ⟨hCG, hCL, hCV, _⟩; omega
            · rcases hC.2.2.1 hCB with ⟨hCG, hCL, hCV, _⟩; omega
            · rfl
          rw [hColBlk] at hLt
          cases hRB : rowBlock boundL tailCount shift row
          · rcases hR.1 hRB with ⟨hRL, _⟩; omega
          · rcases hR.2.1 hRB with ⟨_, hRL, _⟩; omega
          · rcases hR.2.2.1 hRB with ⟨hRG, hRL, hRW⟩
            have hCW : colW pivCol = 0 := by
              dsimp only [colW, dualColWeight, pivCol]
              rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
            have hDeg : entryDegree boundK boundL tailCount row pivCol = 0 := by
              dsimp only [entryDegree, pivCol]
              rw [ite_eq_right (by omega), ite_eq_right hTop]
            dsimp only [rowW] at hCond
            rw [hRW, hCW, hDeg] at hCond
            omega
          · rw [hRB] at hLt
            exact lt_irrefl _ hLt
        · rfl
    · rw [Matrix.updateCol_ne hPiv]
      dsimp only [leadMat]
      split_ifs with hCond
      · exfalso
        have hPivNeVal : (blockColPerm boundL tailCount shift hShiftLe (by omega) col).val ≠
            2 * boundL - tailCount + shift := fun hV => hPiv (Fin.ext (by simpa [pivCol, permLo] using hV))
        cases hRB : rowBlock boundL tailCount shift row <;>
        cases hCB : rowBlock boundL tailCount shift col <;>
        rw [hRB, hCB] at hLt
        all_goals
          try exact False.elim ((by decide : ¬ _ < _) hLt)
        · rcases hR.1 hRB with ⟨hRL, hRW⟩; rcases hC.2.1 hCB with ⟨hCG, hCL, hCV, hCW⟩
          dsimp only [rowW, colW, entryDegree, cInt] at hCond
          rw [hRW, hCW, hCV, ite_eq_left (by omega), ite_eq_left (by omega)] at hCond; omega
        · rcases hR.1 hRB with ⟨hRL, hRW⟩; rcases hC.2.2.1 hCB with ⟨hCG, hCL, hCV, hCW⟩
          dsimp only [rowW, colW, entryDegree, cInt] at hCond
          rw [hRW, hCW, hCV, ite_eq_left (by omega), ite_eq_left (by omega)] at hCond; omega
        · rcases hR.1 hRB with ⟨hRL, hRW⟩; rcases hC.2.2.2 hCB with ⟨hCG, hCV, hCW⟩
          dsimp only [rowW, colW, entryDegree, cInt] at hCond
          rw [hRW, hCW, hCV, ite_eq_right (by omega), ite_eq_left (by omega)] at hCond; omega
        · rcases hR.2.1 hRB with ⟨hRG, hRL, hRW⟩; rcases hC.2.2.1 hCB with ⟨hCG, hCL, hCV, hCW⟩
          dsimp only [rowW, colW, entryDegree, cInt] at hCond
          rw [hRW, hCW, hCV, ite_eq_left (by omega), ite_eq_left hRL] at hCond; omega
        · rcases hR.2.1 hRB with ⟨hRG, hRL, hRW⟩; rcases hC.2.2.2 hCB with ⟨hCG, hCV, hCW⟩
          dsimp only [rowW, colW, entryDegree, cInt] at hCond
          rw [hRW, hCW, hCV, ite_eq_right (by omega), ite_eq_left hRL] at hCond; omega
        · rcases hR.2.2.1 hRB with ⟨hRG, hRL, hRW⟩; rcases hC.2.2.2 hCB with ⟨hCG, hCV, hCW⟩
          dsimp only [rowW, colW, entryDegree, cInt] at hCond
          rw [hRW, hCW, hCV, ite_eq_right (by omega), ite_eq_right (not_lt.mpr hRG)] at hCond; omega
      · rfl
  · intro row col hSame
    have hR := dualRowWeight_by_block boundL tailCount shift 1 1 cInt (shift : ℤ)
      hShiftLe (by omega) row
    have hC := dualColWeight_perm_by_block boundK boundL tailCount shift 1 1 cInt (shift : ℤ)
      hShiftLe (by omega) col
    have hMatEqLead : matBot row (permLo col) = leadMat row (permLo col) := by
      dsimp only [matBot]
      by_cases hPiv : permLo col = pivCol
      · rw [hPiv, Matrix.updateCol_self]
        have hPivVal : (blockColPerm boundL tailCount shift hShiftLe (by omega) col).val =
            2 * boundL - tailCount + shift := by
          simpa [pivCol, permLo] using congr_arg Fin.val hPiv
        have hColBlk : rowBlock boundL tailCount shift col = .botRight := by
          cases hCB : rowBlock boundL tailCount shift col
          · rcases hC.1 hCB with ⟨hCL, hCV, _⟩; omega
          · rcases hC.2.1 hCB with ⟨hCG, hCL, hCV, _⟩; omega
          · rcases hC.2.2.1 hCB with ⟨hCG, hCL, hCV, _⟩; omega
          · rfl
        rw [hColBlk] at hSame
        rcases hR.2.2.2 hSame with ⟨hRG, _⟩
        dsimp only [colBot]
        rw [ite_eq_right (by omega)]
      · rw [Matrix.updateCol_ne hPiv]
    rw [hMatEqLead]
    dsimp only [leadMat]
    have hTight :
        rowW row + colW (permLo col) =
          (1 : ℤ) * entryDegree boundK boundL tailCount row (permLo col) := by
      cases hRB : rowBlock boundL tailCount shift row
      · have hCB : rowBlock boundL tailCount shift col = .topRight := hSame.symm.trans hRB
        rcases hR.1 hRB with ⟨hRL, hRW⟩; rcases hC.1 hCB with ⟨hCL, hCV, hCW⟩
        dsimp only [rowW, colW, entryDegree, cInt]
        rw [hRW, hCW, hCV, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]; omega
      · have hCB : rowBlock boundL tailCount shift col = .topLeft := hSame.symm.trans hRB
        rcases hR.2.1 hRB with ⟨hRG, hRL, hRW⟩; rcases hC.2.1 hCB with ⟨hCG, hCL, hCV, hCW⟩
        dsimp only [rowW, colW, entryDegree, cInt]
        rw [hRW, hCW, hCV, ite_eq_left (by omega), ite_eq_left hRL]; omega
      · have hCB : rowBlock boundL tailCount shift col = .botMid := hSame.symm.trans hRB
        rcases hR.2.2.1 hRB with ⟨hRG, hRL, hRW⟩; rcases hC.2.2.1 hCB with ⟨hCG, hCL, hCV, hCW⟩
        dsimp only [rowW, colW, entryDegree, cInt]
        rw [hRW, hCW, hCV, ite_eq_left (by omega), ite_eq_right (not_lt.mpr hRG)]; omega
      · have hCB : rowBlock boundL tailCount shift col = .botRight := hSame.symm.trans hRB
        rcases hR.2.2.2 hRB with ⟨hRG, hRW⟩; rcases hC.2.2.2 hCB with ⟨hCG, hCV, hCW⟩
        dsimp only [rowW, colW, entryDegree, cInt]
        rw [hRW, hCW, hCV, ite_eq_right (by omega), ite_eq_right (by omega)]; omega
    split_ifs with hCond
    · rfl
    · have hDegNeg : entryDegree boundK boundL tailCount row (permLo col) < 0 := by
        by_contra hNotNeg
        exact hCond ⟨not_lt.mp hNotNeg, hTight⟩
      exact (entryLeadCoeff_eq_nil_of_entryDegree_neg boundK boundL tailCount parity row
        (permLo col) hDegNeg).symm

/-- Upper block-triangularity and diagonal blocks of `matTop` at a tie point (shifted to `shift + 1`). -/
private lemma tie_matTop_blockProps
    (boundK boundL tailCount shift : ℕ) (parity : Bool)
    (hK : 1 ≤ boundK) (hTail : 1 ≤ tailCount)
    (hLower : boundK + tailCount ≤ boundL) (hUpper : boundL ≤ 2 * boundK)
    (hTieEq : linearSlope boundK boundL tailCount = 6 * (shift : ℤ) + 3) :
    let delta := gapDelta boundK boundL
    let cInt : ℤ := (boundK : ℤ) - (delta : ℤ) - (tailCount : ℤ) + 3 * (shift : ℤ) + 1
    let rowW := dualRowWeight boundL tailCount shift 1 1 cInt (shift : ℤ)
    let colW := dualColWeight boundK boundL tailCount shift 1 1 cInt (shift : ℤ)
    let leadMat : Matrix (Fin (2 * boundL)) (Fin (2 * boundL)) F :=
      fun row col =>
        if 0 ≤ entryDegree boundK boundL tailCount row col ∧
            rowW row + colW col = (1 : ℤ) * entryDegree boundK boundL tailCount row col
        then entryLeadCoeff F boundK boundL tailCount parity row col
        else 0
    let pivCol : Fin (2 * boundL) := ⟨2 * boundL - tailCount + shift, by
      dsimp [linearSlope] at hTieEq; omega⟩
    let colTop : Fin (2 * boundL) → F :=
      fun row => if row.val < boundL then leadMat row pivCol else 0
    let matTop := leadMat.updateCol pivCol colTop
    let hShiftSuccLe : shift + 1 ≤ tailCount := by dsimp [linearSlope] at hTieEq; omega
    let permHi := blockColPerm boundL tailCount (shift + 1) hShiftSuccLe (by omega)
    (matTop.submatrix id permHi).BlockTriangular (rowBlock boundL tailCount (shift + 1)) ∧
    (∀ row col : Fin (2 * boundL),
      rowBlock boundL tailCount (shift + 1) row = rowBlock boundL tailCount (shift + 1) col →
        matTop row (permHi col) =
          entryLeadCoeff F boundK boundL tailCount parity row (permHi col)) := by
  intro delta cInt rowW colW leadMat pivCol colTop matTop hShiftSuccLe permHi
  have hDeltaCast : (delta : ℤ) = (boundL : ℤ) - (boundK : ℤ) := by
    dsimp [delta, gapDelta]; omega
  have hSlopeDelta : (delta : ℤ) - (boundK : ℤ) + 2 * (tailCount : ℤ) = 6 * (shift : ℤ) + 3 := by
    dsimp [linearSlope] at hTieEq; omega
  have hPivBlk :
      ∀ col : Fin (2 * boundL), permHi col = pivCol →
        rowBlock boundL tailCount (shift + 1) col = .topRight := by
    intro col hPiv
    have hPivVal : (blockColPerm boundL tailCount (shift + 1) hShiftSuccLe (by omega) col).val =
        2 * boundL - tailCount + shift := by
      simpa [pivCol, permHi] using congr_arg Fin.val hPiv
    cases hCB : rowBlock boundL tailCount (shift + 1) col
    · rfl
    · rcases (rowBlock_eq_topLeft_iff boundL tailCount (shift + 1) col).mp hCB with ⟨hCG, hCL⟩
      have hCV := blockColPerm_val_mid boundL tailCount (shift + 1) hShiftSuccLe (by omega) col hCG (by omega)
      omega
    · rcases (rowBlock_eq_botMid_iff boundL tailCount (shift + 1) col (by omega)).mp hCB with ⟨hCG, hCL⟩
      have hCV := blockColPerm_val_mid boundL tailCount (shift + 1) hShiftSuccLe (by omega) col (by omega) hCL
      omega
    · have hCG := (rowBlock_eq_botRight_iff boundL tailCount (shift + 1) col (by omega)).mp hCB
      have hCV := blockColPerm_val_ge boundL tailCount (shift + 1) hShiftSuccLe (by omega) col hCG
      omega
  refine ⟨?_, ?_⟩
  · intro row col hLt
    dsimp only [Matrix.submatrix_apply, id_eq, matTop]
    by_cases hPiv : permHi col = pivCol
    · rw [hPiv, Matrix.updateCol_self]
      dsimp only [colTop]
      by_cases hTop : row.val < boundL
      · rw [ite_eq_left hTop]
        dsimp only [leadMat]
        split_ifs with hCond
        · exfalso
          rw [hPivBlk col hPiv] at hLt
          have hRowGe : shift + 1 ≤ row.val := by
            by_contra hRowLt
            have hRB : rowBlock boundL tailCount (shift + 1) row = .topRight :=
              (rowBlock_eq_topRight_iff boundL tailCount (shift + 1) row).mpr (by omega)
            rw [hRB] at hLt
            exact lt_irrefl _ hLt
          have hRW : rowW row = ((row.val : ℤ) + 1) + cInt := by
            dsimp only [rowW, dualRowWeight]
            rw [ite_eq_right (by omega), ite_eq_left hTop, one_mul]
          have hCW : colW pivCol = 0 := by
            dsimp only [colW, dualColWeight, pivCol]
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          have hDeg :
              entryDegree boundK boundL tailCount row pivCol =
                ((tailCount - 1 : ℕ) : ℤ) - (shift : ℤ) - (row.val : ℤ) := by
            dsimp only [entryDegree, pivCol]
            rw [ite_eq_right (by omega), ite_eq_left hTop, Nat.add_sub_cancel_left]
          rw [hRW, hCW, hDeg] at hCond
          dsimp only [cInt] at hCond
          omega
        · rfl
      · rw [ite_eq_right hTop]
    · rw [Matrix.updateCol_ne hPiv]
      dsimp only [leadMat]
      split_ifs with hCond
      · exfalso
        have hPivNeVal : (blockColPerm boundL tailCount (shift + 1) hShiftSuccLe (by omega) col).val ≠
            2 * boundL - tailCount + shift := fun hV =>
          hPiv (Fin.ext (by simpa [pivCol, permHi] using hV))
        cases hRB : rowBlock boundL tailCount (shift + 1) row <;>
        cases hCB : rowBlock boundL tailCount (shift + 1) col <;>
        rw [hRB, hCB] at hLt
        all_goals
          try exact False.elim ((by decide : ¬ _ < _) hLt)
        · -- (R2', C1')
          rcases (rowBlock_eq_topLeft_iff boundL tailCount (shift + 1) row).mp hRB with ⟨hRG, hRL⟩
          have hCL := (rowBlock_eq_topRight_iff boundL tailCount (shift + 1) col).mp hCB
          have hCV := blockColPerm_val_lt boundL tailCount (shift + 1) hShiftSuccLe (by omega) col hCL
          have hRW : rowW row = ((row.val : ℤ) + 1) + cInt := by
            dsimp only [rowW, dualRowWeight]; rw [ite_eq_right (by omega), ite_eq_left hRL, one_mul]
          have hCW : colW (permHi col) = (shift : ℤ) - (col.val : ℤ) := by
            dsimp only [colW, dualColWeight, permHi]
            rw [hCV, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
              Nat.add_sub_cancel_left, one_mul]
          have hDeg :
              entryDegree boundK boundL tailCount row (permHi col) =
                ((tailCount - 1 : ℕ) : ℤ) - (col.val : ℤ) - (row.val : ℤ) := by
            dsimp only [entryDegree, permHi]
            rw [hCV, ite_eq_right (by omega), ite_eq_left hRL, Nat.add_sub_cancel_left]
          rw [hRW, hCW, hDeg] at hCond; dsimp only [cInt] at hCond; omega
        · -- (R3', C1')
          rcases (rowBlock_eq_botMid_iff boundL tailCount (shift + 1) row (by omega)).mp hRB with ⟨hRG, hRL⟩
          have hCL := (rowBlock_eq_topRight_iff boundL tailCount (shift + 1) col).mp hCB
          have hCV := blockColPerm_val_lt boundL tailCount (shift + 1) hShiftSuccLe (by omega) col hCL
          have hRW : rowW row = ((2 * boundL - tailCount + shift : ℕ) : ℤ) - (row.val : ℤ) := by
            dsimp only [rowW, dualRowWeight]
            rw [ite_eq_right (by omega), ite_eq_right (not_lt.mpr hRG)]
            by_cases hRltS : row.val < 2 * boundL - tailCount + shift
            · rw [ite_eq_left hRltS]; omega
            · rw [ite_eq_right hRltS]; omega
          have hCW : colW (permHi col) = (shift : ℤ) - (col.val : ℤ) := by
            dsimp only [colW, dualColWeight, permHi]
            rw [hCV, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
              Nat.add_sub_cancel_left, one_mul]
          have hDeg : entryDegree boundK boundL tailCount row (permHi col) = 0 := by
            dsimp only [entryDegree, permHi]; rw [hCV, ite_eq_right (by omega), ite_eq_right (not_lt.mpr hRG)]
          rw [hRW, hCW, hDeg] at hCond; omega
        · -- (R3', C2')
          rcases (rowBlock_eq_botMid_iff boundL tailCount (shift + 1) row (by omega)).mp hRB with ⟨hRG, hRL⟩
          rcases (rowBlock_eq_topLeft_iff boundL tailCount (shift + 1) col).mp hCB with ⟨hCG, hCL⟩
          have hCV := blockColPerm_val_mid boundL tailCount (shift + 1) hShiftSuccLe (by omega) col hCG (by omega)
          have hRW : rowW row = ((2 * boundL - tailCount + shift : ℕ) : ℤ) - (row.val : ℤ) := by
            dsimp only [rowW, dualRowWeight]
            rw [ite_eq_right (by omega), ite_eq_right (not_lt.mpr hRG)]
            by_cases hRltS : row.val < 2 * boundL - tailCount + shift
            · rw [ite_eq_left hRltS]; omega
            · rw [ite_eq_right hRltS]; omega
          have hCW : colW (permHi col) = (boundK : ℤ) - (((col.val - (shift + 1) : ℕ) : ℤ) + 1) - cInt := by
            dsimp only [colW, dualColWeight, permHi]; rw [hCV, ite_eq_left (by omega), one_mul]
          have hDeg :
              entryDegree boundK boundL tailCount row (permHi col) =
                ((col.val - (shift + 1) : ℕ) : ℤ) - (row.val : ℤ) + (delta : ℤ) := by
            dsimp only [entryDegree, permHi]; rw [hCV, ite_eq_left (by omega), ite_eq_right (not_lt.mpr hRG)]
          rw [hRW, hCW, hDeg] at hCond; dsimp only [cInt] at hCond; omega
        · -- (R4', C1')
          have hRG := (rowBlock_eq_botRight_iff boundL tailCount (shift + 1) row (by omega)).mp hRB
          have hCL := (rowBlock_eq_topRight_iff boundL tailCount (shift + 1) col).mp hCB
          have hCV := blockColPerm_val_lt boundL tailCount (shift + 1) hShiftSuccLe (by omega) col hCL
          have hRW : rowW row = 0 := by
            dsimp only [rowW, dualRowWeight]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          have hCW : colW (permHi col) = (shift : ℤ) - (col.val : ℤ) := by
            dsimp only [colW, dualColWeight, permHi]
            rw [hCV, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
              Nat.add_sub_cancel_left, one_mul]
          have hDeg : entryDegree boundK boundL tailCount row (permHi col) = 0 := by
            dsimp only [entryDegree, permHi]; rw [hCV, ite_eq_right (by omega), ite_eq_right (by omega)]
          rw [hRW, hCW, hDeg] at hCond; omega
        · -- (R4', C2')
          have hRG := (rowBlock_eq_botRight_iff boundL tailCount (shift + 1) row (by omega)).mp hRB
          rcases (rowBlock_eq_topLeft_iff boundL tailCount (shift + 1) col).mp hCB with ⟨hCG, hCL⟩
          have hCV := blockColPerm_val_mid boundL tailCount (shift + 1) hShiftSuccLe (by omega) col hCG (by omega)
          have hRW : rowW row = 0 := by
            dsimp only [rowW, dualRowWeight]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          have hCW : colW (permHi col) = (boundK : ℤ) - (((col.val - (shift + 1) : ℕ) : ℤ) + 1) - cInt := by
            dsimp only [colW, dualColWeight, permHi]; rw [hCV, ite_eq_left (by omega), one_mul]
          have hDeg :
              entryDegree boundK boundL tailCount row (permHi col) =
                ((col.val - (shift + 1) : ℕ) : ℤ) - (row.val : ℤ) + (delta : ℤ) := by
            dsimp only [entryDegree, permHi]; rw [hCV, ite_eq_left (by omega), ite_eq_right (by omega)]
          rw [hRW, hCW, hDeg] at hCond; dsimp only [cInt] at hCond; omega
        · -- (R4', C3')
          have hRG := (rowBlock_eq_botRight_iff boundL tailCount (shift + 1) row (by omega)).mp hRB
          rcases (rowBlock_eq_botMid_iff boundL tailCount (shift + 1) col (by omega)).mp hCB with ⟨hCG, hCL⟩
          have hCV := blockColPerm_val_mid boundL tailCount (shift + 1) hShiftSuccLe (by omega) col (by omega) hCL
          have hRW : rowW row = 0 := by
            dsimp only [rowW, dualRowWeight]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          have hCW :
              colW (permHi col) =
                ((col.val - (shift + 1) : ℕ) : ℤ) + (delta : ℤ) -
                  ((2 * boundL - tailCount + shift : ℕ) : ℤ) := by
            dsimp only [colW, dualColWeight, permHi]
            rw [hCV]
            by_cases hCLt : col.val - (shift + 1) < boundL - shift
            · rw [ite_eq_left hCLt]; dsimp only [cInt]; omega
            · rw [ite_eq_right hCLt, ite_eq_left (by omega)]; omega
          have hDeg :
              entryDegree boundK boundL tailCount row (permHi col) =
                ((col.val - (shift + 1) : ℕ) : ℤ) - (row.val : ℤ) + (delta : ℤ) := by
            dsimp only [entryDegree, permHi]; rw [hCV, ite_eq_left (by omega), ite_eq_right (by omega)]
          rw [hRW, hCW, hDeg] at hCond; omega
      · rfl
  · intro row col hSame
    have hMatEqLead : matTop row (permHi col) = leadMat row (permHi col) := by
      dsimp only [matTop]
      by_cases hPiv : permHi col = pivCol
      · rw [hPiv, Matrix.updateCol_self]
        rw [hPivBlk col hPiv] at hSame
        have hRL := (rowBlock_eq_topRight_iff boundL tailCount (shift + 1) row).mp hSame
        dsimp only [colTop]
        rw [ite_eq_left (by omega)]
      · rw [Matrix.updateCol_ne hPiv]
    rw [hMatEqLead]
    dsimp only [leadMat]
    have hTight :
        rowW row + colW (permHi col) =
          (1 : ℤ) * entryDegree boundK boundL tailCount row (permHi col) := by
      cases hRB : rowBlock boundL tailCount (shift + 1) row
      · have hCB : rowBlock boundL tailCount (shift + 1) col = .topRight := hSame.symm.trans hRB
        have hRL := (rowBlock_eq_topRight_iff boundL tailCount (shift + 1) row).mp hRB
        have hCL := (rowBlock_eq_topRight_iff boundL tailCount (shift + 1) col).mp hCB
        have hCV := blockColPerm_val_lt boundL tailCount (shift + 1) hShiftSuccLe (by omega) col hCL
        have hRW : rowW row = (tailCount : ℤ) - ((row.val : ℤ) + 1) - (shift : ℤ) := by
          dsimp only [rowW, dualRowWeight]
          by_cases hRltS : row.val < shift
          · rw [ite_eq_left hRltS, one_mul]
          · rw [ite_eq_right hRltS, ite_eq_left (by omega)]; dsimp only [cInt]; omega
        have hCW : colW (permHi col) = (shift : ℤ) - (col.val : ℤ) := by
          dsimp only [colW, dualColWeight, permHi]
          rw [hCV, ite_eq_right (by omega), ite_eq_right (by omega)]
          by_cases hCltS : 2 * boundL - tailCount + col.val < 2 * boundL - tailCount + shift
          · rw [ite_eq_left hCltS, Nat.add_sub_cancel_left, one_mul]
          · rw [ite_eq_right hCltS]; omega
        have hDeg :
            entryDegree boundK boundL tailCount row (permHi col) =
              ((tailCount - 1 : ℕ) : ℤ) - (col.val : ℤ) - (row.val : ℤ) := by
          dsimp only [entryDegree, permHi]
          rw [hCV, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
        rw [hRW, hCW, hDeg]; omega
      · have hCB : rowBlock boundL tailCount (shift + 1) col = .topLeft := hSame.symm.trans hRB
        rcases (rowBlock_eq_topLeft_iff boundL tailCount (shift + 1) row).mp hRB with ⟨hRG, hRL⟩
        rcases (rowBlock_eq_topLeft_iff boundL tailCount (shift + 1) col).mp hCB with ⟨hCG, hCL⟩
        have hCV := blockColPerm_val_mid boundL tailCount (shift + 1) hShiftSuccLe (by omega) col hCG (by omega)
        have hRW : rowW row = ((row.val : ℤ) + 1) + cInt := by
          dsimp only [rowW, dualRowWeight]; rw [ite_eq_right (by omega), ite_eq_left hRL, one_mul]
        have hCW : colW (permHi col) = (boundK : ℤ) - (((col.val - (shift + 1) : ℕ) : ℤ) + 1) - cInt := by
          dsimp only [colW, dualColWeight, permHi]; rw [hCV, ite_eq_left (by omega), one_mul]
        have hDeg :
            entryDegree boundK boundL tailCount row (permHi col) =
              (row.val : ℤ) - ((col.val - (shift + 1) : ℕ) : ℤ) + (boundK : ℤ) := by
          dsimp only [entryDegree, permHi]; rw [hCV, ite_eq_left (by omega), ite_eq_left hRL]
        rw [hRW, hCW, hDeg]; omega
      · have hCB : rowBlock boundL tailCount (shift + 1) col = .botMid := hSame.symm.trans hRB
        rcases (rowBlock_eq_botMid_iff boundL tailCount (shift + 1) row (by omega)).mp hRB with ⟨hRG, hRL⟩
        rcases (rowBlock_eq_botMid_iff boundL tailCount (shift + 1) col (by omega)).mp hCB with ⟨hCG, hCL⟩
        have hCV := blockColPerm_val_mid boundL tailCount (shift + 1) hShiftSuccLe (by omega) col (by omega) hCL
        have hRW : rowW row = ((2 * boundL - tailCount + shift : ℕ) : ℤ) - (row.val : ℤ) := by
          dsimp only [rowW, dualRowWeight]
          rw [ite_eq_right (by omega), ite_eq_right (not_lt.mpr hRG)]
          by_cases hRltS : row.val < 2 * boundL - tailCount + shift
          · rw [ite_eq_left hRltS]; omega
          · rw [ite_eq_right hRltS]; omega
        have hCW :
            colW (permHi col) =
              ((col.val - (shift + 1) : ℕ) : ℤ) + (delta : ℤ) -
                ((2 * boundL - tailCount + shift : ℕ) : ℤ) := by
          dsimp only [colW, dualColWeight, permHi]
          rw [hCV]
          by_cases hCLt : col.val - (shift + 1) < boundL - shift
          · rw [ite_eq_left hCLt]; dsimp only [cInt]; omega
          · rw [ite_eq_right hCLt, ite_eq_left (by omega)]; omega
        have hDeg :
            entryDegree boundK boundL tailCount row (permHi col) =
              ((col.val - (shift + 1) : ℕ) : ℤ) - (row.val : ℤ) + (delta : ℤ) := by
          dsimp only [entryDegree, permHi]; rw [hCV, ite_eq_left (by omega), ite_eq_right (not_lt.mpr hRG)]
        rw [hRW, hCW, hDeg]; omega
      · have hCB : rowBlock boundL tailCount (shift + 1) col = .botRight := hSame.symm.trans hRB
        have hRG := (rowBlock_eq_botRight_iff boundL tailCount (shift + 1) row (by omega)).mp hRB
        have hCG := (rowBlock_eq_botRight_iff boundL tailCount (shift + 1) col (by omega)).mp hCB
        have hCV := blockColPerm_val_ge boundL tailCount (shift + 1) hShiftSuccLe (by omega) col hCG
        have hRW : rowW row = 0 := by
          dsimp only [rowW, dualRowWeight]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        have hCW : colW (permHi col) = 0 := by
          dsimp only [colW, dualColWeight, permHi]; rw [hCV, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        have hDeg : entryDegree boundK boundL tailCount row (permHi col) = 0 := by
          dsimp only [entryDegree, permHi]; rw [hCV, ite_eq_right (by omega), ite_eq_right (by omega)]
        rw [hRW, hCW, hDeg]; omega
    split_ifs with hCond
    · rfl
    · have hDegNeg : entryDegree boundK boundL tailCount row (permHi col) < 0 := by
        by_contra hNotNeg
        exact hCond ⟨not_lt.mp hNotNeg, hTight⟩
      exact (entryLeadCoeff_eq_nil_of_entryDegree_neg boundK boundL tailCount parity row
        (permHi col) hDegNeg).symm

/-- Tie regime (`3 ≤ linearSlope ∧ linearSlope % 6 = 3`): integer dual weights (`scale = 1`)
and column splitting at `j* = 2 * boundL - tailCount + shift` give
`det(leadMat) = ± blockDetRat shift ± blockDetRat (shift + 1) ≠ 0`. -/
private lemma reducedLefschetzMatrix_det_tie [CharZero F]
    (boundK boundL tailCount : ℕ) (parity : Bool)
    (hK : 1 ≤ boundK) (hTail : 1 ≤ tailCount)
    (hLower : boundK + tailCount ≤ boundL) (hUpper : boundL ≤ 2 * boundK)
    (hSlopeGe : 3 ≤ linearSlope boundK boundL tailCount)
    (hSlopeMod : linearSlope boundK boundL tailCount % 6 = 3) :
    (reducedLefschetzMatrix F boundK boundL tailCount parity).det ≠ 0 ∧
    (reducedLefschetzMatrix F boundK boundL tailCount parity).det.natDegree =
      exactDetDegree boundK boundL tailCount := by
  set delta := gapDelta boundK boundL
  set slope := linearSlope boundK boundL tailCount
  set shift := optimalShift boundK boundL tailCount
  have hDeltaCast : (delta : ℤ) = (boundL : ℤ) - (boundK : ℤ) := by
    dsimp [delta, gapDelta]; omega
  have hSlopeDelta : slope = (delta : ℤ) - (boundK : ℤ) + 2 * (tailCount : ℤ) := by
    dsimp [slope, linearSlope]; omega
  have hTieEq : linearSlope boundK boundL tailCount = 6 * (shift : ℤ) + 3 := by
    have hNotLow : ¬ slope ≤ 2 := by omega
    have hShiftDef : shift = ((slope + 2) / 6).toNat := by
      dsimp [shift, optimalShift]
      rw [ite_eq_right hNotLow]
    have hDivNonneg : 0 ≤ (slope + 2) / 6 := by omega
    have hShiftCast : (shift : ℤ) = (slope + 2) / 6 := by
      rw [hShiftDef, Int.toNat_of_nonneg hDivNonneg]
    dsimp only [slope] at hShiftCast
    omega
  have hDoubleShiftLt : 2 * shift + 1 < tailCount := by omega
  have hShiftSuccLe : shift + 1 ≤ tailCount := by omega
  have hQuadNonneg : 0 ≤ quadTerm boundK boundL tailCount shift := by
    have hBase : 0 ≤ quadTerm boundK boundL tailCount 0 := by
      dsimp [quadTerm]
      nlinarith
    have hDiff : quadTerm boundK boundL tailCount 0 ≤ quadTerm boundK boundL tailCount shift := by
      dsimp [quadTerm]
      nlinarith
    omega
  let cInt : ℤ := (boundK : ℤ) - (delta : ℤ) - (tailCount : ℤ) + 3 * (shift : ℤ) + 1
  let rowW := dualRowWeight boundL tailCount shift 1 1 cInt (shift : ℤ)
  let colW := dualColWeight boundK boundL tailCount shift 1 1 cInt (shift : ℤ)
  have hTot :
      ((1 * exactDetDegree boundK boundL tailCount : ℕ) : ℤ) =
        (∑ row : Fin (2 * boundL), rowW row) + ∑ col : Fin (2 * boundL), colW col := by
    rw [sum_dualWeights_eq_quadTerm boundK boundL tailCount shift 1 1 cInt (shift : ℤ)
      (by omega) (by omega) (by omega)]
    dsimp [exactDetDegree]
    rw [one_mul, one_mul, Int.toNat_of_nonneg hQuadNonneg]
  have hBound := tie_dual_bound boundK boundL tailCount shift hK hTail hLower hUpper hTieEq
  let leadMat : Matrix (Fin (2 * boundL)) (Fin (2 * boundL)) F :=
    fun row col =>
      if 0 ≤ entryDegree boundK boundL tailCount row col ∧
          rowW row + colW col = (1 : ℤ) * entryDegree boundK boundL tailCount row col
      then entryLeadCoeff F boundK boundL tailCount parity row col
      else 0
  let pivCol : Fin (2 * boundL) := ⟨2 * boundL - tailCount + shift, by omega⟩
  let colBot : Fin (2 * boundL) → F := fun row => if row.val < boundL then 0 else leadMat row pivCol
  let colTop : Fin (2 * boundL) → F := fun row => if row.val < boundL then leadMat row pivCol else 0
  have hColSplit : leadMat = leadMat.updateCol pivCol (colBot + colTop) := by
    ext row col
    by_cases hEq : col = pivCol
    · subst hEq
      simp only [Matrix.updateCol_self, Pi.add_apply, colBot, colTop]
      split_ifs <;> simp
    · simp [Matrix.updateCol_ne hEq]
  let matBot : Matrix (Fin (2 * boundL)) (Fin (2 * boundL)) F := leadMat.updateCol pivCol colBot
  let matTop : Matrix (Fin (2 * boundL)) (Fin (2 * boundL)) F := leadMat.updateCol pivCol colTop
  have hDetSplit : leadMat.det = matBot.det + matTop.det := by
    conv_lhs => rw [hColSplit]
    exact Matrix.det_updateCol_add leadMat pivCol colBot colTop
  obtain ⟨hBotTri, hBotDiag⟩ :=
    tie_matBot_blockProps (F := F) boundK boundL tailCount shift parity hK hTail hLower hUpper hTieEq
  obtain ⟨hTopTri, hTopDiag⟩ :=
    tie_matTop_blockProps (F := F) boundK boundL tailCount shift parity hK hTail hLower hUpper hTieEq
  obtain ⟨signBot, hSignBot, hDetBot⟩ :=
    det_eq_signed_blockDetRat_of_blockTriangular boundK boundL tailCount shift parity
      (by omega) (by omega) hLower matBot (Or.inr hBotTri) hBotDiag
  obtain ⟨signTop, hSignTop, hDetTop⟩ :=
    det_eq_signed_blockDetRat_of_blockTriangular boundK boundL tailCount (shift + 1) parity
      hShiftSuccLe (by omega) hLower matTop (Or.inl hTopTri) hTopDiag
  have hDetNe : leadMat.det ≠ 0 := by
    rw [hDetSplit, hDetBot, hDetTop, ← Rat.cast_add]
    have hPosLo := blockDetRat_pos boundK boundL tailCount shift
    have hStrict := blockDetRat_lt_succ boundK boundL tailCount shift hK hTail hLower hUpper hTieEq
    have hRatNe :
        (signBot : ℚ) * blockDetRat boundK boundL tailCount shift +
          (signTop : ℚ) * blockDetRat boundK boundL tailCount (shift + 1) ≠ 0 := by
      rcases hSignBot with rfl | rfl <;> rcases hSignTop with rfl | rfl <;> (push_cast; linarith)
    exact Rat.cast_ne_zero.mpr hRatNe
  exact reducedLefschetzMatrix_det_natDegree_of_weights boundK boundL tailCount parity
    1 (exactDetDegree boundK boundL tailCount) (by decide) rowW colW hTot hBound leadMat
    (fun _ _ => rfl) hDetNe

/-- Exact universal determinant nonvanishing and degree formula for `lefschetzMatrix` over every
characteristic-zero field `F`. -/
theorem lefschetzMatrix_det_nonvanishing_and_natDegree [CharZero F]
    (boundK boundL tailCount : ℕ) (parity : Bool)
    (hK : 1 ≤ boundK) (hTail : 1 ≤ tailCount)
    (hLower : boundK + tailCount ≤ boundL) (hUpper : boundL ≤ 2 * boundK) :
    (lefschetzMatrix F boundK boundL tailCount parity).det ≠ 0 ∧
    (lefschetzMatrix F boundK boundL tailCount parity).det.natDegree =
      exactDetDegree boundK boundL tailCount := by
  rw [← reducedLefschetzMatrix_det boundK boundL tailCount parity (by omega)]
  by_cases hLow : linearSlope boundK boundL tailCount ≤ 2
  · exact reducedLefschetzMatrix_det_nonTie boundK boundL tailCount parity hK hTail hLower hUpper
      (Or.inl hLow)
  · have hGe : 3 ≤ linearSlope boundK boundL tailCount := by omega
    by_cases hMod : linearSlope boundK boundL tailCount % 6 = 3
    · exact reducedLefschetzMatrix_det_tie boundK boundL tailCount parity hK hTail hLower hUpper
        hGe hMod
    · exact reducedLefschetzMatrix_det_nonTie boundK boundL tailCount parity hK hTail hLower hUpper
        (Or.inr ⟨hGe, hMod⟩)

end RegimeProofs

end TruthMines.Results.LefschetzMatrixDeterminantDegree
