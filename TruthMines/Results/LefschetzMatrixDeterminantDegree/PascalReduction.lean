module

public import Mathlib.Data.Fin.Rev
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TruthMines.Results.LefschetzMatrixDeterminantDegree.Defs

/-!
# Double Pascal Unimodular Reduction

Right-multiplying `lefschetzMatrix` by a unit upper-triangular Pascal matrix on the last
`tailCount` columns and left-multiplying by a unit lower-triangular Pascal matrix on the top
`boundL` rows preserves the determinant and reduces every entry to a single signed `polyChoose`
(or binomial constant in the bottom-right block) with explicit degree `entryDegree` and leading
coefficient `entryLeadCoeff`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.LefschetzMatrixDeterminantDegree

open Polynomial Matrix

universe u

/-- Unit upper-triangular Pascal transform acting on the last `tailCount` columns. -/
noncomputable def rightPascalTransform (F : Type u) [Field F] (boundL tailCount : ℕ) :
    Matrix (Fin (2 * boundL)) (Fin (2 * boundL)) (Polynomial F) :=
  fun row col =>
    if col.val < 2 * boundL - tailCount then
      if row = col then 1 else 0
    else if 2 * boundL - tailCount ≤ row.val ∧ row.val ≤ col.val then
      Polynomial.C
        ((Nat.choose (col.val - (2 * boundL - tailCount))
          (row.val - (2 * boundL - tailCount)) : ℕ) : F)
    else 0

/-- Unit lower-triangular Pascal transform acting on the top `boundL` rows. -/
noncomputable def leftPascalTransform (F : Type u) [Field F] (boundL : ℕ) :
    Matrix (Fin (2 * boundL)) (Fin (2 * boundL)) (Polynomial F) :=
  fun row col =>
    if row.val < boundL then
      if col.val ≤ row.val then
        Polynomial.C ((Nat.choose row.val col.val : ℕ) : F)
      else 0
    else if row = col then 1 else 0

/-- Intermediate matrix `lefschetzMatrix * rightPascalTransform`. -/
noncomputable def midLefschetzMatrix (F : Type u) [Field F]
    (boundK boundL tailCount : ℕ) (parity : Bool) :
    Matrix (Fin (2 * boundL)) (Fin (2 * boundL)) (Polynomial F) :=
  fun row col =>
    if col.val < 2 * boundL - tailCount then
      if row.val < boundL then
        polyChoose Polynomial.X ((row.val : ℤ) - (col.val : ℤ) + (boundK : ℤ))
      else
        polyChoose Polynomial.X
          ((col.val : ℤ) - (row.val : ℤ) + (gapDelta boundK boundL : ℤ))
    else
      let shiftIdx := col.val - (2 * boundL - tailCount)
      if row.val < boundL then
        ((-1 : F) ^ (gapDelta boundK boundL + row.val + 1 + shiftIdx)) •
          polyChoose
            (Polynomial.X + Polynomial.C ((boundL - 1 - row.val : ℕ) : F))
            (((tailCount - 1 : ℕ) : ℤ) - (shiftIdx : ℤ))
      else
        ((-1 : F) ^ (row.val + 1 + boundK + shiftIdx + if parity then 1 else 0)) •
          Polynomial.C
            ((Nat.choose (2 * boundL - 1 - row.val) (tailCount - 1 - shiftIdx) : ℕ) : F)

/-- Double-Pascal-reduced matrix `leftPascalTransform * lefschetzMatrix * rightPascalTransform`. -/
noncomputable def reducedLefschetzMatrix (F : Type u) [Field F]
    (boundK boundL tailCount : ℕ) (parity : Bool) :
    Matrix (Fin (2 * boundL)) (Fin (2 * boundL)) (Polynomial F) :=
  fun row col =>
    if col.val < 2 * boundL - tailCount then
      if row.val < boundL then
        polyChoose (Polynomial.X + Polynomial.C (row.val : F))
          ((row.val : ℤ) - (col.val : ℤ) + (boundK : ℤ))
      else
        polyChoose Polynomial.X
          ((col.val : ℤ) - (row.val : ℤ) + (gapDelta boundK boundL : ℤ))
    else
      let shiftIdx := col.val - (2 * boundL - tailCount)
      if row.val < boundL then
        ((-1 : F) ^ (gapDelta boundK boundL + 1 + shiftIdx)) •
          polyChoose
            (Polynomial.X + Polynomial.C ((boundL - 1 - row.val : ℕ) : F))
            (((tailCount - 1 : ℕ) : ℤ) - (shiftIdx : ℤ) - (row.val : ℤ))
      else
        ((-1 : F) ^ (row.val + 1 + boundK + shiftIdx + if parity then 1 else 0)) •
          Polynomial.C
            ((Nat.choose (2 * boundL - 1 - row.val) (tailCount - 1 - shiftIdx) : ℕ) : F)

/-- Tropical degree bound for each entry of `reducedLefschetzMatrix` (negative values denote
identically zero entries; bottom-right constant entries have degree `0`). -/
def entryDegree (boundK boundL tailCount : ℕ) (row col : Fin (2 * boundL)) : ℤ :=
  if col.val < 2 * boundL - tailCount then
    if row.val < boundL then
      (row.val : ℤ) - (col.val : ℤ) + (boundK : ℤ)
    else
      (col.val : ℤ) - (row.val : ℤ) + (gapDelta boundK boundL : ℤ)
  else
    let shiftIdx := col.val - (2 * boundL - tailCount)
    if row.val < boundL then
      ((tailCount - 1 : ℕ) : ℤ) - (shiftIdx : ℤ) - (row.val : ℤ)
    else
      0

/-- Coefficient of `X ^ (entryDegree row col).toNat` in `reducedLefschetzMatrix row col`
(and `0` when `entryDegree row col < 0`). -/
noncomputable def entryLeadCoeff (F : Type u) [Field F]
    (boundK boundL tailCount : ℕ) (parity : Bool) (row col : Fin (2 * boundL)) : F :=
  if col.val < 2 * boundL - tailCount then
    let deg := entryDegree boundK boundL tailCount row col
    if deg < 0 then 0 else ((deg.toNat.factorial : F)⁻¹)
  else
    let shiftIdx := col.val - (2 * boundL - tailCount)
    if row.val < boundL then
      let deg := ((tailCount - 1 : ℕ) : ℤ) - (shiftIdx : ℤ) - (row.val : ℤ)
      if deg < 0 then 0
      else ((-1 : F) ^ (gapDelta boundK boundL + 1 + shiftIdx)) * ((deg.toNat.factorial : F)⁻¹)
    else
      ((-1 : F) ^ (row.val + 1 + boundK + shiftIdx + if parity then 1 else 0)) *
        ((Nat.choose (2 * boundL - 1 - row.val) (tailCount - 1 - shiftIdx) : ℕ) : F)

section ReductionProofs

variable {F : Type u} [Field F]

lemma rightPascalTransform_isUpperTriangular (boundL tailCount : ℕ) :
    (rightPascalTransform F boundL tailCount).IsUpperTriangular := by
  intro row col hLt
  have hLtVal : col.val < row.val := hLt
  have hNe : row ≠ col := fun hEq => by subst hEq; omega
  dsimp [rightPascalTransform]
  by_cases hLeft : col.val < 2 * boundL - tailCount
  · simp [hLeft, hNe]
  · have hNotLe : ¬ (2 * boundL - tailCount ≤ row.val ∧ row.val ≤ col.val) := by omega
    rw [ite_eq_right hLeft, ite_eq_right hNotLe]

lemma rightPascalTransform_det (boundL tailCount : ℕ) :
    (rightPascalTransform F boundL tailCount).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (rightPascalTransform_isUpperTriangular boundL tailCount)]
  refine Finset.prod_eq_one fun idx _ => ?_
  dsimp [rightPascalTransform]
  by_cases hLeft : idx.val < 2 * boundL - tailCount
  · simp [hLeft]
  · have hGe : 2 * boundL - tailCount ≤ idx.val := Nat.le_of_not_lt hLeft
    simp [hLeft, hGe, Nat.choose_self]

lemma leftPascalTransform_isLowerTriangular (boundL : ℕ) :
    (leftPascalTransform F boundL).IsLowerTriangular := by
  intro row col hLt
  have hLtVal : row.val < col.val := hLt
  have hNe : row ≠ col := fun hEq => by subst hEq; omega
  dsimp [leftPascalTransform]
  by_cases hTop : row.val < boundL
  · have hNotLe : ¬ col.val ≤ row.val := by omega
    simp [hTop, hNotLe]
  · simp [hTop, hNe]

lemma leftPascalTransform_det (boundL : ℕ) :
    (leftPascalTransform F boundL).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ (leftPascalTransform_isLowerTriangular boundL)]
  refine Finset.prod_eq_one fun idx _ => ?_
  dsimp [leftPascalTransform]
  by_cases hTop : idx.val < boundL
  · simp [hTop, Nat.choose_self]
  · simp [hTop]

private lemma neg_unit_pow_shift_cancel (base off : ℕ) :
    ((-1 : F) ^ (base + off)) * ((-1 : F) ^ off) = (-1 : F) ^ base := by
  rw [← pow_add, show base + off + off = base + 2 * off by omega, pow_add, pow_mul]
  norm_num

lemma lefschetzMatrix_mul_rightPascalTransform [CharZero F]
    (boundK boundL tailCount : ℕ) (parity : Bool)
    (hTailLe : tailCount ≤ 2 * boundL) :
    lefschetzMatrix F boundK boundL tailCount parity *
        rightPascalTransform F boundL tailCount =
      midLefschetzMatrix F boundK boundL tailCount parity := by
  ext row col
  rw [Matrix.mul_apply]
  by_cases hLeft : col.val < 2 * boundL - tailCount
  · have hCollapse :
        ∑ mid : Fin (2 * boundL),
            lefschetzMatrix F boundK boundL tailCount parity row mid *
              rightPascalTransform F boundL tailCount mid col =
          lefschetzMatrix F boundK boundL tailCount parity row col := by
      rw [Finset.sum_eq_single col]
      · simp [rightPascalTransform, hLeft]
      · intro mid _ hNe
        simp [rightPascalTransform, hLeft, hNe]
      · intro hAbs
        exact False.elim (hAbs (Finset.mem_univ col))
    rw [hCollapse]
    simp [lefschetzMatrix, midLefschetzMatrix, hLeft]
  · set splitCol := 2 * boundL - tailCount with hSplitDef
    set shiftIdx := col.val - splitCol with hShiftDef
    have hSplitLe : splitCol ≤ col.val := Nat.le_of_not_lt hLeft
    have hShiftLt : shiftIdx < tailCount := by omega
    have hSumFin :
        ∑ mid : Fin (2 * boundL),
            lefschetzMatrix F boundK boundL tailCount parity row mid *
              rightPascalTransform F boundL tailCount mid col =
          ∑ offset : Fin (shiftIdx + 1),
            lefschetzMatrix F boundK boundL tailCount parity row
                ⟨splitCol + offset.val, by omega⟩ *
              Polynomial.C ((Nat.choose shiftIdx offset.val : ℕ) : F) := by
      symm
      refine Finset.sum_bij_ne_zero
        (fun (offset : Fin (shiftIdx + 1)) _ _ => (⟨splitCol + offset.val, by omega⟩ : Fin (2 * boundL)))
        (fun _ _ _ => Finset.mem_univ _)
        (fun offA _ _ offB _ _ hEq => Fin.ext (by
          have hVal := congr_arg Fin.val hEq
          dsimp only at hVal
          omega))
        ?_ ?_
      · intro mid _ hNe
        have hRange : splitCol ≤ mid.val ∧ mid.val ≤ col.val := by
          by_contra hNot
          apply hNe
          have hEntryNil : rightPascalTransform F boundL tailCount mid col = 0 := by
            dsimp only [rightPascalTransform]
            rw [ite_eq_right hLeft, ite_eq_right (by simpa [hSplitDef] using hNot)]
          rw [hEntryNil, mul_zero]
        refine ⟨⟨mid.val - splitCol, by omega⟩, Finset.mem_univ _, ?_, Fin.ext (by dsimp only; omega)⟩
        intro hTermNil
        apply hNe
        have hFinEq : (⟨splitCol + (mid.val - splitCol), by omega⟩ : Fin (2 * boundL)) = mid :=
          Fin.ext (by dsimp only; omega)
        have hEntryVal :
            rightPascalTransform F boundL tailCount mid col =
              Polynomial.C ((Nat.choose shiftIdx (mid.val - splitCol) : ℕ) : F) := by
          dsimp only [rightPascalTransform]
          rw [ite_eq_right hLeft, ite_eq_left (by simpa [hSplitDef] using hRange)]
        rw [hFinEq] at hTermNil
        rw [hEntryVal]
        exact hTermNil
      · intro offset _ _
        have hEntryVal :
            rightPascalTransform F boundL tailCount ⟨splitCol + offset.val, by omega⟩ col =
              Polynomial.C ((Nat.choose shiftIdx offset.val : ℕ) : F) := by
          dsimp only [rightPascalTransform]
          have hRange : 2 * boundL - tailCount ≤ splitCol + offset.val ∧
              splitCol + offset.val ≤ col.val := by omega
          rw [ite_eq_right hLeft, ite_eq_left hRange]
          congr 2
          rw [← hSplitDef, Nat.add_sub_cancel_left]
        rw [hEntryVal]
    rw [hSumFin]
    by_cases hTop : row.val < boundL
    · have hRewrite :
          ∑ offset : Fin (shiftIdx + 1),
              lefschetzMatrix F boundK boundL tailCount parity row
                  ⟨splitCol + offset.val, by omega⟩ *
                Polynomial.C ((Nat.choose shiftIdx offset.val : ℕ) : F) =
            ((-1 : F) ^ (gapDelta boundK boundL + row.val + 1)) •
              ∑ offset ∈ Finset.range (shiftIdx + 1),
                ((-1 : F) ^ offset * (Nat.choose shiftIdx offset : F)) •
                  polyChoose
                    ((Polynomial.X + Polynomial.C ((boundL - 1 - row.val : ℕ) : F)) +
                      Polynomial.C (offset : F))
                    ((tailCount - 1 : ℕ) : ℤ) := by
        rw [← Fin.sum_univ_eq_sum_range, Finset.smul_sum]
        refine Finset.sum_congr rfl fun offset _ => ?_
        have hNotLeftMid : ¬ splitCol + offset.val < 2 * boundL - tailCount := by omega
        have hArg :
            Polynomial.X + Polynomial.C ((boundL - 1 - row.val + offset.val : ℕ) : F) =
              (Polynomial.X + Polynomial.C ((boundL - 1 - row.val : ℕ) : F)) +
                Polynomial.C (offset.val : F) := by
          simp only [Nat.cast_add, map_add]
          ring
        dsimp only [lefschetzMatrix]
        rw [ite_eq_right hNotLeftMid, ite_eq_left hTop, ← hSplitDef, Nat.add_sub_cancel_left, hArg]
        simp only [Polynomial.smul_eq_C_mul]
        rw [pow_add, Polynomial.C_mul, Polynomial.C_mul]
        ring
      rw [hRewrite, polyChoose_forwardDiff, smul_smul, ← pow_add]
      dsimp only [midLefschetzMatrix]
      rw [ite_eq_right hLeft, ite_eq_left hTop]
    · have hRewrite :
          ∑ offset : Fin (shiftIdx + 1),
              lefschetzMatrix F boundK boundL tailCount parity row
                  ⟨splitCol + offset.val, by omega⟩ *
                Polynomial.C ((Nat.choose shiftIdx offset.val : ℕ) : F) =
            ((-1 : F) ^ (row.val + 1 + boundK + if parity then 1 else 0)) •
              ∑ offset ∈ Finset.range (shiftIdx + 1),
                ((-1 : F) ^ offset * (Nat.choose shiftIdx offset : F)) •
                  polyChoose
                    (Polynomial.C ((2 * boundL - 1 - row.val : ℕ) : F) +
                      Polynomial.C (offset : F))
                    ((tailCount - 1 : ℕ) : ℤ) := by
        rw [← Fin.sum_univ_eq_sum_range, Finset.smul_sum]
        refine Finset.sum_congr rfl fun offset _ => ?_
        have hNotLeftMid : ¬ splitCol + offset.val < 2 * boundL - tailCount := by omega
        have hArg :
            Polynomial.C ((2 * boundL - 1 - row.val + offset.val : ℕ) : F) =
              Polynomial.C ((2 * boundL - 1 - row.val : ℕ) : F) + Polynomial.C (offset.val : F) := by
          simp only [Nat.cast_add, map_add]
        have hChooseEval :
            Polynomial.C
                ((Nat.choose (2 * boundL - 1 - row.val + offset.val) (tailCount - 1) : ℕ) : F) =
              polyChoose
                (Polynomial.C ((2 * boundL - 1 - row.val : ℕ) : F) + Polynomial.C (offset.val : F))
                ((tailCount - 1 : ℕ) : ℤ) := by
          rw [← hArg, polyChoose_eval_nat]
        have hPow :
            ((-1 : F) ^ (row.val + 1 + boundK + offset.val + if parity then 1 else 0)) =
              ((-1 : F) ^ (row.val + 1 + boundK + if parity then 1 else 0)) *
                (-1 : F) ^ offset.val := by
          rw [← pow_add]
          congr 1
          omega
        dsimp only [lefschetzMatrix]
        rw [ite_eq_right hNotLeftMid, ite_eq_right hTop, ← hSplitDef, Nat.add_sub_cancel_left, hChooseEval,
          hPow]
        simp only [Polynomial.smul_eq_C_mul]
        rw [Polynomial.C_mul, Polynomial.C_mul]
        ring
      rw [hRewrite, polyChoose_forwardDiff, smul_smul]
      have hDegSub :
          ((tailCount - 1 : ℕ) : ℤ) - (shiftIdx : ℤ) = ((tailCount - 1 - shiftIdx : ℕ) : ℤ) := by
        omega
      rw [hDegSub, polyChoose_eval_nat]
      have hPowTop :
          ((-1 : F) ^ (row.val + 1 + boundK + if parity then 1 else 0)) * (-1 : F) ^ shiftIdx =
            (-1 : F) ^ (row.val + 1 + boundK + shiftIdx + if parity then 1 else 0) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hPowTop]
      dsimp only [midLefschetzMatrix]
      rw [ite_eq_right hLeft, ite_eq_right hTop]

lemma leftPascalTransform_mul_midLefschetzMatrix [CharZero F]
    (boundK boundL tailCount : ℕ) (parity : Bool) :
    leftPascalTransform F boundL * midLefschetzMatrix F boundK boundL tailCount parity =
      reducedLefschetzMatrix F boundK boundL tailCount parity := by
  ext row col
  rw [Matrix.mul_apply]
  by_cases hTop : row.val < boundL
  · have hSumFin :
        ∑ mid : Fin (2 * boundL),
            leftPascalTransform F boundL row mid *
              midLefschetzMatrix F boundK boundL tailCount parity mid col =
          ∑ idx : Fin (row.val + 1),
            Polynomial.C ((Nat.choose row.val idx.val : ℕ) : F) *
              midLefschetzMatrix F boundK boundL tailCount parity ⟨idx.val, by omega⟩ col := by
      symm
      refine Finset.sum_bij_ne_zero
        (fun (idx : Fin (row.val + 1)) _ _ => (⟨idx.val, by omega⟩ : Fin (2 * boundL)))
        (fun _ _ _ => Finset.mem_univ _)
        (fun idxA _ _ idxB _ _ hEq => Fin.ext (by
          have hVal := congr_arg Fin.val hEq
          exact hVal))
        ?_ ?_
      · intro mid _ hNe
        have hLe : mid.val ≤ row.val := by
          by_contra hNot
          apply hNe
          have hEntryNil : leftPascalTransform F boundL row mid = 0 := by
            dsimp only [leftPascalTransform]
            rw [ite_eq_left hTop, ite_eq_right hNot]
          rw [hEntryNil, zero_mul]
        refine ⟨⟨mid.val, Nat.lt_succ_of_le hLe⟩, Finset.mem_univ _, ?_, Fin.ext rfl⟩
        intro hTermNil
        apply hNe
        have hEntryVal :
            leftPascalTransform F boundL row mid =
              Polynomial.C ((Nat.choose row.val mid.val : ℕ) : F) := by
          dsimp only [leftPascalTransform]
          rw [ite_eq_left hTop, ite_eq_left hLe]
        rw [hEntryVal]
        exact hTermNil
      · intro idx _ _
        have hLe : idx.val ≤ row.val := Nat.lt_succ_iff.mp idx.isLt
        have hEntryVal :
            leftPascalTransform F boundL row ⟨idx.val, by omega⟩ =
              Polynomial.C ((Nat.choose row.val idx.val : ℕ) : F) := by
          dsimp only [leftPascalTransform]
          rw [ite_eq_left hTop, ite_eq_left hLe]
        rw [hEntryVal]
    rw [hSumFin]
    by_cases hLeft : col.val < 2 * boundL - tailCount
    · have hRewrite :
          ∑ idx : Fin (row.val + 1),
              Polynomial.C ((Nat.choose row.val idx.val : ℕ) : F) *
                midLefschetzMatrix F boundK boundL tailCount parity ⟨idx.val, by omega⟩ col =
            ∑ idx ∈ Finset.range (row.val + 1),
              (Nat.choose row.val idx : F) •
                polyChoose Polynomial.X
                  (((row.val : ℤ) - (col.val : ℤ) + (boundK : ℤ)) - (row.val : ℤ) + (idx : ℤ)) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun idx _ => ?_
        have hIdxLt : idx.val < boundL := by omega
        have hDegEq :
            (idx.val : ℤ) - (col.val : ℤ) + (boundK : ℤ) =
              ((row.val : ℤ) - (col.val : ℤ) + (boundK : ℤ)) - (row.val : ℤ) + (idx.val : ℤ) := by
          omega
        dsimp only [midLefschetzMatrix]
        rw [ite_eq_left hLeft, ite_eq_left hIdxLt, hDegEq, Polynomial.smul_eq_C_mul]
      rw [hRewrite, polyChoose_vandermonde_shift]
      dsimp only [reducedLefschetzMatrix]
      rw [ite_eq_left hLeft, ite_eq_left hTop]
    · set shiftIdx := col.val - (2 * boundL - tailCount)
      have hRewrite :
          ∑ idx : Fin (row.val + 1),
              Polynomial.C ((Nat.choose row.val idx.val : ℕ) : F) *
                midLefschetzMatrix F boundK boundL tailCount parity ⟨idx.val, by omega⟩ col =
            ((-1 : F) ^ (gapDelta boundK boundL + row.val + 1 + shiftIdx)) •
              ∑ idx ∈ Finset.range (row.val + 1),
                ((-1 : F) ^ idx * (Nat.choose row.val idx : F)) •
                  polyChoose
                    ((Polynomial.X + Polynomial.C ((boundL - 1 - row.val : ℕ) : F)) +
                      Polynomial.C (idx : F))
                    (((tailCount - 1 : ℕ) : ℤ) - (shiftIdx : ℤ)) := by
        rw [← Fin.sum_univ_eq_sum_range, Finset.smul_sum]
        rw [← Equiv.sum_comp (Fin.revPerm (n := row.val + 1))]
        refine Finset.sum_congr rfl fun idx _ => ?_
        have hRevVal : (Fin.revPerm idx).val = row.val - idx.val := by
          simp [Fin.revPerm, Fin.val_rev]
        have hIdxLe : idx.val ≤ row.val := Nat.lt_succ_iff.mp idx.isLt
        have hRefLt : (Fin.revPerm idx).val < boundL := by rw [hRevVal]; omega
        have hChooseSymm : Nat.choose row.val (Fin.revPerm idx).val = Nat.choose row.val idx.val := by
          rw [hRevVal]
          exact Nat.choose_symm hIdxLe
        have hArg :
            Polynomial.X + Polynomial.C ((boundL - 1 - (Fin.revPerm idx).val : ℕ) : F) =
              (Polynomial.X + Polynomial.C ((boundL - 1 - row.val : ℕ) : F)) +
                Polynomial.C (idx.val : F) := by
          have hNatEq : boundL - 1 - (Fin.revPerm idx).val = (boundL - 1 - row.val) + idx.val := by
            rw [hRevVal]; omega
          rw [hNatEq, Nat.cast_add, map_add]
          ring
        have hPow :
            ((-1 : F) ^ (gapDelta boundK boundL + (Fin.revPerm idx).val + 1 + shiftIdx)) =
              ((-1 : F) ^ (gapDelta boundK boundL + row.val + 1 + shiftIdx)) * (-1 : F) ^ idx.val := by
          have hBaseEq :
              gapDelta boundK boundL + row.val + 1 + shiftIdx =
                (gapDelta boundK boundL + (Fin.revPerm idx).val + 1 + shiftIdx) + idx.val := by
            rw [hRevVal]; omega
          rw [hBaseEq]
          exact (neg_unit_pow_shift_cancel _ idx.val).symm
        dsimp only [midLefschetzMatrix]
        rw [ite_eq_right hLeft, ite_eq_left hRefLt, hChooseSymm, hArg]
        change Polynomial.C ((Nat.choose row.val idx.val : ℕ) : F) *
            (((-1 : F) ^ (gapDelta boundK boundL + (Fin.revPerm idx).val + 1 + shiftIdx)) •
              polyChoose
                ((Polynomial.X + Polynomial.C ((boundL - 1 - row.val : ℕ) : F)) +
                  Polynomial.C (idx.val : F))
                (((tailCount - 1 : ℕ) : ℤ) - (shiftIdx : ℤ))) = _
        rw [hPow]
        simp only [Polynomial.smul_eq_C_mul]
        rw [Polynomial.C_mul, Polynomial.C_mul]
        ring
      rw [hRewrite, polyChoose_forwardDiff, smul_smul]
      have hSignCancel :
          ((-1 : F) ^ (gapDelta boundK boundL + row.val + 1 + shiftIdx)) * (-1 : F) ^ row.val =
            (-1 : F) ^ (gapDelta boundK boundL + 1 + shiftIdx) := by
        have hRearr :
            gapDelta boundK boundL + row.val + 1 + shiftIdx =
              (gapDelta boundK boundL + 1 + shiftIdx) + row.val := by omega
        rw [hRearr]
        exact neg_unit_pow_shift_cancel _ row.val
      rw [hSignCancel]
      dsimp only [reducedLefschetzMatrix]
      rw [ite_eq_right hLeft, ite_eq_left hTop]
  · have hCollapse :
        ∑ mid : Fin (2 * boundL),
            leftPascalTransform F boundL row mid *
              midLefschetzMatrix F boundK boundL tailCount parity mid col =
          midLefschetzMatrix F boundK boundL tailCount parity row col := by
      rw [Finset.sum_eq_single row]
      · simp [leftPascalTransform, hTop]
      · intro mid _ hNe
        simp [leftPascalTransform, hTop, hNe.symm]
      · intro hAbs
        exact False.elim (hAbs (Finset.mem_univ row))
    rw [hCollapse]
    dsimp only [midLefschetzMatrix, reducedLefschetzMatrix]
    by_cases hLeft : col.val < 2 * boundL - tailCount
    · simp [hLeft, hTop]
    · simp [hLeft, hTop]

theorem reducedLefschetzMatrix_det [CharZero F]
    (boundK boundL tailCount : ℕ) (parity : Bool)
    (hTailLe : tailCount ≤ 2 * boundL) :
    (reducedLefschetzMatrix F boundK boundL tailCount parity).det =
      (lefschetzMatrix F boundK boundL tailCount parity).det := by
  rw [← leftPascalTransform_mul_midLefschetzMatrix,
    ← lefschetzMatrix_mul_rightPascalTransform boundK boundL tailCount parity hTailLe,
    Matrix.det_mul, Matrix.det_mul, leftPascalTransform_det, rightPascalTransform_det,
    one_mul, mul_one]

lemma reducedLefschetzMatrix_eq_nil_of_entryDegree_neg
    (boundK boundL tailCount : ℕ) (parity : Bool)
    (row col : Fin (2 * boundL))
    (hNeg : entryDegree boundK boundL tailCount row col < 0) :
    reducedLefschetzMatrix F boundK boundL tailCount parity row col = 0 := by
  dsimp only [reducedLefschetzMatrix, entryDegree] at hNeg ⊢
  by_cases hLeft : col.val < 2 * boundL - tailCount
  · simp only [hLeft, ↓reduceIte] at hNeg ⊢
    by_cases hTop : row.val < boundL
    · simp only [hTop, ↓reduceIte] at hNeg ⊢
      exact polyChoose_of_neg _ hNeg
    · simp only [hTop, ↓reduceIte] at hNeg ⊢
      exact polyChoose_of_neg _ hNeg
  · simp only [hLeft, ↓reduceIte] at hNeg ⊢
    by_cases hTop : row.val < boundL
    · simp only [hTop, ↓reduceIte] at hNeg ⊢
      rw [polyChoose_of_neg _ hNeg, smul_zero]
    · simp only [hTop, ↓reduceIte] at hNeg ⊢
      omega

lemma reducedLefschetzMatrix_coeff_gt [CharZero F]
    (boundK boundL tailCount : ℕ) (parity : Bool)
    (row col : Fin (2 * boundL))
    (hNonneg : 0 ≤ entryDegree boundK boundL tailCount row col)
    {degIdx : ℕ} (hGt : (entryDegree boundK boundL tailCount row col).toNat < degIdx) :
    (reducedLefschetzMatrix F boundK boundL tailCount parity row col).coeff degIdx = 0 := by
  dsimp only [reducedLefschetzMatrix, entryDegree] at hNonneg hGt ⊢
  by_cases hLeft : col.val < 2 * boundL - tailCount
  · simp only [hLeft, ↓reduceIte] at hNonneg hGt ⊢
    by_cases hTop : row.val < boundL
    · simp only [hTop, ↓reduceIte] at hNonneg hGt ⊢
      set degNat := ((row.val : ℤ) - (col.val : ℤ) + (boundK : ℤ)).toNat
      have hCast : ((row.val : ℤ) - (col.val : ℤ) + (boundK : ℤ)) = (degNat : ℤ) :=
        (Int.toNat_of_nonneg hNonneg).symm
      rw [hCast]
      exact polyChoose_shift_coeff_gt (row.val : F) degNat hGt
    · simp only [hTop, ↓reduceIte] at hNonneg hGt ⊢
      set degNat := ((col.val : ℤ) - (row.val : ℤ) + (gapDelta boundK boundL : ℤ)).toNat
      have hCast : ((col.val : ℤ) - (row.val : ℤ) + (gapDelta boundK boundL : ℤ)) = (degNat : ℤ) :=
        (Int.toNat_of_nonneg hNonneg).symm
      rw [hCast, show (Polynomial.X : Polynomial F) = Polynomial.X + Polynomial.C 0 by simp]
      exact polyChoose_shift_coeff_gt (0 : F) degNat hGt
  · simp only [hLeft, ↓reduceIte] at hNonneg hGt ⊢
    by_cases hTop : row.val < boundL
    · simp only [hTop, ↓reduceIte] at hNonneg hGt ⊢
      set degNat :=
        (((tailCount - 1 : ℕ) : ℤ) - ((col.val - (2 * boundL - tailCount) : ℕ) : ℤ) -
          (row.val : ℤ)).toNat
      have hCast :
          ((tailCount - 1 : ℕ) : ℤ) - ((col.val - (2 * boundL - tailCount) : ℕ) : ℤ) -
            (row.val : ℤ) = (degNat : ℤ) :=
        (Int.toNat_of_nonneg hNonneg).symm
      rw [hCast, Polynomial.coeff_smul, polyChoose_shift_coeff_gt _ degNat hGt, smul_zero]
    · simp only [hTop, ↓reduceIte, Int.toNat_zero] at hNonneg hGt ⊢
      rw [Polynomial.coeff_smul, Polynomial.coeff_C_of_ne_zero (Nat.ne_of_gt hGt), smul_zero]

lemma reducedLefschetzMatrix_coeff_top [CharZero F]
    (boundK boundL tailCount : ℕ) (parity : Bool)
    (row col : Fin (2 * boundL))
    (hNonneg : 0 ≤ entryDegree boundK boundL tailCount row col) :
    (reducedLefschetzMatrix F boundK boundL tailCount parity row col).coeff
        (entryDegree boundK boundL tailCount row col).toNat =
      entryLeadCoeff F boundK boundL tailCount parity row col := by
  dsimp only [reducedLefschetzMatrix, entryLeadCoeff, entryDegree] at hNonneg ⊢
  by_cases hLeft : col.val < 2 * boundL - tailCount
  · simp only [hLeft, ↓reduceIte] at hNonneg ⊢
    by_cases hTop : row.val < boundL
    · simp only [hTop, ↓reduceIte] at hNonneg ⊢
      set degNat := ((row.val : ℤ) - (col.val : ℤ) + (boundK : ℤ)).toNat
      have hNotNeg : ¬ ((row.val : ℤ) - (col.val : ℤ) + (boundK : ℤ)) < 0 := not_lt.mpr hNonneg
      have hCast : ((row.val : ℤ) - (col.val : ℤ) + (boundK : ℤ)) = (degNat : ℤ) :=
        (Int.toNat_of_nonneg hNonneg).symm
      rw [ite_eq_right hNotNeg, hCast]
      exact polyChoose_shift_coeff_top (row.val : F) degNat
    · simp only [hTop, ↓reduceIte] at hNonneg ⊢
      set degNat := ((col.val : ℤ) - (row.val : ℤ) + (gapDelta boundK boundL : ℤ)).toNat
      have hNotNeg : ¬ ((col.val : ℤ) - (row.val : ℤ) + (gapDelta boundK boundL : ℤ)) < 0 :=
        not_lt.mpr hNonneg
      have hCast : ((col.val : ℤ) - (row.val : ℤ) + (gapDelta boundK boundL : ℤ)) = (degNat : ℤ) :=
        (Int.toNat_of_nonneg hNonneg).symm
      rw [ite_eq_right hNotNeg, hCast,
        show (Polynomial.X : Polynomial F) = Polynomial.X + Polynomial.C 0 by simp]
      exact polyChoose_shift_coeff_top (0 : F) degNat
  · simp only [hLeft, ↓reduceIte] at hNonneg ⊢
    by_cases hTop : row.val < boundL
    · simp only [hTop, ↓reduceIte] at hNonneg ⊢
      set degNat :=
        (((tailCount - 1 : ℕ) : ℤ) - ((col.val - (2 * boundL - tailCount) : ℕ) : ℤ) -
          (row.val : ℤ)).toNat
      have hNotNeg :
          ¬ ((tailCount - 1 : ℕ) : ℤ) - ((col.val - (2 * boundL - tailCount) : ℕ) : ℤ) -
            (row.val : ℤ) < 0 := not_lt.mpr hNonneg
      have hCast :
          ((tailCount - 1 : ℕ) : ℤ) - ((col.val - (2 * boundL - tailCount) : ℕ) : ℤ) -
            (row.val : ℤ) = (degNat : ℤ) :=
        (Int.toNat_of_nonneg hNonneg).symm
      rw [ite_eq_right hNotNeg, hCast, Polynomial.coeff_smul, polyChoose_shift_coeff_top _ degNat,
        smul_eq_mul]
    · simp only [hTop, ↓reduceIte, Int.toNat_zero, Polynomial.coeff_smul, Polynomial.coeff_C_zero,
        smul_eq_mul]

end ReductionProofs

end TruthMines.Results.LefschetzMatrixDeterminantDegree
