module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import TruthMines.Results.LefschetzMatrixDeterminantDegree.DegreeTheorem

/-!
# Main Theorems for the Weak Lefschetz Matrix Determinant Degree

This module exports the universe-polymorphic headline results settling Conjecture 3.7
(`\label{degree-conj}`) of Matthew Davidson Booth and Adela Vraciu (*A family of matrices
detecting the weak Lefschetz property for monomial almost complete intersections in three
variables*, `arXiv:2612.00554v1`):

1. `exactDetDegree_eq_sup`: `exactDetDegree boundK boundL tailCount` equals the maximum over
   `shift ∈ Finset.range (tailCount + 1)` of `quadTerm boundK boundL tailCount shift`.
2. `lefschetzMatrix_det_nonvanishing` and `lefschetzMatrix_det_natDegree`: over every
   characteristic-zero field `F`, for every valid `(boundK, boundL, tailCount)` and every
   `parity : Bool`, `det(lefschetzMatrix)` is nonzero and has exact degree `exactDetDegree`.
3. `boothVraciuConjecture_holds_iff`: Conjecture 3.7 holds if and only if
   `boundL - 2 * boundK + 2 * tailCount ≤ 9`.
4. `boothVraciuConjecture_counterexample_smallest`: explicit componentwise-smallest counterexample
   `(5, 10, 5)` with exact degree `83` versus conjectured degree `82`.
5. `boothVraciuConjecture_quadratic_discrepancy`: along `(3 * m, 6 * m, 3 * m)` (`1 ≤ m`),
   the discrepancy `exactDetDegree - conjecturedDetDegree` equals `3 * (m - 1)^2`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.LefschetzMatrixDeterminantDegree

universe u

/-- `optimalShift` maximizes `quadTerm` over all nonnegative integers. -/
lemma quadTerm_le_optimalShift (boundK boundL tailCount shift : ℕ) :
    quadTerm boundK boundL tailCount shift ≤
      quadTerm boundK boundL tailCount (optimalShift boundK boundL tailCount) := by
  set slope := linearSlope boundK boundL tailCount
  set opt := optimalShift boundK boundL tailCount
  have hDiff :
      quadTerm boundK boundL tailCount opt - quadTerm boundK boundL tailCount shift =
        ((opt : ℤ) - (shift : ℤ)) * (slope - 3 * ((opt : ℤ) + (shift : ℤ))) := by
    dsimp [quadTerm, slope]
    ring
  suffices hNonneg : 0 ≤ ((opt : ℤ) - (shift : ℤ)) * (slope - 3 * ((opt : ℤ) + (shift : ℤ))) by
    linarith
  by_cases hLow : slope ≤ 2
  · have hOptNil : opt = 0 := by
      dsimp [opt, optimalShift]
      rw [ite_eq_left hLow]
    rw [hOptNil, Nat.cast_zero]
    have hRewrite :
        ((0 : ℤ) - (shift : ℤ)) * (slope - 3 * ((0 : ℤ) + (shift : ℤ))) =
          (shift : ℤ) * (3 * (shift : ℤ) - slope) := by ring
    rw [hRewrite]
    rcases Nat.eq_zero_or_pos shift with rfl | hPos
    · simp
    · nlinarith
  · have hOptDef : opt = ((slope + 2) / 6).toNat := by
      dsimp [opt, optimalShift]
      rw [ite_eq_right hLow]
    have hDivNonneg : 0 ≤ (slope + 2) / 6 := by omega
    have hOptCast : (opt : ℤ) = (slope + 2) / 6 := by
      rw [hOptDef, Int.toNat_of_nonneg hDivNonneg]
    have hBounds : 6 * (opt : ℤ) - 2 ≤ slope ∧ slope ≤ 6 * (opt : ℤ) + 3 := by omega
    by_cases hLt : shift < opt
    · nlinarith
    · by_cases hEq : shift = opt
      · simp [hEq]
      · have hGt : opt + 1 ≤ shift := by omega
        nlinarith

/-- Under the `(K, L)`-conditions, `optimalShift` lies in `Finset.range (tailCount + 1)`. -/
lemma optimalShift_lt_tailCount_succ (boundK boundL tailCount : ℕ)
    (hTail : 1 ≤ tailCount) (hUpper : boundL ≤ 2 * boundK) :
    optimalShift boundK boundL tailCount < tailCount + 1 := by
  set slope := linearSlope boundK boundL tailCount
  have hSlopeLe : slope ≤ 2 * (tailCount : ℤ) := by
    dsimp [slope, linearSlope]; omega
  dsimp only [optimalShift]
  split_ifs with hLow
  · omega
  · have hDivNonneg : 0 ≤ (slope + 2) / 6 := by omega
    have hCast : (((slope + 2) / 6).toNat : ℤ) = (slope + 2) / 6 :=
      Int.toNat_of_nonneg hDivNonneg
    omega

/-- `quadTerm` at `optimalShift` is nonnegative under the `(K, L)`-conditions. -/
lemma quadTerm_optimalShift_nonneg (boundK boundL tailCount : ℕ)
    (hK : 1 ≤ boundK) (hLower : boundK + tailCount ≤ boundL) :
    0 ≤ quadTerm boundK boundL tailCount (optimalShift boundK boundL tailCount) := by
  have hBase : 0 ≤ quadTerm boundK boundL tailCount 0 := by
    dsimp [quadTerm]
    nlinarith
  exact le_trans hBase (quadTerm_le_optimalShift boundK boundL tailCount 0)

/-- Characterization of `exactDetDegree` as the exact maximum of `quadTerm` over
`shift ∈ {0, …, tailCount}`. -/
theorem exactDetDegree_eq_sup_aux (boundK boundL tailCount : ℕ)
    (hK : 1 ≤ boundK) (hTail : 1 ≤ tailCount)
    (hLower : boundK + tailCount ≤ boundL) (hUpper : boundL ≤ 2 * boundK) :
    (exactDetDegree boundK boundL tailCount : ℤ) =
      (Finset.range (tailCount + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos tailCount)⟩
        (fun shift => quadTerm boundK boundL tailCount shift) := by
  dsimp only [exactDetDegree]
  rw [Int.toNat_of_nonneg (quadTerm_optimalShift_nonneg boundK boundL tailCount hK hLower)]
  apply le_antisymm
  · exact Finset.le_sup' (fun shift => quadTerm boundK boundL tailCount shift)
      (Finset.mem_range.mpr (optimalShift_lt_tailCount_succ boundK boundL tailCount hTail hUpper))
  · exact Finset.sup'_le _ _ fun shift _ => quadTerm_le_optimalShift boundK boundL tailCount shift

/-- Nonvanishing of `det(lefschetzMatrix)` over every characteristic-zero field `F`. -/
theorem lefschetzMatrix_det_nonvanishing_aux {F : Type u} [Field F] [CharZero F]
    (boundK boundL tailCount : ℕ) (parity : Bool)
    (hK : 1 ≤ boundK) (hTail : 1 ≤ tailCount)
    (hLower : boundK + tailCount ≤ boundL) (hUpper : boundL ≤ 2 * boundK) :
    (lefschetzMatrix F boundK boundL tailCount parity).det ≠ 0 :=
  (lefschetzMatrix_det_nonvanishing_and_natDegree boundK boundL tailCount parity
    hK hTail hLower hUpper).1

/-- Exact universal degree formula for `det(lefschetzMatrix)` over every characteristic-zero
field `F`. -/
theorem lefschetzMatrix_det_natDegree_aux {F : Type u} [Field F] [CharZero F]
    (boundK boundL tailCount : ℕ) (parity : Bool)
    (hK : 1 ≤ boundK) (hTail : 1 ≤ tailCount)
    (hLower : boundK + tailCount ≤ boundL) (hUpper : boundL ≤ 2 * boundK) :
    (lefschetzMatrix F boundK boundL tailCount parity).det.natDegree =
      exactDetDegree boundK boundL tailCount :=
  (lefschetzMatrix_det_nonvanishing_and_natDegree boundK boundL tailCount parity
    hK hTail hLower hUpper).2

/-- Exact algebraic equivalence characterizing when `exactDetDegree` agrees with the formula of
Conjecture 3.7 of Booth–Vraciu (`arXiv:2612.00554v1`). -/
lemma exactDetDegree_eq_conjecturedDetDegree_iff (boundK boundL tailCount : ℕ)
    (hK : 1 ≤ boundK) (hLower : boundK + tailCount ≤ boundL) :
    ((exactDetDegree boundK boundL tailCount : ℤ) =
        conjecturedDetDegree boundK boundL tailCount) ↔
      linearSlope boundK boundL tailCount ≤ 9 := by
  dsimp only [exactDetDegree]
  rw [Int.toNat_of_nonneg (quadTerm_optimalShift_nonneg boundK boundL tailCount hK hLower)]
  set slope := linearSlope boundK boundL tailCount
  have hConjMax :
      conjecturedDetDegree boundK boundL tailCount =
        max (quadTerm boundK boundL tailCount 0) (quadTerm boundK boundL tailCount 1) := by
    dsimp [conjecturedDetDegree, quadTerm, slope]
    rcases le_total 0 (linearSlope boundK boundL tailCount - 3) with hLe | hGe
    · rw [max_eq_right hLe, max_eq_right (by linarith)]
      ring
    · rw [max_eq_left hGe, max_eq_left (by linarith)]
      ring
  rw [hConjMax]
  constructor
  · intro hEq
    by_contra hGt
    have hAboveCutoff : 10 ≤ slope := by omega
    have hAboveShift := quadTerm_le_optimalShift boundK boundL tailCount 2
    have hShiftStrictA : quadTerm boundK boundL tailCount 0 < quadTerm boundK boundL tailCount 2 := by
      dsimp [quadTerm, slope] at hAboveCutoff ⊢
      linarith
    have hShiftStrictB : quadTerm boundK boundL tailCount 1 < quadTerm boundK boundL tailCount 2 := by
      dsimp [quadTerm, slope] at hAboveCutoff ⊢
      linarith
    have hMaxLt :
        max (quadTerm boundK boundL tailCount 0) (quadTerm boundK boundL tailCount 1) <
          quadTerm boundK boundL tailCount 2 :=
      max_lt hShiftStrictA hShiftStrictB
    linarith
  · intro hLeCutoff
    by_cases hLow : slope ≤ 2
    · have hOpt : optimalShift boundK boundL tailCount = 0 := by
        dsimp [optimalShift]
        rw [ite_eq_left hLow]
      rw [hOpt]
      symm
      apply max_eq_left
      dsimp [quadTerm, slope] at hLow ⊢
      linarith
    · by_cases hAtBoundary : slope = 3
      · have hOpt : optimalShift boundK boundL tailCount = 0 := by
          dsimp [optimalShift]
          rw [show linearSlope boundK boundL tailCount = 3 from hAtBoundary]
          decide
        rw [hOpt]
        symm
        apply max_eq_left
        dsimp [quadTerm]
        rw [show linearSlope boundK boundL tailCount = 3 from hAtBoundary]
        linarith
      · have hOpt : optimalShift boundK boundL tailCount = 1 := by
          have hRange : 4 ≤ slope ∧ slope ≤ 9 := by omega
          dsimp only [optimalShift]
          have hNotLow : ¬ linearSlope boundK boundL tailCount ≤ 2 := by omega
          simp only [hNotLow, ↓reduceIte]
          have hDiv : (linearSlope boundK boundL tailCount + 2) / 6 = 1 := by omega
          rw [hDiv]
          rfl
        rw [hOpt]
        symm
        apply max_eq_right
        dsimp [quadTerm, slope] at hLow hAtBoundary ⊢
        linarith

/-- Exact `↔` classification of Conjecture 3.7 (`\label{degree-conj}`) of Booth–Vraciu
(`arXiv:2612.00554v1`): for every characteristic-zero field `F`, every valid triple
`(boundK, boundL, tailCount)`, and every `parity : Bool`, the conjectured degree formula holds
if and only if `boundL - 2 * boundK + 2 * tailCount ≤ 9`. -/
theorem boothVraciuConjecture_holds_iff_aux {F : Type u} [Field F] [CharZero F]
    (boundK boundL tailCount : ℕ) (parity : Bool)
    (hK : 1 ≤ boundK) (hTail : 1 ≤ tailCount)
    (hLower : boundK + tailCount ≤ boundL) (hUpper : boundL ≤ 2 * boundK) :
    (((lefschetzMatrix F boundK boundL tailCount parity).det.natDegree : ℤ) =
        conjecturedDetDegree boundK boundL tailCount) ↔
      (boundL : ℤ) - 2 * (boundK : ℤ) + 2 * (tailCount : ℤ) ≤ 9 := by
  rw [lefschetzMatrix_det_natDegree_aux boundK boundL tailCount parity hK hTail hLower hUpper]
  exact exactDetDegree_eq_conjecturedDetDegree_iff boundK boundL tailCount hK hLower

/-- Explicit componentwise-smallest counterexample to Conjecture 3.7 at `(5, 10, 5)`: the exact
determinant degree is `83`, strictly exceeding the conjectured degree `82`, and every valid
counterexample triple `(boundK, boundL, tailCount)` satisfies `5 ≤ boundK`, `10 ≤ boundL`, and
`5 ≤ tailCount`. -/
theorem boothVraciuConjecture_counterexample_smallest_aux {F : Type u} [Field F] [CharZero F]
    (parity : Bool) :
    (lefschetzMatrix F 5 10 5 parity).det.natDegree = 83 ∧
    conjecturedDetDegree 5 10 5 = 82 ∧
    ((lefschetzMatrix F 5 10 5 parity).det.natDegree : ℤ) ≠ conjecturedDetDegree 5 10 5 ∧
    (∀ boundK boundL tailCount : ℕ,
      1 ≤ boundK → 1 ≤ tailCount → boundK + tailCount ≤ boundL → boundL ≤ 2 * boundK →
      ((lefschetzMatrix F boundK boundL tailCount parity).det.natDegree : ℤ) ≠
        conjecturedDetDegree boundK boundL tailCount →
      5 ≤ boundK ∧ 10 ≤ boundL ∧ 5 ≤ tailCount) := by
  have hDeg := lefschetzMatrix_det_natDegree_aux (F := F) 5 10 5 parity
    (by decide) (by decide) (by decide) (by decide)
  have hExact : exactDetDegree 5 10 5 = 83 := by decide
  have hConj : conjecturedDetDegree 5 10 5 = 82 := by decide
  rw [hExact] at hDeg
  refine ⟨hDeg, hConj, ?_, ?_⟩
  · rw [hDeg, hConj]
    decide
  · intro boundK boundL tailCount hK hTail hLower hUpper hNe
    have hGt : ¬ ((boundL : ℤ) - 2 * (boundK : ℤ) + 2 * (tailCount : ℤ) ≤ 9) := by
      intro hLe
      exact hNe ((boothVraciuConjecture_holds_iff_aux (F := F) boundK boundL tailCount parity
        hK hTail hLower hUpper).mpr hLe)
    omega

/-- Quadratic discrepancy along the diagonal family `(3 * m, 6 * m, 3 * m)` (`1 ≤ m`):
the true determinant degree exceeds Conjecture 3.7 by `3 * (m - 1)^2`. -/
theorem boothVraciuConjecture_quadratic_discrepancy_aux {F : Type u} [Field F] [CharZero F]
    (scaleMult : ℕ) (parity : Bool) (hPos : 1 ≤ scaleMult) :
    (((lefschetzMatrix F (3 * scaleMult) (6 * scaleMult) (3 * scaleMult) parity).det.natDegree : ℤ) -
        conjecturedDetDegree (3 * scaleMult) (6 * scaleMult) (3 * scaleMult)) =
      3 * ((scaleMult : ℤ) - 1) ^ 2 := by
  have hDeg := lefschetzMatrix_det_natDegree_aux (F := F)
    (3 * scaleMult) (6 * scaleMult) (3 * scaleMult) parity
    (by omega) (by omega) (by omega) (by omega)
  rw [hDeg]
  dsimp only [exactDetDegree]
  rw [Int.toNat_of_nonneg (quadTerm_optimalShift_nonneg _ _ _ (by omega) (by omega))]
  have hSlope : linearSlope (3 * scaleMult) (6 * scaleMult) (3 * scaleMult) = 6 * (scaleMult : ℤ) := by
    dsimp [linearSlope]
    ring
  have hOpt : optimalShift (3 * scaleMult) (6 * scaleMult) (3 * scaleMult) = scaleMult := by
    dsimp only [optimalShift]
    rw [hSlope]
    have hNotLow : ¬ 6 * (scaleMult : ℤ) ≤ 2 := by omega
    simp only [hNotLow, ↓reduceIte]
    have hDiv : (6 * (scaleMult : ℤ) + 2) / 6 = (scaleMult : ℤ) := by omega
    rw [hDiv]
    exact Int.toNat_natCast scaleMult
  rw [hOpt]
  dsimp only [quadTerm, conjecturedDetDegree]
  rw [hSlope]
  have hMaxGe : (0 : ℤ) ≤ 6 * (scaleMult : ℤ) - 3 := by omega
  rw [max_eq_right hMaxGe]
  ring


theorem boothVraciuDeterminantDegreeConjecture_refuted_aux :
    ¬ BoothVraciuDeterminantDegreeConjecture := by
  intro hConj
  have hEq := hConj ℚ 5 10 5 false (by decide) (by decide) (by decide) (by decide)
  exact (boothVraciuConjecture_counterexample_smallest_aux (F := ℚ) false).2.2.1 hEq

theorem lefschetzMatrixExactDegreeAndClassification_proved_aux :
    LefschetzMatrixExactDegreeAndClassification := by
  intro F _ _ boundK boundL tailCount parity hK hTail hLower hUpper
  refine ⟨lefschetzMatrix_det_nonvanishing_aux boundK boundL tailCount parity hK hTail hLower hUpper,
    ?_,
    boothVraciuConjecture_holds_iff_aux boundK boundL tailCount parity hK hTail hLower hUpper⟩
  rw [lefschetzMatrix_det_natDegree_aux boundK boundL tailCount parity hK hTail hLower hUpper]
  exact exactDetDegree_eq_sup_aux boundK boundL tailCount hK hTail hLower hUpper

end TruthMines.Results.LefschetzMatrixDeterminantDegree
