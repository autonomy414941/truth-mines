import TruthMines.HadwigerCoveringFourDim.SymmetricGroupAndPinchingObstructions

/-!
# Asymmetric `3`-vs-`1` Cone Obstructions, Pair-Sum-`≥ 1` Midpoint Hypercube, and Hub-`diagFace` Averaging

Building on `SymmetricGroupAndPinchingObstructions.lean`, this module establishes:

1. **Pair-Sum-`≥ 1` & Skew-Symmetric Widened 12D Midpoint Hypercube (`|c p q - 1/2| ≤ 1 / 48`)**:
   Whenever `c p q + c q p ≥ 1` (`q ≠ p`), the `1 - c p q - c q p` excess in
   `polar_pair_deficit_identity` is nonpositive, enabling four-round `2 × 2`-minor pinching and
   `Q_K`-truncated cofactor bounds to refute `HasSubcaseTwoBPolarCertificate c` across the `5.3×`
   wider radius `|c p q - 1 / 2| ≤ 1 / 48` (covering all skew-symmetric midpoint perturbations
   `c p q + c q p = 1`).
2. **Global `S_4`-Permuted Orthotope Branches on the Asymmetric `3`-vs-`1` Cone Outside `B_∞(1/2, 1/256)`**:
   Closed-form boundary-perturbation witnesses on `diagFace`, `adjFace`, `Equiv.swap`-permuted
   `adjFace`, and `outer_corner` prove unconditional `H_4 ≤ 91` across
   `(0, 1 / 256) ∪ (1 / 8, 1 / 6) ∪ (1 / 6, 1 / 4) ∪ (1 / 4, 1 / 2)` for all `0 ≤ alpha ≤ 1`,
   and across all `0 < eps < 1 / 6` whenever `alpha * (3 - 12 * eps) < 1` (in particular for all
   `0 ≤ alpha < 1 / 3`).
3. **Inner-Ring Exact Deficit, Off-Diagonal Sum `2 × 2` Pinching, and `corner_3` + Hub `6`-Pair Coupling**:
   Establishes the off-diagonal-free inner-ring deficit `(1 - w i) + (1 + w j) = (4 * eps) / (1 + 2 * eps)`,
   the off-diagonal sum minor bound `|w p + w q| ≤ 1 + (4 * eps) / (1 + 2 * eps)`, the general
   `corner_3` + hub active-positive cofactor inequality, and unconditional `H_4 ≤ 91` on the
   complementary high-`alpha` cone `0 < eps ≤ 1 / 80`, `7 / 8 ≤ alpha ≤ 1`.
4. **`S_3`-Symmetric `diagFace` Triplet Directions & Hub-`diagFace` Average Determinant Obstruction**:
   Proves closed-form `S_3`-symmetric `diagFace` directions for source tip `3`, the fourth-row
   average determinant inequality `|det(rZero, rOne, rTwo, (uZero + uOne + uTwo) / 3)| ≤ 1`, the
   exact `S_3`-symmetric hub determinant factorization, and the averaged active-positive polar
   determinant obstruction on `(1 / 48, 1 / 8]`.
-/

set_option autoImplicit false

namespace TruthMines.HadwigerCoveringFourDim

open Set
open scoped BigOperators

/-! ## Local `4 × 4` Cofactor & `2 × 2`-Minor Helpers -/

private def localDetThreeCols (colP colQ colR : Fin 4) (rowA rowB rowC : Fin 4 → ℝ) : ℝ :=
  rowA colP * rowB colQ * rowC colR +
  rowA colQ * rowB colR * rowC colP +
  rowA colR * rowB colP * rowC colQ -
  rowA colP * rowB colR * rowC colQ -
  rowA colQ * rowB colP * rowC colR -
  rowA colR * rowB colQ * rowC colP

private theorem local_det_four_rows_eq (rowA rowB rowC rowD : Fin 4 → ℝ) :
    (Matrix.of ![rowA, rowB, rowC, rowD]).det =
      -rowD 0 * localDetThreeCols 1 2 3 rowA rowB rowC +
       rowD 1 * localDetThreeCols 0 2 3 rowA rowB rowC -
       rowD 2 * localDetThreeCols 0 1 3 rowA rowB rowC +
       rowD 3 * localDetThreeCols 0 1 2 rowA rowB rowC := by
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.submatrix_apply, Fin.succAbove_zero,
    Matrix.det_unique, Fin.default_eq_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  dsimp [Fin.succAbove, localDetThreeCols]
  norm_num
  ring

private lemma local_twoByTwo_minor_le_one
    {PolarPool : Set (Fin 4 → ℝ)}
    (hMaxDet : ∀ wTuple : Fin 4 → (Fin 4 → ℝ), (∀ r, wTuple r ∈ PolarPool) →
      |(Matrix.of wTuple).det| ≤ 1)
    (hBasis : ∀ k : Fin 4, stdBasis k ∈ PolarPool)
    {vFirst vSecond : Fin 4 → ℝ} (hvFirst : vFirst ∈ PolarPool) (hvSecond : vSecond ∈ PolarPool)
    {colA colB : Fin 4} (hNe : colA ≠ colB) :
    |vFirst colA * vSecond colB - vFirst colB * vSecond colA| ≤ 1 := by
  have hMemTuple : ∀ (keepA keepB : Fin 4) (idx : Fin 4),
      (![vFirst, vSecond, stdBasis keepA, stdBasis keepB] : Fin 4 → (Fin 4 → ℝ)) idx ∈ PolarPool := by
    intro keepA keepB idx
    fin_cases idx
    · exact hvFirst
    · exact hvSecond
    · exact hBasis keepA
    · exact hBasis keepB
  fin_cases colA <;> fin_cases colB
  · exact False.elim (hNe rfl)
  · have hDet := hMaxDet _ (hMemTuple 2 3)
    have hEq : (Matrix.of ![vFirst, vSecond, stdBasis 2, stdBasis 3]).det =
        vFirst 0 * vSecond 1 - vFirst 1 * vSecond 0 := by
      rw [local_det_four_rows_eq]; dsimp [localDetThreeCols, stdBasis]; ring
    rwa [hEq] at hDet
  · have hDet := hMaxDet _ (hMemTuple 1 3)
    have hEq : (Matrix.of ![vFirst, vSecond, stdBasis 1, stdBasis 3]).det =
        -(vFirst 0 * vSecond 2 - vFirst 2 * vSecond 0) := by
      rw [local_det_four_rows_eq]; dsimp [localDetThreeCols, stdBasis]; ring
    rwa [hEq, abs_neg] at hDet
  · have hDet := hMaxDet _ (hMemTuple 1 2)
    have hEq : (Matrix.of ![vFirst, vSecond, stdBasis 1, stdBasis 2]).det =
        vFirst 0 * vSecond 3 - vFirst 3 * vSecond 0 := by
      rw [local_det_four_rows_eq]; dsimp [localDetThreeCols, stdBasis]; ring
    rwa [hEq] at hDet
  · have hDet := hMaxDet _ (hMemTuple 2 3)
    have hEq : (Matrix.of ![vFirst, vSecond, stdBasis 2, stdBasis 3]).det =
        -(vFirst 1 * vSecond 0 - vFirst 0 * vSecond 1) := by
      rw [local_det_four_rows_eq]; dsimp [localDetThreeCols, stdBasis]; ring
    rwa [hEq, abs_neg] at hDet
  · exact False.elim (hNe rfl)
  · have hDet := hMaxDet _ (hMemTuple 0 3)
    have hEq : (Matrix.of ![vFirst, vSecond, stdBasis 0, stdBasis 3]).det =
        vFirst 1 * vSecond 2 - vFirst 2 * vSecond 1 := by
      rw [local_det_four_rows_eq]; dsimp [localDetThreeCols, stdBasis]; ring
    rwa [hEq] at hDet
  · have hDet := hMaxDet _ (hMemTuple 0 2)
    have hEq : (Matrix.of ![vFirst, vSecond, stdBasis 0, stdBasis 2]).det =
        -(vFirst 1 * vSecond 3 - vFirst 3 * vSecond 1) := by
      rw [local_det_four_rows_eq]; dsimp [localDetThreeCols, stdBasis]; ring
    rwa [hEq, abs_neg] at hDet
  · have hDet := hMaxDet _ (hMemTuple 1 3)
    have hEq : (Matrix.of ![vFirst, vSecond, stdBasis 1, stdBasis 3]).det =
        vFirst 2 * vSecond 0 - vFirst 0 * vSecond 2 := by
      rw [local_det_four_rows_eq]; dsimp [localDetThreeCols, stdBasis]; ring
    rwa [hEq] at hDet
  · have hDet := hMaxDet _ (hMemTuple 0 3)
    have hEq : (Matrix.of ![vFirst, vSecond, stdBasis 0, stdBasis 3]).det =
        -(vFirst 2 * vSecond 1 - vFirst 1 * vSecond 2) := by
      rw [local_det_four_rows_eq]; dsimp [localDetThreeCols, stdBasis]; ring
    rwa [hEq, abs_neg] at hDet
  · exact False.elim (hNe rfl)
  · have hDet := hMaxDet _ (hMemTuple 0 1)
    have hEq : (Matrix.of ![vFirst, vSecond, stdBasis 0, stdBasis 1]).det =
        vFirst 2 * vSecond 3 - vFirst 3 * vSecond 2 := by
      rw [local_det_four_rows_eq]; dsimp [localDetThreeCols, stdBasis]; ring
    rwa [hEq] at hDet
  · have hDet := hMaxDet _ (hMemTuple 1 2)
    have hEq : (Matrix.of ![vFirst, vSecond, stdBasis 1, stdBasis 2]).det =
        -(vFirst 3 * vSecond 0 - vFirst 0 * vSecond 3) := by
      rw [local_det_four_rows_eq]; dsimp [localDetThreeCols, stdBasis]; ring
    rwa [hEq, abs_neg] at hDet
  · have hDet := hMaxDet _ (hMemTuple 0 2)
    have hEq : (Matrix.of ![vFirst, vSecond, stdBasis 0, stdBasis 2]).det =
        vFirst 3 * vSecond 1 - vFirst 1 * vSecond 3 := by
      rw [local_det_four_rows_eq]; dsimp [localDetThreeCols, stdBasis]; ring
    rwa [hEq] at hDet
  · have hDet := hMaxDet _ (hMemTuple 0 1)
    have hEq : (Matrix.of ![vFirst, vSecond, stdBasis 0, stdBasis 1]).det =
        -(vFirst 3 * vSecond 2 - vFirst 2 * vSecond 3) := by
      rw [local_det_four_rows_eq]; dsimp [localDetThreeCols, stdBasis]; ring
    rwa [hEq, abs_neg] at hDet
  · exact False.elim (hNe rfl)

private lemma local_abs_det_neg_first (rA rB rC rD : Fin 4 → ℝ) :
    |(Matrix.of ![-rA, rB, rC, rD]).det| = |(Matrix.of ![rA, rB, rC, rD]).det| := by
  rw [local_det_four_rows_eq, local_det_four_rows_eq, ← abs_neg]
  congr 1; dsimp [localDetThreeCols, Pi.neg_apply]; ring

private lemma local_abs_det_neg_second (rA rB rC rD : Fin 4 → ℝ) :
    |(Matrix.of ![rA, -rB, rC, rD]).det| = |(Matrix.of ![rA, rB, rC, rD]).det| := by
  rw [local_det_four_rows_eq, local_det_four_rows_eq, ← abs_neg]
  congr 1; dsimp [localDetThreeCols, Pi.neg_apply]; ring

private lemma local_abs_det_neg_third (rA rB rC rD : Fin 4 → ℝ) :
    |(Matrix.of ![rA, rB, -rC, rD]).det| = |(Matrix.of ![rA, rB, rC, rD]).det| := by
  rw [local_det_four_rows_eq, local_det_four_rows_eq, ← abs_neg]
  congr 1; dsimp [localDetThreeCols, Pi.neg_apply]; ring

private lemma local_abs_det_sign_rows (sOne sTwo sThree : Bool) (rA rB rC rD : Fin 4 → ℝ) :
    |(Matrix.of ![if sOne then -rA else rA, if sTwo then -rB else rB,
        if sThree then -rC else rC, rD]).det| =
      |(Matrix.of ![rA, rB, rC, rD]).det| := by
  have hOne : |(Matrix.of ![if sOne then -rA else rA, if sTwo then -rB else rB,
      if sThree then -rC else rC, rD]).det| =
      |(Matrix.of ![rA, if sTwo then -rB else rB, if sThree then -rC else rC, rD]).det| := by
    cases sOne <;> simp [local_abs_det_neg_first]
  have hTwo : |(Matrix.of ![rA, if sTwo then -rB else rB, if sThree then -rC else rC, rD]).det| =
      |(Matrix.of ![rA, rB, if sThree then -rC else rC, rD]).det| := by
    cases sTwo <;> simp [local_abs_det_neg_second]
  have hThree : |(Matrix.of ![rA, rB, if sThree then -rC else rC, rD]).det| =
      |(Matrix.of ![rA, rB, rC, rD]).det| := by
    cases sThree <;> simp [local_abs_det_neg_third]
  exact (hOne.trans hTwo).trans hThree

private lemma local_posPart_add_negPart (x : ℝ) :
    (0 ≤ x → max x 0 = x ∧ max (-x) 0 = 0) ∧
    (x ≤ 0 → max x 0 = 0 ∧ max (-x) 0 = -x) :=
  ⟨fun h => ⟨max_eq_left h, max_eq_right (by linarith only [h])⟩,
   fun h => ⟨max_eq_right h, max_eq_left (by linarith only [h])⟩⟩

/-! ## Section 1: Pair-Sum-`≥ 1` & Skew-Symmetric Widened Midpoint Hypercube (`≤ 1 / 48`) -/

private lemma refine_pair_deficits_pair_sum_ge_one
    {c : Fin 4 → (Fin 4 → ℝ)} {oPrev : ℝ} (_hoPrev : 0 ≤ oPrev)
    (hcTop : ∀ r : Fin 4, c r r = 1)
    (hcSum : ∀ p q : Fin 4, q ≠ p → 1 ≤ c p q + c q p)
    (hcMid : ∀ p q : Fin 4, q ≠ p → |c p q - 1 / 2| ≤ (1 / 48 : ℝ))
    {i j : Fin 4} (hij : i ≠ j) {w : Fin 4 → ℝ}
    (hwSelf : (∀ r : Fin 4, |w r| ≤ 1) ∧ (0 ≤ w i ∧ w i ≤ 1) ∧ (-1 ≤ w j ∧ w j ≤ 0))
    (hwPair : (∑ k : Fin 4, w k * (c i k - c j k)) = 1)
    (hwOff : ∀ k ∈ (Finset.univ.erase i).erase j, |w k| ≤ oPrev) :
    (1 - w i) + (1 + w j) ≤ (4 / 23 : ℝ) * oPrev := by
  have hDefId := polar_pair_deficit_identity hcTop hij hwPair
  have hJI := abs_le.mp (hcMid j i hij)
  have hIJ := abs_le.mp (hcMid i j hij.symm)
  have hFirstGe : (23 / 48 : ℝ) * (1 - w i) ≤ (1 - c j i) * (1 - w i) :=
    mul_le_mul_of_nonneg_right (by linarith only [hJI.2]) (by linarith only [hwSelf.2.1.2])
  have hSecondGe : (23 / 48 : ℝ) * (1 + w j) ≤ (1 - c i j) * (1 + w j) :=
    mul_le_mul_of_nonneg_right (by linarith only [hIJ.2]) (by linarith only [hwSelf.2.2.1])
  have hEachOff : ∀ k ∈ (Finset.univ.erase i).erase j,
      (c i k - c j k) * w k ≤ (1 / 24 : ℝ) * oPrev := by
    intro k hkMem
    have hkj : k ≠ j := (Finset.mem_erase.mp hkMem).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hkMem).2).1
    have hDiffLe : |c i k - c j k| ≤ (1 / 24 : ℝ) := by
      calc |c i k - c j k|
          = |(c i k - 1 / 2) - (c j k - 1 / 2)| := by ring_nf
        _ ≤ |c i k - 1 / 2| + |c j k - 1 / 2| := abs_sub _ _
        _ ≤ (1 / 24 : ℝ) := by linarith only [hcMid i k hki, hcMid j k hkj]
    calc (c i k - c j k) * w k
        ≤ |(c i k - c j k) * w k| := le_abs_self _
      _ = |c i k - c j k| * |w k| := abs_mul _ _
      _ ≤ (1 / 24 : ℝ) * oPrev :=
          mul_le_mul hDiffLe (hwOff k hkMem) (abs_nonneg _) (by norm_num)
  have hSumOff := Finset.sum_le_sum hEachOff
  have hCardTwo : ((Finset.univ.erase i).erase j).card = 2 := by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  rw [Finset.sum_const, hCardTwo] at hSumOff
  norm_num at hSumOff
  have hPairSumGe := hcSum i j hij.symm
  linarith only [hDefId, hFirstGe, hSecondGe, hPairSumGe, hSumOff]

private theorem pair_sum_ge_one_pinched_pair_family
    {c : Fin 4 → (Fin 4 → ℝ)}
    (hcTop : ∀ r : Fin 4, c r r = 1)
    (hcSum : ∀ p q : Fin 4, q ≠ p → 1 ≤ c p q + c q p)
    (hcMid : ∀ p q : Fin 4, q ≠ p → |c p q - 1 / 2| ≤ (1 / 48 : ℝ))
    {PointPool PolarPool : Set (Fin 4 → ℝ)}
    (hChords : ∀ k : Fin 4, c k ∈ PointPool ∧ c k - stdBasis k ∈ PointPool)
    (hPolar : ∀ w ∈ PolarPool, ∀ x ∈ PointPool, ∀ y ∈ PointPool,
      |∑ k : Fin 4, w k * (x k - y k)| ≤ 1)
    (hMaxDet : ∀ wTuple : Fin 4 → (Fin 4 → ℝ), (∀ r, wTuple r ∈ PolarPool) →
      |(Matrix.of wTuple).det| ≤ 1)
    (hBasis : ∀ k : Fin 4, stdBasis k ∈ PolarPool)
    (hPairs : ∀ i j : Fin 4, i ≠ j →
      ∃ w ∈ PolarPool, (∑ k : Fin 4, w k * (c i k - c j k)) = 1) :
    ∃ (wZeroOne wZeroTwo wZeroThree : Fin 4 → ℝ),
      wZeroOne ∈ PolarPool ∧ wZeroTwo ∈ PolarPool ∧ wZeroThree ∈ PolarPool ∧
      (∑ k : Fin 4, wZeroOne k * (c 0 k - c 1 k)) = 1 ∧
      (∑ k : Fin 4, wZeroTwo k * (c 0 k - c 2 k)) = 1 ∧
      (∑ k : Fin 4, wZeroThree k * (c 0 k - c 3 k)) = 1 ∧
      ((99 / 100 : ℝ) ≤ wZeroOne 0 ∧ wZeroOne 0 ≤ 1 ∧
       -1 ≤ wZeroOne 1 ∧ wZeroOne 1 ≤ -(99 / 100 : ℝ) ∧
       |wZeroOne 2| ≤ (1 / 49 : ℝ) ∧ |wZeroOne 3| ≤ (1 / 49 : ℝ)) ∧
      ((99 / 100 : ℝ) ≤ wZeroTwo 0 ∧ wZeroTwo 0 ≤ 1 ∧
       |wZeroTwo 1| ≤ (1 / 49 : ℝ) ∧
       -1 ≤ wZeroTwo 2 ∧ wZeroTwo 2 ≤ -(99 / 100 : ℝ) ∧
       |wZeroTwo 3| ≤ (1 / 49 : ℝ)) ∧
      ((99 / 100 : ℝ) ≤ wZeroThree 0 ∧ wZeroThree 0 ≤ 1 ∧
       |wZeroThree 1| ≤ (1 / 49 : ℝ) ∧ |wZeroThree 2| ≤ (1 / 49 : ℝ) ∧
       -1 ≤ wZeroThree 3 ∧ wZeroThree 3 ≤ -(99 / 100 : ℝ)) := by
  have hChoice : ∀ p : {q : Fin 4 × Fin 4 // q.1 ≠ q.2},
      ∃ w ∈ PolarPool, (∑ k : Fin 4, w k * (c p.1.1 k - c p.1.2 k)) = 1 :=
    fun p => hPairs p.1.1 p.1.2 p.2
  choose wSub hwSubMem hwSubEq using hChoice
  have hwSelf : ∀ (p q : Fin 4) (hpq : p ≠ q),
      (∀ r : Fin 4, |wSub ⟨(p, q), hpq⟩ r| ≤ 1) ∧
      (0 ≤ wSub ⟨(p, q), hpq⟩ p ∧ wSub ⟨(p, q), hpq⟩ p ≤ 1) ∧
      (-1 ≤ wSub ⟨(p, q), hpq⟩ q ∧ wSub ⟨(p, q), hpq⟩ q ≤ 0) :=
    fun p q hpq => polar_pair_self_bounds hChords hPolar (hwSubMem ⟨(p, q), hpq⟩)
      (hwSubEq ⟨(p, q), hpq⟩)
  have hdOne : ∀ (p q : Fin 4) (hpq : p ≠ q),
      1 - wSub ⟨(p, q), hpq⟩ p ≤ (4 / 23 : ℝ) ∧
      1 + wSub ⟨(p, q), hpq⟩ q ≤ (4 / 23 : ℝ) := by
    intro p q hpq
    have hSum := refine_pair_deficits_pair_sum_ge_one zero_le_one hcTop hcSum hcMid hpq
      (hwSelf p q hpq) (hwSubEq ⟨(p, q), hpq⟩) (fun k _ => (hwSelf p q hpq).1 k)
    have hA := (hwSelf p q hpq).2.1.2
    have hB := (hwSelf p q hpq).2.2.1
    exact ⟨by linarith only [hSum, hB], by linarith only [hSum, hA]⟩
  have hoOne : ∀ (i j : Fin 4) (hij : i ≠ j),
      ∀ k ∈ (Finset.univ.erase i).erase j, |wSub ⟨(i, j), hij⟩ k| ≤ (8 / 19 : ℝ) := by
    intro i j hij k hkMem
    have hkj : k ≠ j := (Finset.mem_erase.mp hkMem).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hkMem).2).1
    obtain ⟨hLo, hHi⟩ := offDiag_mul_abs_le_of_pinching_minors
      (by norm_num : (0 : ℝ) < 19 / 23)
      (hwSelf i j hij).2.1 (hwSelf i j hij).2.2
      ⟨by linarith only [(hdOne j k hkj.symm).1], (hwSelf j k hkj.symm).2.1.2⟩
      (hwSelf j k hkj.symm).2.2
      ⟨(hwSelf k i hki).2.2.1, by linarith only [(hdOne k i hki).2]⟩
      (hwSelf k i hki).2.1
      (local_twoByTwo_minor_le_one hMaxDet hBasis
        (hwSubMem ⟨(i, j), hij⟩) (hwSubMem ⟨(j, k), hkj.symm⟩) hkj.symm)
      (local_twoByTwo_minor_le_one hMaxDet hBasis
        (hwSubMem ⟨(i, j), hij⟩) (hwSubMem ⟨(k, i), hki⟩) hki.symm)
    rw [abs_le]
    exact ⟨by linarith only [hLo, (hdOne i j hij).2, (hdOne j k hkj.symm).2],
           by linarith only [hHi, (hdOne i j hij).1, (hdOne k i hki).1]⟩
  have hdTwo : ∀ (p q : Fin 4) (hpq : p ≠ q),
      1 - wSub ⟨(p, q), hpq⟩ p ≤ (32 / 437 : ℝ) ∧
      1 + wSub ⟨(p, q), hpq⟩ q ≤ (32 / 437 : ℝ) := by
    intro p q hpq
    have hSum := refine_pair_deficits_pair_sum_ge_one (by norm_num) hcTop hcSum hcMid hpq
      (hwSelf p q hpq) (hwSubEq ⟨(p, q), hpq⟩) (hoOne p q hpq)
    have hA := (hwSelf p q hpq).2.1.2
    have hB := (hwSelf p q hpq).2.2.1
    exact ⟨by linarith only [hSum, hB], by linarith only [hSum, hA]⟩
  have hoTwo : ∀ (i j : Fin 4) (hij : i ≠ j),
      ∀ k ∈ (Finset.univ.erase i).erase j, |wSub ⟨(i, j), hij⟩ k| ≤ (64 / 405 : ℝ) := by
    intro i j hij k hkMem
    have hkj : k ≠ j := (Finset.mem_erase.mp hkMem).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hkMem).2).1
    obtain ⟨hLo, hHi⟩ := offDiag_mul_abs_le_of_pinching_minors
      (by norm_num : (0 : ℝ) < 405 / 437)
      (hwSelf i j hij).2.1 (hwSelf i j hij).2.2
      ⟨by linarith only [(hdTwo j k hkj.symm).1], (hwSelf j k hkj.symm).2.1.2⟩
      (hwSelf j k hkj.symm).2.2
      ⟨(hwSelf k i hki).2.2.1, by linarith only [(hdTwo k i hki).2]⟩
      (hwSelf k i hki).2.1
      (local_twoByTwo_minor_le_one hMaxDet hBasis
        (hwSubMem ⟨(i, j), hij⟩) (hwSubMem ⟨(j, k), hkj.symm⟩) hkj.symm)
      (local_twoByTwo_minor_le_one hMaxDet hBasis
        (hwSubMem ⟨(i, j), hij⟩) (hwSubMem ⟨(k, i), hki⟩) hki.symm)
    rw [abs_le]
    exact ⟨by linarith only [hLo, (hdTwo i j hij).2, (hdTwo j k hkj.symm).2],
           by linarith only [hHi, (hdTwo i j hij).1, (hdTwo k i hki).1]⟩
  have hdThree : ∀ (p q : Fin 4) (hpq : p ≠ q),
      1 - wSub ⟨(p, q), hpq⟩ p ≤ (256 / 9315 : ℝ) ∧
      1 + wSub ⟨(p, q), hpq⟩ q ≤ (256 / 9315 : ℝ) := by
    intro p q hpq
    have hSum := refine_pair_deficits_pair_sum_ge_one (by norm_num) hcTop hcSum hcMid hpq
      (hwSelf p q hpq) (hwSubEq ⟨(p, q), hpq⟩) (hoTwo p q hpq)
    have hA := (hwSelf p q hpq).2.1.2
    have hB := (hwSelf p q hpq).2.2.1
    exact ⟨by linarith only [hSum, hB], by linarith only [hSum, hA]⟩
  have hoThree : ∀ (i j : Fin 4) (hij : i ≠ j),
      ∀ k ∈ (Finset.univ.erase i).erase j, |wSub ⟨(i, j), hij⟩ k| ≤ (512 / 9059 : ℝ) := by
    intro i j hij k hkMem
    have hkj : k ≠ j := (Finset.mem_erase.mp hkMem).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hkMem).2).1
    obtain ⟨hLo, hHi⟩ := offDiag_mul_abs_le_of_pinching_minors
      (by norm_num : (0 : ℝ) < 9059 / 9315)
      (hwSelf i j hij).2.1 (hwSelf i j hij).2.2
      ⟨by linarith only [(hdThree j k hkj.symm).1], (hwSelf j k hkj.symm).2.1.2⟩
      (hwSelf j k hkj.symm).2.2
      ⟨(hwSelf k i hki).2.2.1, by linarith only [(hdThree k i hki).2]⟩
      (hwSelf k i hki).2.1
      (local_twoByTwo_minor_le_one hMaxDet hBasis
        (hwSubMem ⟨(i, j), hij⟩) (hwSubMem ⟨(j, k), hkj.symm⟩) hkj.symm)
      (local_twoByTwo_minor_le_one hMaxDet hBasis
        (hwSubMem ⟨(i, j), hij⟩) (hwSubMem ⟨(k, i), hki⟩) hki.symm)
    rw [abs_le]
    exact ⟨by linarith only [hLo, (hdThree i j hij).2, (hdThree j k hkj.symm).2],
           by linarith only [hHi, (hdThree i j hij).1, (hdThree k i hki).1]⟩
  have hdFour : ∀ (p q : Fin 4) (hpq : p ≠ q),
      1 - wSub ⟨(p, q), hpq⟩ p ≤ (1 / 100 : ℝ) ∧
      1 + wSub ⟨(p, q), hpq⟩ q ≤ (1 / 100 : ℝ) := by
    intro p q hpq
    have hSum := refine_pair_deficits_pair_sum_ge_one (by norm_num) hcTop hcSum hcMid hpq
      (hwSelf p q hpq) (hwSubEq ⟨(p, q), hpq⟩) (hoThree p q hpq)
    have hA := (hwSelf p q hpq).2.1.2
    have hB := (hwSelf p q hpq).2.2.1
    exact ⟨by linarith only [hSum, hB], by linarith only [hSum, hA]⟩
  have hoFour : ∀ (i j : Fin 4) (hij : i ≠ j),
      ∀ k ∈ (Finset.univ.erase i).erase j, |wSub ⟨(i, j), hij⟩ k| ≤ (1 / 49 : ℝ) := by
    intro i j hij k hkMem
    have hkj : k ≠ j := (Finset.mem_erase.mp hkMem).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hkMem).2).1
    obtain ⟨hLo, hHi⟩ := offDiag_mul_abs_le_of_pinching_minors
      (by norm_num : (0 : ℝ) < 99 / 100)
      (hwSelf i j hij).2.1 (hwSelf i j hij).2.2
      ⟨by linarith only [(hdFour j k hkj.symm).1], (hwSelf j k hkj.symm).2.1.2⟩
      (hwSelf j k hkj.symm).2.2
      ⟨(hwSelf k i hki).2.2.1, by linarith only [(hdFour k i hki).2]⟩
      (hwSelf k i hki).2.1
      (local_twoByTwo_minor_le_one hMaxDet hBasis
        (hwSubMem ⟨(i, j), hij⟩) (hwSubMem ⟨(j, k), hkj.symm⟩) hkj.symm)
      (local_twoByTwo_minor_le_one hMaxDet hBasis
        (hwSubMem ⟨(i, j), hij⟩) (hwSubMem ⟨(k, i), hki⟩) hki.symm)
    rw [abs_le]
    exact ⟨by linarith only [hLo, (hdFour i j hij).2, (hdFour j k hkj.symm).2],
           by linarith only [hHi, (hdFour i j hij).1, (hdFour k i hki).1]⟩
  refine ⟨wSub ⟨(0, 1), by decide⟩, wSub ⟨(0, 2), by decide⟩, wSub ⟨(0, 3), by decide⟩,
    hwSubMem _, hwSubMem _, hwSubMem _, hwSubEq _, hwSubEq _, hwSubEq _,
    ⟨by linarith only [(hdFour 0 1 (by decide)).1], (hwSelf 0 1 (by decide)).2.1.2,
     (hwSelf 0 1 (by decide)).2.2.1, by linarith only [(hdFour 0 1 (by decide)).2],
     hoFour 0 1 (by decide) 2 (by decide), hoFour 0 1 (by decide) 3 (by decide)⟩,
    ⟨by linarith only [(hdFour 0 2 (by decide)).1], (hwSelf 0 2 (by decide)).2.1.2,
     hoFour 0 2 (by decide) 1 (by decide),
     (hwSelf 0 2 (by decide)).2.2.1, by linarith only [(hdFour 0 2 (by decide)).2],
     hoFour 0 2 (by decide) 3 (by decide)⟩,
    ⟨by linarith only [(hdFour 0 3 (by decide)).1], (hwSelf 0 3 (by decide)).2.1.2,
     hoFour 0 3 (by decide) 1 (by decide), hoFour 0 3 (by decide) 2 (by decide),
     (hwSelf 0 3 (by decide)).2.2.1, by linarith only [(hdFour 0 3 (by decide)).2]⟩⟩

private lemma local_triple_prod_ge_cube {x y z : ℝ}
    (hx : (99 / 100 : ℝ) ≤ x) (hy : (99 / 100 : ℝ) ≤ y) (hz : (99 / 100 : ℝ) ≤ z) :
    (970299 / 1000000 : ℝ) ≤ x * y * z := by
  have hxy : (9801 / 10000 : ℝ) ≤ x * y := by nlinarith only [hx, hy]
  nlinarith only [hxy, hz]

private lemma local_triple_prod_abs_two_small {x y z : ℝ}
    (hx : |x| ≤ 1) (hy : |y| ≤ (1 / 49 : ℝ)) (hz : |z| ≤ (1 / 49 : ℝ)) :
    |x * y * z| ≤ (1 / 2401 : ℝ) := by
  rw [abs_mul, abs_mul]
  have hxy : |x| * |y| ≤ 1 * (1 / 49 : ℝ) :=
    mul_le_mul hx hy (abs_nonneg _) zero_le_one
  calc |x| * |y| * |z| ≤ (1 * (1 / 49 : ℝ)) * (1 / 49 : ℝ) :=
        mul_le_mul hxy hz (abs_nonneg _) (by norm_num)
    _ = (1 / 2401 : ℝ) := by norm_num

private lemma local_triple_prod_abs_one_small {x y z : ℝ}
    (hx : |x| ≤ 1) (hy : |y| ≤ (1 / 49 : ℝ)) (hz : |z| ≤ 1) :
    |x * y * z| ≤ (1 / 49 : ℝ) := by
  rw [abs_mul, abs_mul]
  have hxy : |x| * |y| ≤ 1 * (1 / 49 : ℝ) :=
    mul_le_mul hx hy (abs_nonneg _) zero_le_one
  calc |x| * |y| * |z| ≤ (1 * (1 / 49 : ℝ)) * 1 :=
        mul_le_mul hxy hz (abs_nonneg _) (by norm_num)
    _ = (1 / 49 : ℝ) := by norm_num

private lemma localDetThreeCols_diag_pos_ge {rA rB rC : Fin 4 → ℝ}
    (hAOne : (99 / 100 : ℝ) ≤ rA 1 ∧ rA 1 ≤ 1)
    (hATwo : |rA 2| ≤ (1 / 49 : ℝ)) (hAThree : |rA 3| ≤ (1 / 49 : ℝ))
    (hBOne : |rB 1| ≤ (1 / 49 : ℝ))
    (hBTwo : (99 / 100 : ℝ) ≤ rB 2 ∧ rB 2 ≤ 1) (hBThree : |rB 3| ≤ (1 / 49 : ℝ))
    (hCOne : |rC 1| ≤ (1 / 49 : ℝ)) (hCTwo : |rC 2| ≤ (1 / 49 : ℝ))
    (hCThree : (99 / 100 : ℝ) ≤ rC 3 ∧ rC 3 ≤ 1) :
    (23 / 25 : ℝ) ≤ localDetThreeCols 1 2 3 rA rB rC := by
  have hD := local_triple_prod_ge_cube hAOne.1 hBTwo.1 hCThree.1
  have hOneAbs : |rA 1| ≤ 1 := abs_le.mpr ⟨by linarith only [hAOne.1], hAOne.2⟩
  have hTwoAbs : |rB 2| ≤ 1 := abs_le.mpr ⟨by linarith only [hBTwo.1], hBTwo.2⟩
  have hThreeAbs : |rC 3| ≤ 1 := abs_le.mpr ⟨by linarith only [hCThree.1], hCThree.2⟩
  have hCycOne := (abs_le.mp (local_triple_prod_abs_two_small hThreeAbs hATwo hBOne)).2
  have hCycTwo := (abs_le.mp (local_triple_prod_abs_two_small hTwoAbs hAThree hCOne)).2
  have hSwapOne := (abs_le.mp (local_triple_prod_abs_two_small hOneAbs hBThree hCTwo)).2
  have hSwapTwo := (abs_le.mp (local_triple_prod_abs_two_small
    (le_trans hATwo (by norm_num)) hBThree hCOne)).1
  have hSwapThree := (abs_le.mp (local_triple_prod_abs_two_small
    (le_trans hAThree (by norm_num)) hBOne hCTwo)).1
  dsimp [localDetThreeCols]
  linarith only [hD, hCycOne, hCycTwo, hSwapOne, hSwapTwo, hSwapThree]

private lemma localDetThreeCols_lead_neg_le {colQ colR : Fin 4} {vLead vSecond vThird : Fin 4 → ℝ}
    (hLead : -1 ≤ vLead 0 ∧ vLead 0 ≤ -(99 / 100 : ℝ))
    (hLeadQ : |vLead colQ| ≤ (1 / 49 : ℝ)) (hLeadR : |vLead colR| ≤ (1 / 49 : ℝ))
    (hSecZero : |vSecond 0| ≤ 1)
    (hSecQ : (99 / 100 : ℝ) ≤ vSecond colQ ∧ vSecond colQ ≤ 1)
    (hSecR : |vSecond colR| ≤ (1 / 49 : ℝ))
    (hThirdZero : |vThird 0| ≤ 1) (hThirdQ : |vThird colQ| ≤ (1 / 49 : ℝ))
    (hThirdR : (99 / 100 : ℝ) ≤ vThird colR ∧ vThird colR ≤ 1) :
    localDetThreeCols 0 colQ colR vLead vSecond vThird ≤ -(23 / 25 : ℝ) := by
  have hMain := local_triple_prod_ge_cube (x := -vLead 0) (by linarith only [hLead.2]) hSecQ.1 hThirdR.1
  have hMainNeg : vLead 0 * vSecond colQ * vThird colR ≤ -(970299 / 1000000 : ℝ) := by
    linarith only [hMain]
  have hLeadAbs : |vLead 0| ≤ 1 := abs_le.mpr ⟨hLead.1, by linarith only [hLead.2]⟩
  have hSecQAbs : |vSecond colQ| ≤ 1 := abs_le.mpr ⟨by linarith only [hSecQ.1], hSecQ.2⟩
  have hThirdRAbs : |vThird colR| ≤ 1 := abs_le.mpr ⟨by linarith only [hThirdR.1], hThirdR.2⟩
  have hTFirst := (abs_le.mp (local_triple_prod_abs_two_small hThirdZero hLeadQ hSecR)).2
  have hTSecond := (abs_le.mp (local_triple_prod_abs_two_small hSecZero hLeadR hThirdQ)).2
  have hTThird := (abs_le.mp (local_triple_prod_abs_two_small hLeadAbs hSecR hThirdQ)).1
  have hTFourth := (abs_le.mp (local_triple_prod_abs_one_small hSecZero hLeadQ hThirdRAbs)).1
  have hTFifth := (abs_le.mp (local_triple_prod_abs_one_small hSecQAbs hLeadR hThirdZero)).1
  dsimp [localDetThreeCols]
  linarith

private theorem pair_sum_ge_one_active_positive_sum_le
    {PolarPool : Set (Fin 4 → ℝ)}
    (hMaxDet : ∀ wTuple : Fin 4 → (Fin 4 → ℝ), (∀ r, wTuple r ∈ PolarPool) →
      |(Matrix.of wTuple).det| ≤ 1)
    (hBasis : ∀ k : Fin 4, stdBasis k ∈ PolarPool)
    {wZeroOne wZeroTwo wZeroThree u : Fin 4 → ℝ}
    (hwMemOne : wZeroOne ∈ PolarPool) (hwMemTwo : wZeroTwo ∈ PolarPool)
    (hwMemThree : wZeroThree ∈ PolarPool) (huMem : u ∈ PolarPool)
    (huZero : 0 ≤ u 0)
    (hBOne : (99 / 100 : ℝ) ≤ wZeroOne 0 ∧ wZeroOne 0 ≤ 1 ∧
      -1 ≤ wZeroOne 1 ∧ wZeroOne 1 ≤ -(99 / 100 : ℝ) ∧
      |wZeroOne 2| ≤ (1 / 49 : ℝ) ∧ |wZeroOne 3| ≤ (1 / 49 : ℝ))
    (hBTwo : (99 / 100 : ℝ) ≤ wZeroTwo 0 ∧ wZeroTwo 0 ≤ 1 ∧
      |wZeroTwo 1| ≤ (1 / 49 : ℝ) ∧
      -1 ≤ wZeroTwo 2 ∧ wZeroTwo 2 ≤ -(99 / 100 : ℝ) ∧
      |wZeroTwo 3| ≤ (1 / 49 : ℝ))
    (hBThree : (99 / 100 : ℝ) ≤ wZeroThree 0 ∧ wZeroThree 0 ≤ 1 ∧
      |wZeroThree 1| ≤ (1 / 49 : ℝ) ∧ |wZeroThree 2| ≤ (1 / 49 : ℝ) ∧
      -1 ≤ wZeroThree 3 ∧ wZeroThree 3 ≤ -(99 / 100 : ℝ)) :
    u 0 + max (u 1) 0 + max (u 2) 0 + max (u 3) 0 ≤ (25 / 23 : ℝ) := by
  let origOne : Fin 4 → ℝ := if 0 ≤ u 1 then wZeroOne else stdBasis 1
  let origTwo : Fin 4 → ℝ := if 0 ≤ u 2 then wZeroTwo else stdBasis 2
  let origThree : Fin 4 → ℝ := if 0 ≤ u 3 then wZeroThree else stdBasis 3
  let unitOne : Fin 4 → ℝ := if decide (0 ≤ u 1) then -origOne else origOne
  let unitTwo : Fin 4 → ℝ := if decide (0 ≤ u 2) then -origTwo else origTwo
  let unitThree : Fin 4 → ℝ := if decide (0 ≤ u 3) then -origThree else origThree
  have hDetOrig : |(Matrix.of ![origOne, origTwo, origThree, u]).det| ≤ 1 := by
    refine hMaxDet ![origOne, origTwo, origThree, u] fun idx => ?_
    fin_cases idx
    · dsimp [origOne]; split_ifs; exact hwMemOne; exact hBasis 1
    · dsimp [origTwo]; split_ifs; exact hwMemTwo; exact hBasis 2
    · dsimp [origThree]; split_ifs; exact hwMemThree; exact hBasis 3
    · exact huMem
  have hDetUnit : |(Matrix.of ![unitOne, unitTwo, unitThree, u]).det| ≤ 1 := by
    dsimp [unitOne, unitTwo, unitThree]
    rwa [local_abs_det_sign_rows (decide (0 ≤ u 1)) (decide (0 ≤ u 2)) (decide (0 ≤ u 3))]
  have hUOneBounds : |unitOne 0| ≤ 1 ∧ ((99 / 100 : ℝ) ≤ unitOne 1 ∧ unitOne 1 ≤ 1) ∧
      |unitOne 2| ≤ (1 / 49 : ℝ) ∧ |unitOne 3| ≤ (1 / 49 : ℝ) := by
    dsimp [unitOne, origOne]
    by_cases hP : 0 ≤ u 1
    · rw [decide_eq_true hP]; simp only [↓reduceIte, hP, Pi.neg_apply, abs_neg]
      exact ⟨abs_le.mpr ⟨by linarith only [hBOne.1], hBOne.2.1⟩,
        ⟨by linarith only [hBOne.2.2.2.1], by linarith only [hBOne.2.2.1]⟩,
        hBOne.2.2.2.2.1, hBOne.2.2.2.2.2⟩
    · rw [decide_eq_false hP]; simp only [Bool.false_eq_true, ↓reduceIte, hP, stdBasis, Fin.isValue]
      norm_num
  have hUTwoBounds : |unitTwo 0| ≤ 1 ∧ |unitTwo 1| ≤ (1 / 49 : ℝ) ∧
      ((99 / 100 : ℝ) ≤ unitTwo 2 ∧ unitTwo 2 ≤ 1) ∧ |unitTwo 3| ≤ (1 / 49 : ℝ) := by
    dsimp [unitTwo, origTwo]
    by_cases hP : 0 ≤ u 2
    · rw [decide_eq_true hP]; simp only [↓reduceIte, hP, Pi.neg_apply, abs_neg]
      exact ⟨abs_le.mpr ⟨by linarith only [hBTwo.1], hBTwo.2.1⟩, hBTwo.2.2.1,
        ⟨by linarith only [hBTwo.2.2.2.2.1], by linarith only [hBTwo.2.2.2.1]⟩, hBTwo.2.2.2.2.2⟩
    · rw [decide_eq_false hP]; simp only [Bool.false_eq_true, ↓reduceIte, hP, stdBasis, Fin.isValue]
      norm_num
  have hUThreeBounds : |unitThree 0| ≤ 1 ∧ |unitThree 1| ≤ (1 / 49 : ℝ) ∧
      |unitThree 2| ≤ (1 / 49 : ℝ) ∧ ((99 / 100 : ℝ) ≤ unitThree 3 ∧ unitThree 3 ≤ 1) := by
    dsimp [unitThree, origThree]
    by_cases hP : 0 ≤ u 3
    · rw [decide_eq_true hP]; simp only [↓reduceIte, hP, Pi.neg_apply, abs_neg]
      exact ⟨abs_le.mpr ⟨by linarith only [hBThree.1], hBThree.2.1⟩,
        hBThree.2.2.1, hBThree.2.2.2.1,
        ⟨by linarith only [hBThree.2.2.2.2.2], by linarith only [hBThree.2.2.2.2.1]⟩⟩
    · rw [decide_eq_false hP]; simp only [Bool.false_eq_true, ↓reduceIte, hP, stdBasis, Fin.isValue]
      norm_num
  have hTermZero : -u 0 * localDetThreeCols 1 2 3 unitOne unitTwo unitThree ≤ -(23 / 25 : ℝ) * u 0 := by
    have hCof := localDetThreeCols_diag_pos_ge hUOneBounds.2.1 hUOneBounds.2.2.1 hUOneBounds.2.2.2
      hUTwoBounds.2.1 hUTwoBounds.2.2.1 hUTwoBounds.2.2.2
      hUThreeBounds.2.1 hUThreeBounds.2.2.1 hUThreeBounds.2.2.2
    nlinarith only [huZero, hCof]
  have hTermOne : u 1 * localDetThreeCols 0 2 3 unitOne unitTwo unitThree ≤
      -(23 / 25 : ℝ) * max (u 1) 0 := by
    by_cases hP : 0 ≤ u 1
    · have hLead : -1 ≤ unitOne 0 ∧ unitOne 0 ≤ -(99 / 100 : ℝ) := by
        dsimp [unitOne, origOne]; rw [decide_eq_true hP]; simp [hP]
        exact ⟨hBOne.2.1, hBOne.1⟩
      have hCof := localDetThreeCols_lead_neg_le hLead hUOneBounds.2.2.1 hUOneBounds.2.2.2
        hUTwoBounds.1 hUTwoBounds.2.2.1 hUTwoBounds.2.2.2
        hUThreeBounds.1 hUThreeBounds.2.2.1 hUThreeBounds.2.2.2
      rw [max_eq_left hP]; nlinarith only [hP, hCof]
    · have hEqBasis : unitOne = stdBasis 1 := by
        dsimp [unitOne, origOne]; rw [decide_eq_false hP]; simp [hP]
      have hZeroCof : localDetThreeCols 0 2 3 unitOne unitTwo unitThree = 0 := by
        rw [hEqBasis]; dsimp [localDetThreeCols, stdBasis]; ring
      rw [hZeroCof, mul_zero, max_eq_right (le_of_not_ge hP), mul_zero]
  have hTermTwo : -u 2 * localDetThreeCols 0 1 3 unitOne unitTwo unitThree ≤
      -(23 / 25 : ℝ) * max (u 2) 0 := by
    by_cases hP : 0 ≤ u 2
    · have hLead : -1 ≤ unitTwo 0 ∧ unitTwo 0 ≤ -(99 / 100 : ℝ) := by
        dsimp [unitTwo, origTwo]; rw [decide_eq_true hP]; simp [hP]
        exact ⟨hBTwo.2.1, hBTwo.1⟩
      have hSwap : localDetThreeCols 0 1 3 unitOne unitTwo unitThree =
          -localDetThreeCols 0 1 3 unitTwo unitOne unitThree := by
        dsimp [localDetThreeCols]; ring
      have hCof := localDetThreeCols_lead_neg_le hLead hUTwoBounds.2.1 hUTwoBounds.2.2.2
        hUOneBounds.1 hUOneBounds.2.1 hUOneBounds.2.2.2
        hUThreeBounds.1 hUThreeBounds.2.1 hUThreeBounds.2.2.2
      rw [hSwap, max_eq_left hP]; nlinarith only [hP, hCof]
    · have hEqBasis : unitTwo = stdBasis 2 := by
        dsimp [unitTwo, origTwo]; rw [decide_eq_false hP]; simp [hP]
      have hZeroCof : localDetThreeCols 0 1 3 unitOne unitTwo unitThree = 0 := by
        rw [hEqBasis]; dsimp [localDetThreeCols, stdBasis]; ring
      rw [hZeroCof, mul_zero, max_eq_right (le_of_not_ge hP), mul_zero]
  have hTermThree : u 3 * localDetThreeCols 0 1 2 unitOne unitTwo unitThree ≤
      -(23 / 25 : ℝ) * max (u 3) 0 := by
    by_cases hP : 0 ≤ u 3
    · have hLead : -1 ≤ unitThree 0 ∧ unitThree 0 ≤ -(99 / 100 : ℝ) := by
        dsimp [unitThree, origThree]; rw [decide_eq_true hP]; simp [hP]
        exact ⟨hBThree.2.1, hBThree.1⟩
      have hCycle : localDetThreeCols 0 1 2 unitOne unitTwo unitThree =
          localDetThreeCols 0 1 2 unitThree unitOne unitTwo := by
        dsimp [localDetThreeCols]; ring
      have hCof := localDetThreeCols_lead_neg_le hLead hUThreeBounds.2.1 hUThreeBounds.2.2.1
        hUOneBounds.1 hUOneBounds.2.1 hUOneBounds.2.2.1
        hUTwoBounds.1 hUTwoBounds.2.1 hUTwoBounds.2.2.1
      rw [hCycle, max_eq_left hP]; nlinarith only [hP, hCof]
    · have hEqBasis : unitThree = stdBasis 3 := by
        dsimp [unitThree, origThree]; rw [decide_eq_false hP]; simp [hP]
      have hZeroCof : localDetThreeCols 0 1 2 unitOne unitTwo unitThree = 0 := by
        rw [hEqBasis]; dsimp [localDetThreeCols, stdBasis]; ring
      rw [hZeroCof, mul_zero, max_eq_right (le_of_not_ge hP), mul_zero]
  have hDetLower := (abs_le.mp hDetUnit).1
  rw [local_det_four_rows_eq] at hDetLower
  linarith only [hDetLower, hTermZero, hTermOne, hTermTwo, hTermThree]

private lemma pair_sum_ge_one_qk_witness_diff_le
    {c : Fin 4 → (Fin 4 → ℝ)}
    (hcTop : ∀ r : Fin 4, c r r = 1)
    (hcMid : ∀ p q : Fin 4, q ≠ p → |c p q - 1 / 2| ≤ (1 / 48 : ℝ))
    {yMin w : Fin 4 → ℝ}
    (hyCube : ∀ k : Fin 4, 0 ≤ yMin k ∧ yMin k ≤ 1)
    {r : Fin 4} (hrZero : r ≠ 0)
    (hwTrunc : 0 ≤ ∑ k : Fin 4, w k * (yMin k - c r k))
    (hwZero : (99 / 100 : ℝ) ≤ w 0 ∧ w 0 ≤ 1)
    (hwR : -1 ≤ w r ∧ w r ≤ -(99 / 100 : ℝ))
    (hwOff : ∀ k : Fin 4, k ≠ 0 → k ≠ r → |w k| ≤ (1 / 49 : ℝ)) :
    yMin r - c 0 r ≤ yMin 0 + (1 / 14 : ℝ) := by
  have hZeroTerm : w 0 * (yMin 0 - c r 0) ≤ yMin 0 - (1 / 2 : ℝ) + (1 / 200 : ℝ) + (1 / 48 : ℝ) := by
    have hHyZero := hyCube 0
    have hDecomp : w 0 * (yMin 0 - c r 0) =
        (yMin 0 - 1 / 2) - (1 - w 0) * (yMin 0 - 1 / 2) + w 0 * (1 / 2 - c r 0) := by
      ring
    have hMidTerm : |(1 - w 0) * (yMin 0 - 1 / 2)| ≤ (1 / 100 : ℝ) * (1 / 2 : ℝ) := by
      rw [abs_mul]
      exact mul_le_mul (abs_le.mpr ⟨by linarith only [hwZero.2], by linarith only [hwZero.1]⟩)
        (abs_le.mpr ⟨by linarith only [hHyZero.1], by linarith only [hHyZero.2]⟩)
        (abs_nonneg _) (by norm_num)
    have hUpperThird : w 0 * (1 / 2 - c r 0) ≤ 1 * (1 / 48 : ℝ) := by
      have hAbs : |w 0 * (1 / 2 - c r 0)| ≤ 1 * (1 / 48 : ℝ) := by
        rw [abs_mul]
        exact mul_le_mul (abs_le.mpr ⟨by linarith only [hwZero.1], hwZero.2⟩)
          (by rw [abs_sub_comm]; exact hcMid r 0 hrZero.symm) (abs_nonneg _) zero_le_one
      exact (abs_le.mp hAbs).2
    linarith only [hDecomp, (abs_le.mp hMidTerm).1, hUpperThird]
  have hRTerm : w r * (yMin r - c r r) ≤ 1 - yMin r := by
    rw [hcTop r]
    have hHyR := hyCube r
    have hId : w r * (yMin r - 1) = (1 - yMin r) - (1 + w r) * (1 - yMin r) := by ring
    have hNonneg : 0 ≤ (1 + w r) * (1 - yMin r) :=
      mul_nonneg (by linarith only [hwR.1]) (by linarith only [hHyR.2])
    linarith only [hId, hNonneg]
  have hOffTerm : ∀ k : Fin 4, k ≠ 0 → k ≠ r →
      w k * (yMin k - c r k) ≤ (1 / 49 : ℝ) * (25 / 48 : ℝ) := by
    intro k hkZero hkr
    have hHyK := hyCube k
    have hCrK := abs_le.mp (hcMid r k hkr)
    have hDiffAbs : |yMin k - c r k| ≤ (25 / 48 : ℝ) :=
      abs_le.mpr ⟨by linarith only [hHyK.1, hCrK.2], by linarith only [hHyK.2, hCrK.1]⟩
    calc w k * (yMin k - c r k)
        ≤ |w k * (yMin k - c r k)| := le_abs_self _
      _ = |w k| * |yMin k - c r k| := abs_mul _ _
      _ ≤ (1 / 49 : ℝ) * (25 / 48 : ℝ) :=
          mul_le_mul (hwOff k hkZero hkr) hDiffAbs (abs_nonneg _) (by norm_num)
  have hCZeroR := abs_le.mp (hcMid 0 r hrZero)
  rw [Fin.sum_univ_four] at hwTrunc
  have hrCases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by fin_cases r <;> simp
  rcases hrCases with rfl | rfl | rfl | rfl
  · exact False.elim (hrZero rfl)
  · have hTwo := hOffTerm 2 (by decide) (by decide)
    have hThree := hOffTerm 3 (by decide) (by decide)
    linarith only [hwTrunc, hZeroTerm, hRTerm, hTwo, hThree, hCZeroR.1]
  · have hOne := hOffTerm 1 (by decide) (by decide)
    have hThree := hOffTerm 3 (by decide) (by decide)
    linarith only [hwTrunc, hZeroTerm, hRTerm, hOne, hThree, hCZeroR.1]
  · have hOne := hOffTerm 1 (by decide) (by decide)
    have hTwo := hOffTerm 2 (by decide) (by decide)
    linarith only [hwTrunc, hZeroTerm, hRTerm, hOne, hTwo, hCZeroR.1]

private lemma pair_sum_ge_one_blocker_basic_bounds
    {c : Fin 4 → (Fin 4 → ℝ)}
    (hcTop : ∀ r : Fin 4, c r r = 1)
    (hcMid : ∀ p q : Fin 4, q ≠ p → |c p q - 1 / 2| ≤ (1 / 48 : ℝ))
    {PointPool PolarPool : Set (Fin 4 → ℝ)}
    (hChords : ∀ k : Fin 4, c k ∈ PointPool ∧ c k - stdBasis k ∈ PointPool)
    (hPolar : ∀ w ∈ PolarPool, ∀ x ∈ PointPool, ∀ y ∈ PointPool,
      |∑ k : Fin 4, w k * (x k - y k)| ≤ 1)
    {u : Fin 4 → ℝ} (huPolar : u ∈ PolarPool)
    (huSupport : ∀ y ∈ PointPool, (∑ k : Fin 4, u k * y k) ≤ ∑ k : Fin 4, u k * c 0 k)
    (huDir : 0 ≤ ∑ k : Fin 4,
      u k * contactQuarterDir c (cornerMaskOfFlags (fun k => decide (k = 0))) k) :
    (∀ k : Fin 4, |u k| ≤ 1) ∧
    0 ≤ u 0 ∧
    (∀ r : Fin 4, r ≠ 0 → |u r| ≤ u 0 + (1 / 4 : ℝ)) ∧
    -(1 / 6 : ℝ) ≤ -u 0 + u 1 + u 2 + u 3 := by
  have huAbs : ∀ k : Fin 4, |u k| ≤ 1 := by
    intro k
    have hPair := hPolar u huPolar (c k) (hChords k).1 (c k - stdBasis k) (hChords k).2
    have hSimp : (∑ r : Fin 4, u r * (c k r - (c k - stdBasis k) r)) = u k := by
      fin_cases k <;> simp [stdBasis]
    rwa [hSimp] at hPair
  have huZero : 0 ≤ u 0 := by
    have hBase := huSupport (c 0 - stdBasis 0) (hChords 0).2
    simp only [Fin.sum_univ_four, Pi.sub_apply, stdBasis, Fin.isValue, ↓reduceIte] at hBase
    norm_num at hBase
    linarith only [hBase]
  have huDom : ∀ r : Fin 4, r ≠ 0 → |u r| ≤ u 0 + (1 / 4 : ℝ) := by
    intro r hrZero
    have hUpperPt := huSupport (c r) (hChords r).1
    have hLowerPt := huSupport (c r - stdBasis r) (hChords r).2
    have hZAbs : |u 0 * c r 0 - u 0 / 2| ≤ (1 / 48 : ℝ) := by
      have hId : u 0 * c r 0 - u 0 / 2 = u 0 * (c r 0 - 1 / 2) := by ring
      rw [hId, abs_mul]
      calc |u 0| * |c r 0 - 1 / 2| ≤ 1 * (1 / 48 : ℝ) :=
          mul_le_mul (huAbs 0) (hcMid r 0 hrZero.symm) (abs_nonneg _) zero_le_one
        _ = (1 / 48 : ℝ) := one_mul _
    have hTAbs : |u r / 2 - u r * c 0 r| ≤ (1 / 48 : ℝ) := by
      have hId : u r / 2 - u r * c 0 r = -(u r * (c 0 r - 1 / 2)) := by ring
      rw [hId, abs_neg, abs_mul]
      calc |u r| * |c 0 r - 1 / 2| ≤ 1 * (1 / 48 : ℝ) :=
          mul_le_mul (huAbs r) (hcMid 0 r hrZero) (abs_nonneg _) zero_le_one
        _ = (1 / 48 : ℝ) := one_mul _
    have hRemProd : ∀ k : Fin 4, k ≠ 0 → k ≠ r → |u k * c r k - u k * c 0 k| ≤ (1 / 24 : ℝ) := by
      intro k hkZero hkr
      have hDiff : |c r k - c 0 k| ≤ (1 / 24 : ℝ) := by
        calc |c r k - c 0 k|
            = |(c r k - 1 / 2) - (c 0 k - 1 / 2)| := by ring_nf
          _ ≤ |c r k - 1 / 2| + |c 0 k - 1 / 2| := abs_sub _ _
          _ ≤ (1 / 24 : ℝ) := by linarith only [hcMid r k hkr, hcMid 0 k hkZero]
      have hSub : u k * c r k - u k * c 0 k = u k * (c r k - c 0 k) := by ring
      rw [hSub, abs_mul]
      calc |u k| * |c r k - c 0 k| ≤ 1 * (1 / 24 : ℝ) :=
          mul_le_mul (huAbs k) hDiff (abs_nonneg _) zero_le_one
        _ = (1 / 24 : ℝ) := one_mul _
    fin_cases r
    · exact False.elim (hrZero rfl)
    · dsimp at hUpperPt hLowerPt hZAbs hTAbs hRemProd ⊢
      obtain ⟨hA, _⟩ := abs_le.mp (hRemProd 2 (by decide) (by decide))
      obtain ⟨hB, _⟩ := abs_le.mp (hRemProd 3 (by decide) (by decide))
      obtain ⟨hZ, _⟩ := abs_le.mp hZAbs; obtain ⟨hT, _⟩ := abs_le.mp hTAbs
      simp only [Fin.sum_univ_four, stdBasis, Fin.isValue] at hUpperPt hLowerPt
      rw [hcTop 0, hcTop 1] at hUpperPt hLowerPt; norm_num at hUpperPt hLowerPt; rw [abs_le]
      exact ⟨by linarith only [hLowerPt, hZ, hT, hA, hB],
             by linarith only [hUpperPt, hZ, hT, hA, hB]⟩
    · dsimp at hUpperPt hLowerPt hZAbs hTAbs hRemProd ⊢
      obtain ⟨hA, _⟩ := abs_le.mp (hRemProd 1 (by decide) (by decide))
      obtain ⟨hB, _⟩ := abs_le.mp (hRemProd 3 (by decide) (by decide))
      obtain ⟨hZ, _⟩ := abs_le.mp hZAbs; obtain ⟨hT, _⟩ := abs_le.mp hTAbs
      simp only [Fin.sum_univ_four, stdBasis, Fin.isValue] at hUpperPt hLowerPt
      rw [hcTop 0, hcTop 2] at hUpperPt hLowerPt; norm_num at hUpperPt hLowerPt; rw [abs_le]
      exact ⟨by linarith only [hLowerPt, hZ, hT, hA, hB],
             by linarith only [hUpperPt, hZ, hT, hA, hB]⟩
    · dsimp at hUpperPt hLowerPt hZAbs hTAbs hRemProd ⊢
      obtain ⟨hA, _⟩ := abs_le.mp (hRemProd 1 (by decide) (by decide))
      obtain ⟨hB, _⟩ := abs_le.mp (hRemProd 2 (by decide) (by decide))
      obtain ⟨hZ, _⟩ := abs_le.mp hZAbs; obtain ⟨hT, _⟩ := abs_le.mp hTAbs
      simp only [Fin.sum_univ_four, stdBasis, Fin.isValue] at hUpperPt hLowerPt
      rw [hcTop 0, hcTop 3] at hUpperPt hLowerPt; norm_num at hUpperPt hLowerPt; rw [abs_le]
      exact ⟨by linarith only [hLowerPt, hZ, hT, hA, hB],
             by linarith only [hUpperPt, hZ, hT, hA, hB]⟩
  have hCent : ∀ r : Fin 4, |contactCentroid c r - 1 / 2| ≤ (3 / 192 : ℝ) := by
    intro r
    fin_cases r
    · dsimp [contactCentroid, stdBasis]; simp only [Fin.sum_univ_four, Fin.isValue]
      rw [hcTop 0]; norm_num; rw [abs_le]
      obtain ⟨lA, uA⟩ := abs_le.mp (hcMid 1 0 (by decide))
      obtain ⟨lB, uB⟩ := abs_le.mp (hcMid 2 0 (by decide))
      obtain ⟨lC, uC⟩ := abs_le.mp (hcMid 3 0 (by decide))
      exact ⟨by linarith only [lA, lB, lC], by linarith only [uA, uB, uC]⟩
    · dsimp [contactCentroid, stdBasis]; simp only [Fin.sum_univ_four, Fin.isValue]
      rw [hcTop 1]; norm_num; rw [abs_le]
      obtain ⟨lA, uA⟩ := abs_le.mp (hcMid 0 1 (by decide))
      obtain ⟨lB, uB⟩ := abs_le.mp (hcMid 2 1 (by decide))
      obtain ⟨lC, uC⟩ := abs_le.mp (hcMid 3 1 (by decide))
      exact ⟨by linarith only [lA, lB, lC], by linarith only [uA, uB, uC]⟩
    · dsimp [contactCentroid, stdBasis]; simp only [Fin.sum_univ_four, Fin.isValue]
      rw [hcTop 2]; norm_num; rw [abs_le]
      obtain ⟨lA, uA⟩ := abs_le.mp (hcMid 0 2 (by decide))
      obtain ⟨lB, uB⟩ := abs_le.mp (hcMid 1 2 (by decide))
      obtain ⟨lC, uC⟩ := abs_le.mp (hcMid 3 2 (by decide))
      exact ⟨by linarith only [lA, lB, lC], by linarith only [uA, uB, uC]⟩
    · dsimp [contactCentroid, stdBasis]; simp only [Fin.sum_univ_four, Fin.isValue]
      rw [hcTop 3]; norm_num; rw [abs_le]
      obtain ⟨lA, uA⟩ := abs_le.mp (hcMid 0 3 (by decide))
      obtain ⟨lB, uB⟩ := abs_le.mp (hcMid 1 3 (by decide))
      obtain ⟨lC, uC⟩ := abs_le.mp (hcMid 2 3 (by decide))
      exact ⟨by linarith only [lA, lB, lC], by linarith only [uA, uB, uC]⟩
  have huCone : -(1 / 6 : ℝ) ≤ -u 0 + u 1 + u 2 + u 3 := by
    let flagZero : Fin 4 → Bool := fun k => decide (k = 0)
    have hTerm : ∀ r : Fin 4,
        u r * contactQuarterDir c (cornerMaskOfFlags flagZero) r ≤
          (3 / 192 : ℝ) + u r * (1 / 2 - if flagZero r then 7 / 8 else 1 / 8) := by
      intro r
      have hP : |u r * (contactCentroid c r - 1 / 2)| ≤ (3 / 192 : ℝ) := by
        rw [abs_mul]
        calc |u r| * |contactCentroid c r - 1 / 2| ≤ 1 * (3 / 192 : ℝ) :=
            mul_le_mul (huAbs r) (hCent r) (abs_nonneg _) zero_le_one
          _ = (3 / 192 : ℝ) := one_mul _
      have hEq : u r * contactQuarterDir c (cornerMaskOfFlags flagZero) r =
          u r * (contactCentroid c r - 1 / 2) +
          u r * (1 / 2 - if flagZero r then 7 / 8 else 1 / 8) := by
        rw [contactQuarterDir_cornerMask]; ring
      linarith only [(abs_le.mp hP).2, hEq]
    have hZ := hTerm 0; have hO := hTerm 1; have hTw := hTerm 2; have hTh := hTerm 3
    dsimp [flagZero] at hZ hO hTw hTh; norm_num at hZ hO hTw hTh
    rw [Fin.sum_univ_four] at huDir
    linarith only [huDir, hZ, hO, hTw, hTh]
  exact ⟨huAbs, huZero, huDom, huCone⟩

private lemma pair_sum_ge_one_four_var_small_contradiction {uZero uOne uTwo uThree : ℝ}
    (_huZero : 0 ≤ uZero)
    (_hDomOneLo : -(uZero + 1 / 4) ≤ uOne) (hDomOneHi : uOne ≤ uZero + 1 / 4)
    (_hDomTwoLo : -(uZero + 1 / 4) ≤ uTwo) (_hDomTwoHi : uTwo ≤ uZero + 1 / 4)
    (hDomThreeLo : -(uZero + 1 / 4) ≤ uThree) (_hDomThreeHi : uThree ≤ uZero + 1 / 4)
    (hCone : -(1 / 6 : ℝ) ≤ -uZero + uOne + uTwo + uThree)
    (hActive : uZero + max uOne 0 + max uTwo 0 + max uThree 0 ≤ (25 / 23 : ℝ))
    (hComb : 1 ≤ uZero +
      (25 / 48 : ℝ) * (max uOne 0 + max uTwo 0 + max uThree 0) +
      (9 / 28 : ℝ) * (max (-uOne) 0 + max (-uTwo) 0 + max (-uThree) 0)) :
    False := by
  rcases le_total 0 uOne with hOne | hOne
  · obtain ⟨pOne, nOne⟩ := (local_posPart_add_negPart uOne).1 hOne
    rw [pOne] at hActive hComb; rw [nOne] at hComb
    rcases le_total 0 uTwo with hTwo | hTwo
    · obtain ⟨pTwo, nTwo⟩ := (local_posPart_add_negPart uTwo).1 hTwo
      rw [pTwo] at hActive hComb; rw [nTwo] at hComb
      rcases le_total 0 uThree with hThree | hThree
      · obtain ⟨pThree, nThree⟩ := (local_posPart_add_negPart uThree).1 hThree
        rw [pThree] at hActive hComb; rw [nThree] at hComb; linarith
      · obtain ⟨pThree, nThree⟩ := (local_posPart_add_negPart uThree).2 hThree
        rw [pThree] at hActive hComb; rw [nThree] at hComb; linarith
    · obtain ⟨pTwo, nTwo⟩ := (local_posPart_add_negPart uTwo).2 hTwo
      rw [pTwo] at hActive hComb; rw [nTwo] at hComb
      rcases le_total 0 uThree with hThree | hThree
      · obtain ⟨pThree, nThree⟩ := (local_posPart_add_negPart uThree).1 hThree
        rw [pThree] at hActive hComb; rw [nThree] at hComb; linarith
      · obtain ⟨pThree, nThree⟩ := (local_posPart_add_negPart uThree).2 hThree
        rw [pThree] at hActive hComb; rw [nThree] at hComb; linarith
  · obtain ⟨pOne, nOne⟩ := (local_posPart_add_negPart uOne).2 hOne
    rw [pOne] at hActive hComb; rw [nOne] at hComb
    rcases le_total 0 uTwo with hTwo | hTwo
    · obtain ⟨pTwo, nTwo⟩ := (local_posPart_add_negPart uTwo).1 hTwo
      rw [pTwo] at hActive hComb; rw [nTwo] at hComb
      rcases le_total 0 uThree with hThree | hThree
      · obtain ⟨pThree, nThree⟩ := (local_posPart_add_negPart uThree).1 hThree
        rw [pThree] at hActive hComb; rw [nThree] at hComb; linarith
      · obtain ⟨pThree, nThree⟩ := (local_posPart_add_negPart uThree).2 hThree
        rw [pThree] at hActive hComb; rw [nThree] at hComb; linarith
    · obtain ⟨pTwo, nTwo⟩ := (local_posPart_add_negPart uTwo).2 hTwo
      rw [pTwo] at hActive hComb; rw [nTwo] at hComb
      rcases le_total 0 uThree with hThree | hThree
      · obtain ⟨pThree, nThree⟩ := (local_posPart_add_negPart uThree).1 hThree
        rw [pThree] at hActive hComb; rw [nThree] at hComb; linarith
      · obtain ⟨pThree, nThree⟩ := (local_posPart_add_negPart uThree).2 hThree
        rw [pThree] at hActive hComb; rw [nThree] at hComb; linarith

private lemma pair_sum_ge_one_four_var_large_contradiction {uZero uOne uTwo uThree : ℝ}
    (_huZero : 0 ≤ uZero)
    (hDomOneLo : -(uZero + 1 / 4) ≤ uOne) (hDomOneHi : uOne ≤ uZero + 1 / 4)
    (hDomTwoLo : -(uZero + 1 / 4) ≤ uTwo) (hDomTwoHi : uTwo ≤ uZero + 1 / 4)
    (hDomThreeLo : -(uZero + 1 / 4) ≤ uThree) (hDomThreeHi : uThree ≤ uZero + 1 / 4)
    (hCone : -(1 / 6 : ℝ) ≤ -uZero + uOne + uTwo + uThree)
    (hActive : uZero + max uOne 0 + max uTwo 0 + max uThree 0 ≤ (25 / 23 : ℝ))
    (hComb : 1 ≤ (3 / 4 : ℝ) * uZero +
      (25 / 48 : ℝ) * (max uOne 0 + max (-uOne) 0 + max uTwo 0 + max (-uTwo) 0 +
        max uThree 0 + max (-uThree) 0)) :
    False := by
  rcases le_total 0 uOne with hOne | hOne
  · obtain ⟨pOne, nOne⟩ := (local_posPart_add_negPart uOne).1 hOne
    rw [pOne] at hActive hComb; rw [nOne] at hComb
    rcases le_total 0 uTwo with hTwo | hTwo
    · obtain ⟨pTwo, nTwo⟩ := (local_posPart_add_negPart uTwo).1 hTwo
      rw [pTwo] at hActive hComb; rw [nTwo] at hComb
      rcases le_total 0 uThree with hThree | hThree
      · obtain ⟨pThree, nThree⟩ := (local_posPart_add_negPart uThree).1 hThree
        rw [pThree] at hActive hComb; rw [nThree] at hComb; linarith
      · obtain ⟨pThree, nThree⟩ := (local_posPart_add_negPart uThree).2 hThree
        rw [pThree] at hActive hComb; rw [nThree] at hComb; linarith
    · obtain ⟨pTwo, nTwo⟩ := (local_posPart_add_negPart uTwo).2 hTwo
      rw [pTwo] at hActive hComb; rw [nTwo] at hComb
      rcases le_total 0 uThree with hThree | hThree
      · obtain ⟨pThree, nThree⟩ := (local_posPart_add_negPart uThree).1 hThree
        rw [pThree] at hActive hComb; rw [nThree] at hComb; linarith
      · obtain ⟨pThree, nThree⟩ := (local_posPart_add_negPart uThree).2 hThree
        rw [pThree] at hActive hComb; rw [nThree] at hComb; linarith
  · obtain ⟨pOne, nOne⟩ := (local_posPart_add_negPart uOne).2 hOne
    rw [pOne] at hActive hComb; rw [nOne] at hComb
    rcases le_total 0 uTwo with hTwo | hTwo
    · obtain ⟨pTwo, nTwo⟩ := (local_posPart_add_negPart uTwo).1 hTwo
      rw [pTwo] at hActive hComb; rw [nTwo] at hComb
      rcases le_total 0 uThree with hThree | hThree
      · obtain ⟨pThree, nThree⟩ := (local_posPart_add_negPart uThree).1 hThree
        rw [pThree] at hActive hComb; rw [nThree] at hComb; linarith
      · obtain ⟨pThree, nThree⟩ := (local_posPart_add_negPart uThree).2 hThree
        rw [pThree] at hActive hComb; rw [nThree] at hComb; linarith
    · obtain ⟨pTwo, nTwo⟩ := (local_posPart_add_negPart uTwo).2 hTwo
      rw [pTwo] at hActive hComb; rw [nTwo] at hComb
      rcases le_total 0 uThree with hThree | hThree
      · obtain ⟨pThree, nThree⟩ := (local_posPart_add_negPart uThree).1 hThree
        rw [pThree] at hActive hComb; rw [nThree] at hComb; linarith
      · obtain ⟨pThree, nThree⟩ := (local_posPart_add_negPart uThree).2 hThree
        rw [pThree] at hActive hComb; rw [nThree] at hComb; linarith

/-- **Pair-Sum-`≥ 1` Widened 12-Dimensional Midpoint Hypercube (`≤ 1 / 48`)**:
No contact matrix `c` satisfying `1 ≤ c p q + c q p` and `|c p q - 1 / 2| ≤ 1 / 48` (`q ≠ p`)
admits a Subcase-2b polar certificate. -/
theorem not_hasSubcaseTwoBPolarCertificate_pair_sum_ge_one_near_midpoint
    {c : Fin 4 → (Fin 4 → ℝ)}
    (hcSum : ∀ p q : Fin 4, q ≠ p → 1 ≤ c p q + c q p)
    (hcMid : ∀ p q : Fin 4, q ≠ p → |c p q - 1 / 2| ≤ (1 / 48 : ℝ)) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  rintro ⟨hcTop, _, _, PointPool, PolarPool, hCube, hChords, hPolar, hMaxDet, hBasis,
    hPairs, hBlocks⟩
  obtain ⟨wZeroOne, wZeroTwo, wZeroThree, hwMemOne, hwMemTwo, hwMemThree,
    hwEqOne, hwEqTwo, hwEqThree, hBOne, hBTwo, hBThree⟩ :=
    pair_sum_ge_one_pinched_pair_family hcTop hcSum hcMid hChords hPolar hMaxDet hBasis hPairs
  obtain ⟨u, huPolar, yMin, hyMinMem, huSupport, huDir, huWidth⟩ :=
    hBlocks 0 (cornerMaskOfFlags (fun k => decide (k = 0)))
  obtain ⟨_, huZero, huDom, huCone⟩ :=
    pair_sum_ge_one_blocker_basic_bounds hcTop hcMid hChords hPolar huPolar huSupport huDir
  have hActiveLe := pair_sum_ge_one_active_positive_sum_le hMaxDet hBasis
    hwMemOne hwMemTwo hwMemThree huPolar huZero hBOne hBTwo hBThree
  have hyCube : ∀ k : Fin 4, 0 ≤ yMin k ∧ yMin k ≤ 1 := hCube yMin hyMinMem
  have hQKOne : yMin 1 - c 0 1 ≤ yMin 0 + (1 / 14 : ℝ) :=
    pair_sum_ge_one_qk_witness_diff_le hcTop hcMid hyCube (by decide)
      (polar_witness_cross_truncation hChords hPolar hwMemOne hwEqOne hyMinMem)
      ⟨hBOne.1, hBOne.2.1⟩ ⟨hBOne.2.2.1, hBOne.2.2.2.1⟩
      (fun k hkZ hkO => by
        fin_cases k
        · exact False.elim (hkZ rfl)
        · exact False.elim (hkO rfl)
        · exact hBOne.2.2.2.2.1
        · exact hBOne.2.2.2.2.2)
  have hQKTwo : yMin 2 - c 0 2 ≤ yMin 0 + (1 / 14 : ℝ) :=
    pair_sum_ge_one_qk_witness_diff_le hcTop hcMid hyCube (by decide)
      (polar_witness_cross_truncation hChords hPolar hwMemTwo hwEqTwo hyMinMem)
      ⟨hBTwo.1, hBTwo.2.1⟩ ⟨hBTwo.2.2.2.1, hBTwo.2.2.2.2.1⟩
      (fun k hkZ hkT => by
        fin_cases k
        · exact False.elim (hkZ rfl)
        · exact hBTwo.2.2.1
        · exact False.elim (hkT rfl)
        · exact hBTwo.2.2.2.2.2)
  have hQKThree : yMin 3 - c 0 3 ≤ yMin 0 + (1 / 14 : ℝ) :=
    pair_sum_ge_one_qk_witness_diff_le hcTop hcMid hyCube (by decide)
      (polar_witness_cross_truncation hChords hPolar hwMemThree hwEqThree hyMinMem)
      ⟨hBThree.1, hBThree.2.1⟩ ⟨hBThree.2.2.2.2.1, hBThree.2.2.2.2.2⟩
      (fun k hkZ hkTh => by
        fin_cases k
        · exact False.elim (hkZ rfl)
        · exact hBThree.2.2.1
        · exact hBThree.2.2.2.1
        · exact False.elim (hkTh rfl))
  have hDiffAbs : ∀ r : Fin 4, r ≠ 0 → -((25 / 48 : ℝ)) ≤ c 0 r - yMin r ∧
      c 0 r - yMin r ≤ (25 / 48 : ℝ) := by
    intro r hrZ
    have hC := abs_le.mp (hcMid 0 r hrZ)
    have hY := hyCube r
    exact ⟨by linarith only [hC.1, hY.2], by linarith only [hC.2, hY.1]⟩
  obtain ⟨hDomOneLo, hDomOneHi⟩ := abs_le.mp (huDom 1 (by decide))
  obtain ⟨hDomTwoLo, hDomTwoHi⟩ := abs_le.mp (huDom 2 (by decide))
  obtain ⟨hDomThreeLo, hDomThreeHi⟩ := abs_le.mp (huDom 3 (by decide))
  have hDOne := hDiffAbs 1 (by decide)
  have hDTwo := hDiffAbs 2 (by decide)
  have hDThree := hDiffAbs 3 (by decide)
  have hyZeroB := hyCube 0
  rw [Fin.sum_univ_four, hcTop 0] at huWidth
  rcases le_total (yMin 0) (1 / 4 : ℝ) with hySmall | hyLarge
  · have hZeroTerm : u 0 * (1 - yMin 0) ≤ u 0 := by nlinarith only [huZero, hyZeroB.1]
    have hTermOne : u 1 * (c 0 1 - yMin 1) ≤
        (25 / 48 : ℝ) * max (u 1) 0 + (9 / 28 : ℝ) * max (-u 1) 0 := by
      rcases le_total 0 (u 1) with hP | hN
      · rw [max_eq_left hP, max_eq_right (by linarith only [hP])]; nlinarith only [hP, hDOne.2]
      · rw [max_eq_right hN, max_eq_left (by linarith only [hN])]
        nlinarith only [hN, hQKOne, hySmall]
    have hTermTwo : u 2 * (c 0 2 - yMin 2) ≤
        (25 / 48 : ℝ) * max (u 2) 0 + (9 / 28 : ℝ) * max (-u 2) 0 := by
      rcases le_total 0 (u 2) with hP | hN
      · rw [max_eq_left hP, max_eq_right (by linarith only [hP])]; nlinarith only [hP, hDTwo.2]
      · rw [max_eq_right hN, max_eq_left (by linarith only [hN])]
        nlinarith only [hN, hQKTwo, hySmall]
    have hTermThree : u 3 * (c 0 3 - yMin 3) ≤
        (25 / 48 : ℝ) * max (u 3) 0 + (9 / 28 : ℝ) * max (-u 3) 0 := by
      rcases le_total 0 (u 3) with hP | hN
      · rw [max_eq_left hP, max_eq_right (by linarith only [hP])]; nlinarith only [hP, hDThree.2]
      · rw [max_eq_right hN, max_eq_left (by linarith only [hN])]
        nlinarith only [hN, hQKThree, hySmall]
    have hComb : 1 ≤ u 0 +
        (25 / 48 : ℝ) * (max (u 1) 0 + max (u 2) 0 + max (u 3) 0) +
        (9 / 28 : ℝ) * (max (-u 1) 0 + max (-u 2) 0 + max (-u 3) 0) := by
      linarith only [huWidth, hZeroTerm, hTermOne, hTermTwo, hTermThree]
    exact pair_sum_ge_one_four_var_small_contradiction huZero hDomOneLo hDomOneHi hDomTwoLo hDomTwoHi
      hDomThreeLo hDomThreeHi huCone hActiveLe hComb
  · have hZeroTerm : u 0 * (1 - yMin 0) ≤ (3 / 4 : ℝ) * u 0 := by
      nlinarith only [huZero, hyLarge]
    have hTermOne : u 1 * (c 0 1 - yMin 1) ≤
        (25 / 48 : ℝ) * (max (u 1) 0 + max (-u 1) 0) := by
      rcases le_total 0 (u 1) with hP | hN
      · rw [max_eq_left hP, max_eq_right (by linarith only [hP])]; nlinarith only [hP, hDOne.2]
      · rw [max_eq_right hN, max_eq_left (by linarith only [hN])]; nlinarith only [hN, hDOne.1]
    have hTermTwo : u 2 * (c 0 2 - yMin 2) ≤
        (25 / 48 : ℝ) * (max (u 2) 0 + max (-u 2) 0) := by
      rcases le_total 0 (u 2) with hP | hN
      · rw [max_eq_left hP, max_eq_right (by linarith only [hP])]; nlinarith only [hP, hDTwo.2]
      · rw [max_eq_right hN, max_eq_left (by linarith only [hN])]; nlinarith only [hN, hDTwo.1]
    have hTermThree : u 3 * (c 0 3 - yMin 3) ≤
        (25 / 48 : ℝ) * (max (u 3) 0 + max (-u 3) 0) := by
      rcases le_total 0 (u 3) with hP | hN
      · rw [max_eq_left hP, max_eq_right (by linarith only [hP])]; nlinarith only [hP, hDThree.2]
      · rw [max_eq_right hN, max_eq_left (by linarith only [hN])]; nlinarith only [hN, hDThree.1]
    have hComb : 1 ≤ (3 / 4 : ℝ) * u 0 +
        (25 / 48 : ℝ) * (max (u 1) 0 + max (-u 1) 0 + max (u 2) 0 + max (-u 2) 0 +
          max (u 3) 0 + max (-u 3) 0) := by
      linarith only [huWidth, hZeroTerm, hTermOne, hTermTwo, hTermThree]
    exact pair_sum_ge_one_four_var_large_contradiction huZero hDomOneLo hDomOneHi hDomTwoLo hDomTwoHi
      hDomThreeLo hDomThreeHi huCone hActiveLe hComb

/-- Reusable Case-2 bridge from refuting `HasSymmetricGroupPolarCertificate c` to
`CoveredBySmallerHomothets K 91`. -/
theorem coveredBySmallerHomothets_ninety_one_of_not_symmetricGroupPolarCertificate
    {K : Set (Fin 4 → ℝ)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hcube : ∀ x ∈ K, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    (hMaxDet : ∀ w : Fin 4 → (Fin 4 → ℝ), (∀ r, w r ∈ DiffPolar K) → |(Matrix.of w).det| ≤ 1)
    {a : Fin 4 → (Fin 4 → ℝ)} (ha : ∀ k : Fin 4, a k ∈ K ∧ a k + stdBasis k ∈ K)
    (hLower : ∀ k : Fin 4, ¬ IsExceptionalFacet K (fun _ => 1) k 0)
    {c : Fin 4 → (Fin 4 → ℝ)} {ε : Fin 4 → ℝ}
    (hcMem : ∀ j : Fin 4, c j ∈ K)
    (hcTop : ∀ j : Fin 4, c j j = 1)
    (hcRel : ∀ j : Fin 4, ∀ k : Fin 4, k ≠ j → 0 < c j k ∧ c j k < 1)
    (hcUniq : ∀ j : Fin 4, ∀ y ∈ K, y j = 1 → y = c j)
    (hεPos : ∀ j : Fin 4, 0 < ε j)
    (hεCone : ∀ j : Fin 4, ∀ y ∈ K, ε j * ‖y - c j‖ ≤ |y j - 1|)
    (hNotCert : ¬ HasSymmetricGroupPolarCertificate c) :
    CoveredBySmallerHomothets K 91 := by
  by_cases hShared : ∃ iPair : Fin 4, ∃ jPair : Fin 4, iPair ≠ jPair ∧
      ∀ w ∈ DiffPolar K, (∑ k : Fin 4, w k * (c iPair k - c jPair k)) < 1
  · obtain ⟨iPair, jPair, hnePair, hPolarLt⟩ := hShared
    exact coveredBySmallerHomothets_ninety_one_of_shared_tip
      hcomp hconv hint hcube ha hLower hcMem hcTop hcRel hcUniq hεPos hεCone hnePair hPolarLt
  · by_cases hAnyPermFree : ∃ (σ : Equiv.Perm (Fin 4)) (iFree : Fin 4) (mFree : Fin 88),
        Illuminates K (permutedQuarterDir σ c mFree) (c (σ iFree))
    · obtain ⟨σ, iFree, mFree, hPermIllum⟩ := hAnyPermFree
      exact coveredBySmallerHomothets_ninety_one_of_permuted_free_tip
        hcomp hconv hint hcube ha hLower hcMem hcTop hcRel hcUniq hεPos hεCone hPermIllum
    · push Not at hShared hAnyPermFree
      have haEq : ∀ k : Fin 4, a k = c k - stdBasis k :=
        chord_basepoint_eq_contact_sub_stdBasis hcube ha hcUniq
      have hcSubMem : ∀ k : Fin 4, c k - stdBasis k ∈ K := by
        intro k; rw [← haEq k]; exact (ha k).1
      have hCert : HasSymmetricGroupPolarCertificate c :=
        ⟨hcTop, hcRel, fun i j hij => by
          by_contra hLt
          have hNotShared : ¬ ∃ d : Fin 4 → ℝ, d ≠ 0 ∧
              Illuminates K d (c i) ∧ Illuminates K d (c j) := by
            rw [shared_tip_direction_iff_polar_lt_one hcomp hconv hint (hcMem i) (hcMem j)]
            intro hAllLt
            obtain ⟨w, hwMem, hwGe⟩ := hShared i j hij
            linarith [hAllLt w hwMem]
          exact hNotShared (shared_tip_direction_of_manhattan_lt_one hcomp hconv hint ha
            (hcMem i) (hcMem j) (not_le.mp hLt)),
        K, DiffPolar K, hcube, fun k => ⟨hcMem k, hcSubMem k⟩,
        fun w hw x hx y hy => hw x hx y hy, hMaxDet,
        fun k => stdBasis_mem_diffPolar_of_unitCube hcube k,
        fun i j hij => by
          obtain ⟨w, hwMem, hwGe⟩ := hShared i j hij
          have hwLe := (abs_le.mp (hwMem (c i) (hcMem i) (c j) (hcMem j))).2
          exact ⟨w, hwMem, le_antisymm hwLe hwGe⟩,
        fun σ i m => exists_blocking_diffPolar_of_not_illuminates hcomp hconv hint
          (hcMem (σ i)) (hAnyPermFree σ i m)⟩
      exact False.elim (hNotCert hCert)

/-- **Unconditional `H_4 ≤ 91` on the Pair-Sum-`≥ 1` Midpoint Hypercube (`≤ 1 / 48`)**:
Every Case-2 normalized maximum-determinant body `K ⊆ [0, 1]^4` whose four exceptional upper
contacts satisfy `1 ≤ c p q + c q p` and `|c p q - 1 / 2| ≤ 1 / 48` (`q ≠ p`) is covered by
`91` smaller positive homothets. -/
theorem coveredBySmallerHomothets_ninety_one_pair_sum_ge_one_near_midpoint {K : Set (Fin 4 → ℝ)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hcube : ∀ x ∈ K, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    (hMaxDet : ∀ w : Fin 4 → (Fin 4 → ℝ), (∀ r, w r ∈ DiffPolar K) → |(Matrix.of w).det| ≤ 1)
    {a : Fin 4 → (Fin 4 → ℝ)} (ha : ∀ k : Fin 4, a k ∈ K ∧ a k + stdBasis k ∈ K)
    (hLower : ∀ k : Fin 4, ¬ IsExceptionalFacet K (fun _ => 1) k 0)
    {c : Fin 4 → (Fin 4 → ℝ)} {ε : Fin 4 → ℝ}
    (hcMem : ∀ j : Fin 4, c j ∈ K)
    (hcTop : ∀ j : Fin 4, c j j = 1)
    (hcRel : ∀ j : Fin 4, ∀ k : Fin 4, k ≠ j → 0 < c j k ∧ c j k < 1)
    (hcUniq : ∀ j : Fin 4, ∀ y ∈ K, y j = 1 → y = c j)
    (hεPos : ∀ j : Fin 4, 0 < ε j)
    (hεCone : ∀ j : Fin 4, ∀ y ∈ K, ε j * ‖y - c j‖ ≤ |y j - 1|)
    (hcSum : ∀ p q : Fin 4, q ≠ p → 1 ≤ c p q + c q p)
    (hcMid : ∀ p q : Fin 4, q ≠ p → |c p q - 1 / 2| ≤ (1 / 48 : ℝ)) :
    CoveredBySmallerHomothets K 91 :=
  coveredBySmallerHomothets_ninety_one_of_not_symmetricGroupPolarCertificate
    hcomp hconv hint hcube hMaxDet ha hLower hcMem hcTop hcRel hcUniq hεPos hεCone
    (fun hSym => not_hasSubcaseTwoBPolarCertificate_pair_sum_ge_one_near_midpoint hcSum hcMid
      (hasSubcaseTwoBPolarCertificate_of_symmetricGroup hSym))

/-- **Unconditional `H_4 ≤ 91` for Skew-Symmetric Midpoint Perturbations (`≤ 1 / 48`)**:
Every Case-2 normalized maximum-determinant body `K ⊆ [0, 1]^4` whose off-diagonal contact sums
satisfy `c p q + c q p = 1` and `|c p q - 1 / 2| ≤ 1 / 48` (`q ≠ p`) is covered by `91` smaller
positive homothets. -/
theorem coveredBySmallerHomothets_ninety_one_skew_symmetric_near_midpoint {K : Set (Fin 4 → ℝ)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hcube : ∀ x ∈ K, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    (hMaxDet : ∀ w : Fin 4 → (Fin 4 → ℝ), (∀ r, w r ∈ DiffPolar K) → |(Matrix.of w).det| ≤ 1)
    {a : Fin 4 → (Fin 4 → ℝ)} (ha : ∀ k : Fin 4, a k ∈ K ∧ a k + stdBasis k ∈ K)
    (hLower : ∀ k : Fin 4, ¬ IsExceptionalFacet K (fun _ => 1) k 0)
    {c : Fin 4 → (Fin 4 → ℝ)} {ε : Fin 4 → ℝ}
    (hcMem : ∀ j : Fin 4, c j ∈ K)
    (hcTop : ∀ j : Fin 4, c j j = 1)
    (hcRel : ∀ j : Fin 4, ∀ k : Fin 4, k ≠ j → 0 < c j k ∧ c j k < 1)
    (hcUniq : ∀ j : Fin 4, ∀ y ∈ K, y j = 1 → y = c j)
    (hεPos : ∀ j : Fin 4, 0 < ε j)
    (hεCone : ∀ j : Fin 4, ∀ y ∈ K, ε j * ‖y - c j‖ ≤ |y j - 1|)
    (hcSkew : ∀ p q : Fin 4, q ≠ p → c p q + c q p = 1)
    (hcMid : ∀ p q : Fin 4, q ≠ p → |c p q - 1 / 2| ≤ (1 / 48 : ℝ)) :
    CoveredBySmallerHomothets K 91 :=
  coveredBySmallerHomothets_ninety_one_pair_sum_ge_one_near_midpoint
    hcomp hconv hint hcube hMaxDet ha hLower hcMem hcTop hcRel hcUniq hεPos hεCone
    (fun p q hqp => le_of_eq (hcSkew p q hqp).symm) hcMid

/-! ## Section 2: Global `S_4`-Permuted Orthotope Branches on the Asymmetric `3`-vs-`1` Cone -/

/-- The `3`-vs-`1` asymmetric contact matrix family `c(eps, alpha)` around `1 / 2`:
`c i i = 1`, `c i j = 1 / 2 - eps` for `i ≠ 3` (`j ≠ i`), and `c 3 j = 1 / 2 + alpha * eps` (`j ≠ 3`). -/
def IsThreeVsOneContactMatrix (c : Fin 4 → (Fin 4 → ℝ)) (eps alpha : ℝ) : Prop :=
  (∀ i : Fin 4, c i i = 1) ∧
  (∀ i j : Fin 4, i ≠ j → i ≠ 3 → c i j = 1 / 2 - eps) ∧
  (∀ j : Fin 4, j ≠ 3 → c 3 j = 1 / 2 + alpha * eps)

private def EventuallyHoldsDelta (P : ℝ → Prop) : Prop :=
  ∃ δZero : ℝ, 0 < δZero ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δZero → P δ

private lemma eventuallyHoldsDelta_and {P Q : ℝ → Prop}
    (hP : EventuallyHoldsDelta P) (hQ : EventuallyHoldsDelta Q) :
    EventuallyHoldsDelta (fun δ => P δ ∧ Q δ) := by
  obtain ⟨δP, hδP, hAtP⟩ := hP
  obtain ⟨δQ, hδQ, hAtQ⟩ := hQ
  refine ⟨min δP δQ, lt_min hδP hδQ, fun δ hPos hLe =>
    ⟨hAtP δ hPos (hLe.trans (min_le_left _ _)), hAtQ δ hPos (hLe.trans (min_le_right _ _))⟩⟩

private lemma eventuallyHoldsDelta_linear_pos {A : ℝ} (B : ℝ) (hA : 0 < A) :
    EventuallyHoldsDelta (fun δ => 0 < A + B * δ) := by
  have hDenPos : 0 < |B| + 1 := by positivity
  refine ⟨A / (2 * (|B| + 1)), div_pos hA (mul_pos two_pos hDenPos), fun δ hPos hLe => ?_⟩
  have hStep : (|B| + 1) * δ ≤ A / 2 := by
    have hMul := mul_le_mul_of_nonneg_left hLe (le_of_lt (mul_pos two_pos hDenPos))
    have hCancel : 2 * (|B| + 1) * (A / (2 * (|B| + 1))) = A :=
      mul_div_cancel₀ A (ne_of_gt (mul_pos two_pos hDenPos))
    linarith only [hMul, hCancel]
  have hAbsLe : |B| * δ ≤ A / 2 := by nlinarith only [hPos, hStep]
  have hNegLe : -(B * δ) ≤ |B| * δ := by
    calc -(B * δ) ≤ |-(B * δ)| := le_abs_self _
      _ = |B| * δ := by rw [abs_neg, abs_mul, abs_of_pos hPos]
  linarith only [hA, hAbsLe, hNegLe]

private lemma eventuallyHoldsDelta_slope_pos {A B : ℝ} (hA : A = 0) (hB : 0 < B) :
    EventuallyHoldsDelta (fun δ => 0 < A + B * δ) :=
  ⟨1, zero_lt_one, fun _ hPos _ => by dsimp; rw [hA, zero_add]; exact mul_pos hB hPos⟩

private def gammaPerturb (gOne gTwo gThree δ : ℝ) : Fin 4 → ℝ :=
  fun k =>
    if k = 0 then 3 * δ
    else if k = 1 then gOne - 5 * δ
    else if k = 2 then gTwo + δ
    else gThree + δ

private lemma threeVsOne_weightedContactSum_gammaPerturb
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha gOne gTwo gThree δ : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hSum : gOne + gTwo + gThree = 1) :
    weightedContactSum c (gammaPerturb gOne gTwo gThree δ) 0 =
      (1 / 2 - eps + gThree * (1 + alpha) * eps) + (3 * (1 / 2 + eps) + (1 + alpha) * eps) * δ ∧
    weightedContactSum c (gammaPerturb gOne gTwo gThree δ) 1 =
      (1 / 2 - eps + gOne * (1 / 2 + eps) + gThree * (1 + alpha) * eps) +
        (-5 * (1 / 2 + eps) + (1 + alpha) * eps) * δ ∧
    weightedContactSum c (gammaPerturb gOne gTwo gThree δ) 2 =
      (1 / 2 - eps + gTwo * (1 / 2 + eps) + gThree * (1 + alpha) * eps) +
        ((1 / 2 + eps) + (1 + alpha) * eps) * δ ∧
    weightedContactSum c (gammaPerturb gOne gTwo gThree δ) 3 =
      (1 / 2 - eps + gThree * (1 / 2 + eps)) + (1 / 2 + eps) * δ := by
  have hRew : gTwo = 1 - gOne - gThree := by linarith only [hSum]
  dsimp [weightedContactSum, gammaPerturb]
  simp only [Fin.sum_univ_four, Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq]
  rw [hc.1 0, hc.1 1, hc.1 2, hc.1 3,
    hc.2.1 0 1 (by decide) (by decide), hc.2.1 0 2 (by decide) (by decide),
    hc.2.1 0 3 (by decide) (by decide), hc.2.1 1 0 (by decide) (by decide),
    hc.2.1 1 2 (by decide) (by decide), hc.2.1 1 3 (by decide) (by decide),
    hc.2.1 2 0 (by decide) (by decide), hc.2.1 2 1 (by decide) (by decide),
    hc.2.1 2 3 (by decide) (by decide), hc.2.2 0 (by decide), hc.2.2 1 (by decide),
    hc.2.2 2 (by decide), hRew]
  exact ⟨by ring, by ring, by ring, by ring⟩

private lemma threeVsOne_exists_orthotope_of_lo_three_boundary
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps) (hepsHi : eps ≤ (1 / 4 : ℝ))
    (halphaLo : 0 ≤ alpha) (halphaHi : alpha ≤ 1)
    {dir : Fin 4 → ℝ} {gOne gTwo gThree η : ℝ}
    (hgOne : 0 < gOne) (hgTwo : 0 < gTwo) (hgThree : 0 < gThree)
    (hSum : gOne + gTwo + gThree = 1)
    (hEqZero : 1 + η * dir 0 = 1 / 2 - eps + gThree * (1 + alpha) * eps)
    (hLoOne : 1 / 2 - eps + gOne * (1 / 2 + eps) + gThree * (1 + alpha) * eps - gOne <
      (1 / 2 - eps) + η * dir 1)
    (hHiOne : (1 / 2 - eps) + η * dir 1 <
      1 / 2 - eps + gOne * (1 / 2 + eps) + gThree * (1 + alpha) * eps)
    (hEqTwo : (1 / 2 - eps) + η * dir 2 =
      1 / 2 - eps + gTwo * (1 / 2 + eps) + gThree * (1 + alpha) * eps)
    (hEqThree : (1 / 2 - eps) + η * dir 3 = 1 / 2 - eps + gThree * (1 / 2 + eps) - gThree) :
    ∃ γ : Fin 4 → ℝ, (∀ k : Fin 4, 0 ≤ γ k) ∧ (∑ k : Fin 4, γ k) = 1 ∧
      ∀ r : Fin 4,
        weightedContactSum c γ r - γ r < c 0 r + η * dir r ∧
        c 0 r + η * dir r < weightedContactSum c γ r := by
  have hEv : EventuallyHoldsDelta (fun δ =>
      0 < gOne + (-5) * δ ∧
      (0 < (0 : ℝ) + (3 * (1 / 2 - eps) - (1 + alpha) * eps) * δ ∧
       0 < (0 : ℝ) + (3 * (1 / 2 + eps) + (1 + alpha) * eps) * δ) ∧
      (0 < ((1 / 2 - eps + η * dir 1) -
            (1 / 2 - eps + gOne * (1 / 2 + eps) + gThree * (1 + alpha) * eps - gOne)) +
            (-5 * (1 / 2 - eps) - (1 + alpha) * eps) * δ ∧
       0 < ((1 / 2 - eps + gOne * (1 / 2 + eps) + gThree * (1 + alpha) * eps) -
            (1 / 2 - eps + η * dir 1)) +
            (-5 * (1 / 2 + eps) + (1 + alpha) * eps) * δ) ∧
      (0 < gTwo + ((1 / 2 - eps) - (1 + alpha) * eps) * δ ∧
       0 < (0 : ℝ) + ((1 / 2 + eps) + (1 + alpha) * eps) * δ) ∧
      (0 < (0 : ℝ) + (1 / 2 - eps) * δ ∧
       0 < gThree + (1 / 2 + eps) * δ)) := by
    refine eventuallyHoldsDelta_and (eventuallyHoldsDelta_linear_pos _ hgOne) ?_
    refine eventuallyHoldsDelta_and
      (eventuallyHoldsDelta_and
        (eventuallyHoldsDelta_slope_pos rfl (by nlinarith only [hepsPos, hepsHi, halphaLo, halphaHi]))
        (eventuallyHoldsDelta_slope_pos rfl (by nlinarith only [hepsPos, halphaLo]))) ?_
    refine eventuallyHoldsDelta_and
      (eventuallyHoldsDelta_and
        (eventuallyHoldsDelta_linear_pos _ (sub_pos.mpr hLoOne))
        (eventuallyHoldsDelta_linear_pos _ (sub_pos.mpr hHiOne))) ?_
    refine eventuallyHoldsDelta_and
      (eventuallyHoldsDelta_and
        (eventuallyHoldsDelta_linear_pos _ hgTwo)
        (eventuallyHoldsDelta_slope_pos rfl (by nlinarith only [hepsPos, halphaLo])))
      (eventuallyHoldsDelta_and
        (eventuallyHoldsDelta_slope_pos rfl (by linarith only [hepsHi]))
        (eventuallyHoldsDelta_linear_pos _ hgThree))
  obtain ⟨δZero, hδZero, hAt⟩ := hEv
  obtain ⟨hgOneP, ⟨hLoZ, hHiZ⟩, ⟨hLoO, hHiO⟩, ⟨hLoTw, hHiTw⟩, ⟨hLoTh, hHiTh⟩⟩ :=
    hAt δZero hδZero (le_refl _)
  refine ⟨gammaPerturb gOne gTwo gThree δZero, ?_, ?_, ?_⟩
  · intro k; fin_cases k <;> dsimp [gammaPerturb] <;> linarith
  · dsimp [gammaPerturb]; simp only [Fin.sum_univ_four, Fin.isValue, ↓reduceIte,
      one_ne_zero, Fin.reduceEq]
    linarith only [hSum]
  · obtain ⟨wZ, wO, wTw, wTh⟩ := threeVsOne_weightedContactSum_gammaPerturb hc (δ := δZero) hSum
    intro r; fin_cases r
    · dsimp [gammaPerturb] at wZ ⊢; rw [wZ, hc.1 0]
      exact ⟨by linarith only [hEqZero, hLoZ], by linarith only [hEqZero, hHiZ]⟩
    · dsimp [gammaPerturb] at wO ⊢; rw [wO, hc.2.1 0 1 (by decide) (by decide)]
      exact ⟨by linarith only [hLoO], by linarith only [hHiO]⟩
    · dsimp [gammaPerturb] at wTw ⊢; rw [wTw, hc.2.1 0 2 (by decide) (by decide)]
      exact ⟨by linarith only [hEqTwo, hLoTw], by linarith only [hEqTwo, hHiTw]⟩
    · dsimp [gammaPerturb] at wTh ⊢; rw [wTh, hc.2.1 0 3 (by decide) (by decide)]
      exact ⟨by linarith only [hEqThree, hLoTh], by linarith only [hEqThree, hHiTh]⟩

private lemma threeVsOne_exists_orthotope_of_hi_three_boundary
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps) (hepsHi : eps ≤ (1 / 4 : ℝ))
    (halphaLo : 0 ≤ alpha) (halphaHi : alpha ≤ 1)
    {dir : Fin 4 → ℝ} {gOne gTwo gThree η : ℝ}
    (hgOne : 0 < gOne) (hgTwo : 0 < gTwo) (hgThree : 0 < gThree)
    (hSum : gOne + gTwo + gThree = 1)
    (hEqZero : 1 + η * dir 0 = 1 / 2 - eps + gThree * (1 + alpha) * eps)
    (hLoOne : 1 / 2 - eps + gOne * (1 / 2 + eps) + gThree * (1 + alpha) * eps - gOne <
      (1 / 2 - eps) + η * dir 1)
    (hHiOne : (1 / 2 - eps) + η * dir 1 <
      1 / 2 - eps + gOne * (1 / 2 + eps) + gThree * (1 + alpha) * eps)
    (hEqTwo : (1 / 2 - eps) + η * dir 2 =
      1 / 2 - eps + gTwo * (1 / 2 + eps) + gThree * (1 + alpha) * eps)
    (hEqThree : (1 / 2 - eps) + η * dir 3 = 1 / 2 - eps + gThree * (1 / 2 + eps)) :
    ∃ γ : Fin 4 → ℝ, (∀ k : Fin 4, 0 ≤ γ k) ∧ (∑ k : Fin 4, γ k) = 1 ∧
      ∀ r : Fin 4,
        weightedContactSum c γ r - γ r < c 0 r + η * dir r ∧
        c 0 r + η * dir r < weightedContactSum c γ r := by
  have hEv : EventuallyHoldsDelta (fun δ =>
      0 < gOne + (-5) * δ ∧
      (0 < (0 : ℝ) + (3 * (1 / 2 - eps) - (1 + alpha) * eps) * δ ∧
       0 < (0 : ℝ) + (3 * (1 / 2 + eps) + (1 + alpha) * eps) * δ) ∧
      (0 < ((1 / 2 - eps + η * dir 1) -
            (1 / 2 - eps + gOne * (1 / 2 + eps) + gThree * (1 + alpha) * eps - gOne)) +
            (-5 * (1 / 2 - eps) - (1 + alpha) * eps) * δ ∧
       0 < ((1 / 2 - eps + gOne * (1 / 2 + eps) + gThree * (1 + alpha) * eps) -
            (1 / 2 - eps + η * dir 1)) +
            (-5 * (1 / 2 + eps) + (1 + alpha) * eps) * δ) ∧
      (0 < gTwo + ((1 / 2 - eps) - (1 + alpha) * eps) * δ ∧
       0 < (0 : ℝ) + ((1 / 2 + eps) + (1 + alpha) * eps) * δ) ∧
      (0 < gThree + (1 / 2 - eps) * δ ∧
       0 < (0 : ℝ) + (1 / 2 + eps) * δ)) := by
    refine eventuallyHoldsDelta_and (eventuallyHoldsDelta_linear_pos _ hgOne) ?_
    refine eventuallyHoldsDelta_and
      (eventuallyHoldsDelta_and
        (eventuallyHoldsDelta_slope_pos rfl (by nlinarith only [hepsPos, hepsHi, halphaLo, halphaHi]))
        (eventuallyHoldsDelta_slope_pos rfl (by nlinarith only [hepsPos, halphaLo]))) ?_
    refine eventuallyHoldsDelta_and
      (eventuallyHoldsDelta_and
        (eventuallyHoldsDelta_linear_pos _ (sub_pos.mpr hLoOne))
        (eventuallyHoldsDelta_linear_pos _ (sub_pos.mpr hHiOne))) ?_
    refine eventuallyHoldsDelta_and
      (eventuallyHoldsDelta_and
        (eventuallyHoldsDelta_linear_pos _ hgTwo)
        (eventuallyHoldsDelta_slope_pos rfl (by nlinarith only [hepsPos, halphaLo])))
      (eventuallyHoldsDelta_and
        (eventuallyHoldsDelta_linear_pos _ hgThree)
        (eventuallyHoldsDelta_slope_pos rfl (by linarith only [hepsPos])))
  obtain ⟨δZero, hδZero, hAt⟩ := hEv
  obtain ⟨hgOneP, ⟨hLoZ, hHiZ⟩, ⟨hLoO, hHiO⟩, ⟨hLoTw, hHiTw⟩, ⟨hLoTh, hHiTh⟩⟩ :=
    hAt δZero hδZero (le_refl _)
  refine ⟨gammaPerturb gOne gTwo gThree δZero, ?_, ?_, ?_⟩
  · intro k; fin_cases k <;> dsimp [gammaPerturb] <;> linarith
  · dsimp [gammaPerturb]; simp only [Fin.sum_univ_four, Fin.isValue, ↓reduceIte,
      one_ne_zero, Fin.reduceEq]
    linarith only [hSum]
  · obtain ⟨wZ, wO, wTw, wTh⟩ := threeVsOne_weightedContactSum_gammaPerturb hc (δ := δZero) hSum
    intro r; fin_cases r
    · dsimp [gammaPerturb] at wZ ⊢; rw [wZ, hc.1 0]
      exact ⟨by linarith only [hEqZero, hLoZ], by linarith only [hEqZero, hHiZ]⟩
    · dsimp [gammaPerturb] at wO ⊢; rw [wO, hc.2.1 0 1 (by decide) (by decide)]
      exact ⟨by linarith only [hLoO], by linarith only [hHiO]⟩
    · dsimp [gammaPerturb] at wTw ⊢; rw [wTw, hc.2.1 0 2 (by decide) (by decide)]
      exact ⟨by linarith only [hEqTwo, hLoTw], by linarith only [hEqTwo, hHiTw]⟩
    · dsimp [gammaPerturb] at wTh ⊢; rw [wTh, hc.2.1 0 3 (by decide) (by decide)]
      exact ⟨by linarith only [hEqThree, hLoTh], by linarith only [hEqThree, hHiTh]⟩

/-- Quarter-grid box `.diagFace 1 false true`: `[1, 1] × [1/4, 3/4] × [0, 0] × [1/4, 3/4]`. -/
def diagFaceSourceZeroBoxIndex : Fin 88 :=
  indexToFin88 (.diagFace 1 false true)

/-- Quarter-grid box `.adjFace 1 false false true`: `[1, 1] × [1/4, 3/4] × [0, 1/2] × [0, 0]`. -/
def adjFaceSourceZeroBoxIndex : Fin 88 :=
  indexToFin88 (.adjFace 1 false false true)

theorem threeVsOne_contactQuarterDir_diagFaceSourceZero {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha) :
    contactQuarterDir c diagFaceSourceZeroBoxIndex 0 = -(1 + (1 - alpha) * eps) / 2 ∧
    contactQuarterDir c diagFaceSourceZeroBoxIndex 1 = alpha * eps / 2 ∧
    contactQuarterDir c diagFaceSourceZeroBoxIndex 2 = (1 - (1 - alpha) * eps) / 2 ∧
    contactQuarterDir c diagFaceSourceZeroBoxIndex 3 = -eps / 2 := by
  dsimp [contactQuarterDir, diagFaceSourceZeroBoxIndex, symmetricQuarterBox]
  rw [fin88ToIndex_indexToFin88]
  simp only [Fin.sum_univ_four, Fin.isValue, QBox.width, QBox.center,
    quarterBox, cyclicOffset, endPtSeg, stdBasis]
  norm_num
  rw [hc.1 1, hc.1 3, hc.2.1 1 0 (by decide) (by decide), hc.2.1 1 2 (by decide) (by decide),
    hc.2.1 1 3 (by decide) (by decide), hc.2.2 0 (by decide), hc.2.2 1 (by decide),
    hc.2.2 2 (by decide)]
  exact ⟨by ring, by ring, by ring, by ring⟩

theorem threeVsOne_contactQuarterDir_adjFaceSourceZero {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha) :
    contactQuarterDir c adjFaceSourceZeroBoxIndex 0 = -(1 / 2 + eps) ∧
    contactQuarterDir c adjFaceSourceZeroBoxIndex 1 = -eps / 2 ∧
    contactQuarterDir c adjFaceSourceZeroBoxIndex 2 = 1 / 4 - eps / 2 ∧
    contactQuarterDir c adjFaceSourceZeroBoxIndex 3 = 1 / 2 - eps := by
  dsimp [contactQuarterDir, adjFaceSourceZeroBoxIndex, symmetricQuarterBox]
  rw [fin88ToIndex_indexToFin88]
  simp only [Fin.sum_univ_four, Fin.isValue, QBox.width, QBox.center,
    quarterBox, cyclicOffset, halfSeg, endPtSeg, stdBasis]
  norm_num
  rw [hc.1 1, hc.1 2, hc.2.1 1 0 (by decide) (by decide), hc.2.1 1 2 (by decide) (by decide),
    hc.2.1 1 3 (by decide) (by decide), hc.2.1 2 0 (by decide) (by decide),
    hc.2.1 2 1 (by decide) (by decide), hc.2.1 2 3 (by decide) (by decide)]
  exact ⟨by ring, by ring, by ring, by ring⟩

theorem threeVsOne_permutedQuarterDir_adjFaceSwapTwoThree {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha) :
    permutedQuarterDir (Equiv.swap (2 : Fin 4) 3) c adjFaceSourceZeroBoxIndex 0 =
      -(1 + (1 - alpha) * eps) / 2 ∧
    permutedQuarterDir (Equiv.swap (2 : Fin 4) 3) c adjFaceSourceZeroBoxIndex 1 =
      alpha * eps / 2 ∧
    permutedQuarterDir (Equiv.swap (2 : Fin 4) 3) c adjFaceSourceZeroBoxIndex 2 =
      (1 - (1 - alpha) * eps) / 2 ∧
    permutedQuarterDir (Equiv.swap (2 : Fin 4) 3) c adjFaceSourceZeroBoxIndex 3 =
      1 / 4 - eps / 2 := by
  dsimp [permutedQuarterDir]
  simp only [coordPermLinearEquiv_symm_apply, Equiv.symm_swap]
  have hZ : Equiv.swap (2 : Fin 4) 3 0 = 0 := by decide
  have hO : Equiv.swap (2 : Fin 4) 3 1 = 1 := by decide
  have hTw : Equiv.swap (2 : Fin 4) 3 2 = 3 := by decide
  have hTh : Equiv.swap (2 : Fin 4) 3 3 = 2 := by decide
  rw [hZ, hO, hTw, hTh]
  dsimp [contactQuarterDir, permutedContactMatrix, adjFaceSourceZeroBoxIndex, symmetricQuarterBox]
  rw [fin88ToIndex_indexToFin88]
  simp only [Fin.sum_univ_four, Fin.isValue, QBox.width, QBox.center,
    quarterBox, cyclicOffset, halfSeg, endPtSeg, stdBasis]
  norm_num
  rw [hZ, hO, hc.1 1, hc.1 3, hc.2.1 1 0 (by decide) (by decide),
    hc.2.1 1 2 (by decide) (by decide), hc.2.1 1 3 (by decide) (by decide),
    hc.2.2 0 (by decide), hc.2.2 1 (by decide), hc.2.2 2 (by decide)]
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- **Unconditional `H_4 ≤ 91` on the `3`-vs-`1` Central Diagonal-Face Branch**:
Covers every `3`-vs-`1` Case-2 body with `0 < eps < 1 / 6`, `0 ≤ alpha ≤ 1`, and
`alpha * (3 - 12 * eps) < 1` (in particular, all `0 ≤ alpha < 1 / 3` across `(0, 1 / 6)`, and up to
`alpha < 2 / 3` at `eps = 1 / 8`). -/
theorem coveredBySmallerHomothets_ninety_one_of_threeVsOne_diagFace_branch {K : Set (Fin 4 → ℝ)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hcube : ∀ x ∈ K, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    {a : Fin 4 → (Fin 4 → ℝ)} (ha : ∀ k : Fin 4, a k ∈ K ∧ a k + stdBasis k ∈ K)
    (hLower : ∀ k : Fin 4, ¬ IsExceptionalFacet K (fun _ => 1) k 0)
    {c : Fin 4 → (Fin 4 → ℝ)} {ε : Fin 4 → ℝ} {eps alpha : ℝ}
    (hcMem : ∀ j : Fin 4, c j ∈ K)
    (hcRel : ∀ j : Fin 4, ∀ k : Fin 4, k ≠ j → 0 < c j k ∧ c j k < 1)
    (hcUniq : ∀ j : Fin 4, ∀ y ∈ K, y j = 1 → y = c j)
    (hεPos : ∀ j : Fin 4, 0 < ε j)
    (hεCone : ∀ j : Fin 4, ∀ y ∈ K, ε j * ‖y - c j‖ ≤ |y j - 1|)
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps) (hepsHi : eps < (1 / 6 : ℝ))
    (halphaLo : 0 ≤ alpha) (halphaHi : alpha ≤ 1)
    (hCurve : alpha * (3 - 12 * eps) < 1) :
    CoveredBySmallerHomothets K 91 := by
  let D : ℝ := 1 - eps - alpha * eps + 4 * alpha * eps ^ 2
  have hDPos : 0 < D := by dsimp [D]; nlinarith only [hepsPos, hepsHi, halphaLo, halphaHi]
  have hDNe : D ≠ 0 := ne_of_gt hDPos
  let gOne : ℝ := eps * (1 - 2 * eps - 2 * alpha + 8 * alpha * eps) / D
  let gTwo : ℝ := (1 - 3 * eps + alpha * eps - 4 * alpha * eps ^ 2) / D
  let gThree : ℝ := eps * (1 + 2 * eps) / D
  let η : ℝ := (1 - 2 * eps) * (1 + 2 * eps) / D
  have hgOne : 0 < gOne := div_pos (by nlinarith only [hepsPos, hepsHi, hCurve]) hDPos
  have hgTwo : 0 < gTwo := div_pos (by nlinarith only [hepsPos, hepsHi, halphaLo, halphaHi]) hDPos
  have hgThree : 0 < gThree := div_pos (by nlinarith only [hepsPos]) hDPos
  have hηPos : 0 < η := div_pos (by nlinarith only [hepsPos, hepsHi]) hDPos
  obtain ⟨dZ, dO, dTw, dTh⟩ := threeVsOne_contactQuarterDir_diagFaceSourceZero hc
  have hSum : gOne + gTwo + gThree = 1 := by
    dsimp [gOne, gTwo, gThree]; field_simp [hDNe]; dsimp [D]; ring
  have hEqZero : 1 + η * contactQuarterDir c diagFaceSourceZeroBoxIndex 0 =
      1 / 2 - eps + gThree * (1 + alpha) * eps := by
    rw [dZ]; dsimp [η, gThree]; field_simp [hDNe]; dsimp [D]; ring
  have hEqTwo : (1 / 2 - eps) + η * contactQuarterDir c diagFaceSourceZeroBoxIndex 2 =
      1 / 2 - eps + gTwo * (1 / 2 + eps) + gThree * (1 + alpha) * eps := by
    rw [dTw]; dsimp [η, gTwo, gThree]; field_simp [hDNe]; dsimp [D]; ring
  have hEqThree : (1 / 2 - eps) + η * contactQuarterDir c diagFaceSourceZeroBoxIndex 3 =
      1 / 2 - eps + gThree * (1 / 2 + eps) - gThree := by
    rw [dTh]; dsimp [η, gThree]; field_simp [hDNe]; dsimp [D]; ring
  have hLoOne : 1 / 2 - eps + gOne * (1 / 2 + eps) + gThree * (1 + alpha) * eps - gOne <
      (1 / 2 - eps) + η * contactQuarterDir c diagFaceSourceZeroBoxIndex 1 := by
    rw [dO]
    have hId : (1 / 2 - eps + η * (alpha * eps / 2)) -
        (1 / 2 - eps + gOne * (1 / 2 + eps) + gThree * (1 + alpha) * eps - gOne) =
        eps * (1 - 6 * eps) * (1 - alpha + 4 * alpha * eps) / (2 * D) := by
      dsimp [η, gOne, gThree]; field_simp [hDNe]; dsimp [D]; ring
    have hInnerPos : 0 < 1 - alpha + 4 * alpha * eps := by
      by_cases hLtOne : alpha < 1
      · have hAE : 0 ≤ alpha * eps := mul_nonneg halphaLo (le_of_lt hepsPos)
        linarith only [hLtOne, hAE]
      · have hEqOne : alpha = 1 := le_antisymm halphaHi (not_lt.mp hLtOne)
        rw [hEqOne]; linarith only [hepsPos]
    have hFac : 0 < eps * (1 - 6 * eps) * (1 - alpha + 4 * alpha * eps) :=
      mul_pos (mul_pos hepsPos (by linarith only [hepsHi])) hInnerPos
    have hPos : 0 < eps * (1 - 6 * eps) * (1 - alpha + 4 * alpha * eps) / (2 * D) :=
      div_pos hFac (mul_pos two_pos hDPos)
    linarith only [hId, hPos]
  have hHiOne : (1 / 2 - eps) + η * contactQuarterDir c diagFaceSourceZeroBoxIndex 1 <
      1 / 2 - eps + gOne * (1 / 2 + eps) + gThree * (1 + alpha) * eps := by
    rw [dO]
    have hId : (1 / 2 - eps + gOne * (1 / 2 + eps) + gThree * (1 + alpha) * eps) -
        (1 / 2 - eps + η * (alpha * eps / 2)) =
        eps * (1 + 2 * eps) * (1 - alpha * (3 - 12 * eps)) / (2 * D) := by
      dsimp [η, gOne, gThree]; field_simp [hDNe]; dsimp [D]; ring
    have hFac : 0 < eps * (1 + 2 * eps) * (1 - alpha * (3 - 12 * eps)) :=
      mul_pos (mul_pos hepsPos (by linarith only [hepsPos])) (by linarith only [hCurve])
    have hPos : 0 < eps * (1 + 2 * eps) * (1 - alpha * (3 - 12 * eps)) / (2 * D) :=
      div_pos hFac (mul_pos two_pos hDPos)
    linarith only [hId, hPos]
  obtain ⟨γ, hγNonneg, hγSum, hOpen⟩ := threeVsOne_exists_orthotope_of_lo_three_boundary
    hc hepsPos (by linarith only [hepsHi]) halphaLo halphaHi hgOne hgTwo hgThree
    hSum hEqZero hLoOne hHiOne hEqTwo hEqThree
  have haEq : ∀ k : Fin 4, a k = c k - stdBasis k :=
    chord_basepoint_eq_contact_sub_stdBasis hcube ha hcUniq
  have hcSubMem : ∀ k : Fin 4, c k - stdBasis k ∈ K := by
    intro k; rw [← haEq k]; exact (ha k).1
  have hIllum : Illuminates K (nominalQuarterBoxDir a diagFaceSourceZeroBoxIndex) (c 0) := by
    rw [nominalQuarterBoxDir_eq_contactQuarterDir haEq]
    exact ⟨η, hηPos, chordHull_orthotope_mem_interior hconv hcMem hcSubMem hγNonneg hγSum hOpen⟩
  exact coveredBySmallerHomothets_ninety_one_of_free_tip
    hcomp hconv hint hcube ha hLower hcMem hc.1 hcRel hcUniq hεPos hεCone hIllum

/-- **Unconditional `H_4 ≤ 91` on the `3`-vs-`1` Mid-`eps` Adjacent-Face Branch**:
Covers every `3`-vs-`1` Case-2 body with `1 / 8 < eps < 1 / 6` and `2 / 3 ≤ alpha ≤ 1`. -/
theorem coveredBySmallerHomothets_ninety_one_of_threeVsOne_mid_adjFace_branch {K : Set (Fin 4 → ℝ)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hcube : ∀ x ∈ K, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    {a : Fin 4 → (Fin 4 → ℝ)} (ha : ∀ k : Fin 4, a k ∈ K ∧ a k + stdBasis k ∈ K)
    (hLower : ∀ k : Fin 4, ¬ IsExceptionalFacet K (fun _ => 1) k 0)
    {c : Fin 4 → (Fin 4 → ℝ)} {ε : Fin 4 → ℝ} {eps alpha : ℝ}
    (hcMem : ∀ j : Fin 4, c j ∈ K)
    (hcRel : ∀ j : Fin 4, ∀ k : Fin 4, k ≠ j → 0 < c j k ∧ c j k < 1)
    (hcUniq : ∀ j : Fin 4, ∀ y ∈ K, y j = 1 → y = c j)
    (hεPos : ∀ j : Fin 4, 0 < ε j)
    (hεCone : ∀ j : Fin 4, ∀ y ∈ K, ε j * ‖y - c j‖ ≤ |y j - 1|)
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsLo : (1 / 8 : ℝ) < eps) (hepsHi : eps < (1 / 6 : ℝ))
    (halphaLo : (2 / 3 : ℝ) ≤ alpha) (halphaHi : alpha ≤ 1) :
    CoveredBySmallerHomothets K 91 := by
  let D : ℝ := 1 + 6 * eps + 2 * alpha * eps - 4 * alpha * eps ^ 2
  have hDPos : 0 < D := by dsimp [D]; nlinarith only [hepsLo, hepsHi, halphaLo, halphaHi]
  have hDNe : D ≠ 0 := ne_of_gt hDPos
  let gOne : ℝ := (16 * eps + 4 * eps ^ 2 + 8 * alpha * eps - 16 * alpha * eps ^ 2 - 1) / (2 * D)
  let gTwo : ℝ := (1 - 2 * eps) * (1 - 2 * eps - 4 * alpha * eps) / (2 * D)
  let gThree : ℝ := (1 - 2 * eps) * (1 + 2 * eps) / D
  let η : ℝ := (1 + 2 * eps) ^ 2 / D
  have hgOne : 0 < gOne :=
    div_pos (by nlinarith only [hepsLo, hepsHi, halphaLo, halphaHi]) (mul_pos two_pos hDPos)
  have hgTwo : 0 < gTwo :=
    div_pos (mul_pos (by linarith only [hepsHi])
      (by nlinarith only [hepsLo, hepsHi, halphaLo, halphaHi])) (mul_pos two_pos hDPos)
  have hgThree : 0 < gThree := div_pos (by nlinarith only [hepsLo, hepsHi]) hDPos
  have hηPos : 0 < η := div_pos (by positivity) hDPos
  obtain ⟨dZ, dO, dTw, dTh⟩ := threeVsOne_contactQuarterDir_adjFaceSourceZero hc
  have hSum : gOne + gTwo + gThree = 1 := by
    dsimp [gOne, gTwo, gThree]; field_simp [hDNe]; dsimp [D]; ring
  have hEqZero : 1 + η * contactQuarterDir c adjFaceSourceZeroBoxIndex 0 =
      1 / 2 - eps + gThree * (1 + alpha) * eps := by
    rw [dZ]; dsimp [η, gThree]; field_simp [hDNe]; dsimp [D]; ring
  have hEqTwo : (1 / 2 - eps) + η * contactQuarterDir c adjFaceSourceZeroBoxIndex 2 =
      1 / 2 - eps + gTwo * (1 / 2 + eps) + gThree * (1 + alpha) * eps := by
    rw [dTw]; dsimp [η, gTwo, gThree]; field_simp [hDNe]; dsimp [D]; ring
  have hEqThree : (1 / 2 - eps) + η * contactQuarterDir c adjFaceSourceZeroBoxIndex 3 =
      1 / 2 - eps + gThree * (1 / 2 + eps) := by
    rw [dTh]; dsimp [η, gThree]; field_simp [hDNe]
  have hLoOne : 1 / 2 - eps + gOne * (1 / 2 + eps) + gThree * (1 + alpha) * eps - gOne <
      (1 / 2 - eps) + η * contactQuarterDir c adjFaceSourceZeroBoxIndex 1 := by
    rw [dO]
    have hId : (1 / 2 - eps + η * (-eps / 2)) -
        (1 / 2 - eps + gOne * (1 / 2 + eps) + gThree * (1 + alpha) * eps - gOne) =
        (1 - 6 * eps) * (6 * eps + 4 * alpha * eps - 8 * alpha * eps ^ 2 - 1) / (4 * D) := by
      dsimp [η, gOne, gThree]; field_simp [hDNe]; dsimp [D]; ring
    have hAlphaGe : (8 / 3 : ℝ) * eps * (1 - 2 * eps) ≤ 4 * alpha * eps * (1 - 2 * eps) := by
      have hEP : 0 ≤ eps * (1 - 2 * eps) :=
        mul_nonneg (by linarith only [hepsLo]) (by linarith only [hepsHi])
      nlinarith only [halphaLo, hEP]
    have hQuad : 0 < (8 * eps - 1) * (3 - 2 * eps) :=
      mul_pos (by linarith only [hepsLo]) (by linarith only [hepsHi])
    have hFac : 0 < (1 - 6 * eps) * (6 * eps + 4 * alpha * eps - 8 * alpha * eps ^ 2 - 1) :=
      mul_pos (by linarith only [hepsHi]) (by nlinarith only [hAlphaGe, hQuad])
    have hPos : 0 < (1 - 6 * eps) * (6 * eps + 4 * alpha * eps - 8 * alpha * eps ^ 2 - 1) / (4 * D) :=
      div_pos hFac (by positivity)
    linarith only [hId, hPos]
  have hHiOne : (1 / 2 - eps) + η * contactQuarterDir c adjFaceSourceZeroBoxIndex 1 <
      1 / 2 - eps + gOne * (1 / 2 + eps) + gThree * (1 + alpha) * eps := by
    rw [dO]
    have hId : (1 / 2 - eps + gOne * (1 / 2 + eps) + gThree * (1 + alpha) * eps) -
        (1 / 2 - eps + η * (-eps / 2)) =
        (1 + 2 * eps) * (22 * eps + 12 * alpha * eps - 24 * alpha * eps ^ 2 - 1) / (4 * D) := by
      dsimp [η, gOne, gThree]; field_simp [hDNe]; dsimp [D]; ring
    have hAlphaTerm : 0 ≤ 12 * alpha * eps * (1 - 2 * eps) :=
      mul_nonneg (mul_nonneg (by linarith only [halphaLo]) (by linarith only [hepsLo]))
        (by linarith only [hepsHi])
    have hFac : 0 < (1 + 2 * eps) * (22 * eps + 12 * alpha * eps - 24 * alpha * eps ^ 2 - 1) :=
      mul_pos (by linarith only [hepsLo]) (by nlinarith only [hepsLo, hAlphaTerm])
    have hPos : 0 < (1 + 2 * eps) * (22 * eps + 12 * alpha * eps - 24 * alpha * eps ^ 2 - 1) / (4 * D) :=
      div_pos hFac (by positivity)
    linarith only [hId, hPos]
  obtain ⟨γ, hγNonneg, hγSum, hOpen⟩ := threeVsOne_exists_orthotope_of_hi_three_boundary
    hc (by linarith only [hepsLo]) (by linarith only [hepsHi])
    (by linarith only [halphaLo]) halphaHi hgOne hgTwo hgThree
    hSum hEqZero hLoOne hHiOne hEqTwo hEqThree
  have haEq : ∀ k : Fin 4, a k = c k - stdBasis k :=
    chord_basepoint_eq_contact_sub_stdBasis hcube ha hcUniq
  have hcSubMem : ∀ k : Fin 4, c k - stdBasis k ∈ K := by
    intro k; rw [← haEq k]; exact (ha k).1
  have hIllum : Illuminates K (nominalQuarterBoxDir a adjFaceSourceZeroBoxIndex) (c 0) := by
    rw [nominalQuarterBoxDir_eq_contactQuarterDir haEq]
    exact ⟨η, hηPos, chordHull_orthotope_mem_interior hconv hcMem hcSubMem hγNonneg hγSum hOpen⟩
  exact coveredBySmallerHomothets_ninety_one_of_free_tip
    hcomp hconv hint hcube ha hLower hcMem hc.1 hcRel hcUniq hεPos hεCone hIllum

/-- **Unconditional `H_4 ≤ 91` on the `3`-vs-`1` Upper-`eps` Permuted Adjacent-Face Branch**:
Covers **every** `3`-vs-`1` Case-2 body with `1 / 6 < eps < 1 / 4` and `0 ≤ alpha ≤ 1`. -/
theorem coveredBySmallerHomothets_ninety_one_of_threeVsOne_upper_adjFace_branch {K : Set (Fin 4 → ℝ)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hcube : ∀ x ∈ K, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    {a : Fin 4 → (Fin 4 → ℝ)} (ha : ∀ k : Fin 4, a k ∈ K ∧ a k + stdBasis k ∈ K)
    (hLower : ∀ k : Fin 4, ¬ IsExceptionalFacet K (fun _ => 1) k 0)
    {c : Fin 4 → (Fin 4 → ℝ)} {ε : Fin 4 → ℝ} {eps alpha : ℝ}
    (hcMem : ∀ j : Fin 4, c j ∈ K)
    (hcRel : ∀ j : Fin 4, ∀ k : Fin 4, k ≠ j → 0 < c j k ∧ c j k < 1)
    (hcUniq : ∀ j : Fin 4, ∀ y ∈ K, y j = 1 → y = c j)
    (hεPos : ∀ j : Fin 4, 0 < ε j)
    (hεCone : ∀ j : Fin 4, ∀ y ∈ K, ε j * ‖y - c j‖ ≤ |y j - 1|)
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsLo : (1 / 6 : ℝ) < eps) (hepsHi : eps < (1 / 4 : ℝ))
    (halphaLo : 0 ≤ alpha) (halphaHi : alpha ≤ 1) :
    CoveredBySmallerHomothets K 91 := by
  let D : ℝ := 1 + 4 * eps - 4 * alpha * eps ^ 2
  have hDPos : 0 < D := by dsimp [D]; nlinarith only [hepsLo, hepsHi, halphaLo, halphaHi]
  have hDNe : D ≠ 0 := ne_of_gt hDPos
  let gOne : ℝ := (8 * eps + 4 * eps ^ 2 - 16 * alpha * eps ^ 2 - 1) / (2 * D)
  let gTwo : ℝ := (1 + 4 * alpha * eps ^ 2) / D
  let gThree : ℝ := (1 - 2 * eps) * (1 + 2 * eps) / (2 * D)
  let η : ℝ := (1 + 2 * eps) ^ 2 / D
  have hgOne : 0 < gOne := by
    refine div_pos ?_ (mul_pos two_pos hDPos)
    have hFactor : (6 * eps - 1) * (1 - 2 * eps) > 0 :=
      mul_pos (by linarith only [hepsLo]) (by linarith only [hepsHi])
    nlinarith only [hFactor, halphaHi, hepsLo]
  have hgTwo : 0 < gTwo := div_pos (by nlinarith only [halphaLo]) hDPos
  have hgThree : 0 < gThree :=
    div_pos (mul_pos (by linarith only [hepsHi]) (by linarith only [hepsLo])) (mul_pos two_pos hDPos)
  have hηPos : 0 < η := div_pos (by positivity) hDPos
  let σ : Equiv.Perm (Fin 4) := Equiv.swap (2 : Fin 4) 3
  obtain ⟨dZ, dO, dTw, dTh⟩ := threeVsOne_permutedQuarterDir_adjFaceSwapTwoThree hc
  have hSum : gOne + gTwo + gThree = 1 := by
    dsimp [gOne, gTwo, gThree]; field_simp [hDNe]; dsimp [D]; ring
  have hEqZero : 1 + η * permutedQuarterDir σ c adjFaceSourceZeroBoxIndex 0 =
      1 / 2 - eps + gThree * (1 + alpha) * eps := by
    rw [dZ]; dsimp [η, gThree]; field_simp [hDNe]; dsimp [D]; ring
  have hEqTwo : (1 / 2 - eps) + η * permutedQuarterDir σ c adjFaceSourceZeroBoxIndex 2 =
      1 / 2 - eps + gTwo * (1 / 2 + eps) + gThree * (1 + alpha) * eps := by
    rw [dTw]; dsimp [η, gTwo, gThree]; field_simp [hDNe]; dsimp [D]; ring
  have hEqThree : (1 / 2 - eps) + η * permutedQuarterDir σ c adjFaceSourceZeroBoxIndex 3 =
      1 / 2 - eps + gThree * (1 / 2 + eps) := by
    rw [dTh]; dsimp [η, gThree]; field_simp [hDNe]; dsimp [D]; ring
  have hLoOne : 1 / 2 - eps + gOne * (1 / 2 + eps) + gThree * (1 + alpha) * eps - gOne <
      (1 / 2 - eps) + η * permutedQuarterDir σ c adjFaceSourceZeroBoxIndex 1 := by
    rw [dO]
    have hId : (1 / 2 - eps + η * (alpha * eps / 2)) -
        (1 / 2 - eps + gOne * (1 / 2 + eps) + gThree * (1 + alpha) * eps - gOne) =
        (6 * eps - 1) * (1 - 2 * eps + 8 * alpha * eps ^ 2) / (4 * D) := by
      dsimp [η, gOne, gThree]; field_simp [hDNe]; dsimp [D]; ring
    have hFac : 0 < (6 * eps - 1) * (1 - 2 * eps + 8 * alpha * eps ^ 2) :=
      mul_pos (by linarith only [hepsLo]) (by nlinarith only [hepsHi, halphaLo])
    have hPos : 0 < (6 * eps - 1) * (1 - 2 * eps + 8 * alpha * eps ^ 2) / (4 * D) :=
      div_pos hFac (by positivity)
    linarith only [hId, hPos]
  have hHiOne : (1 / 2 - eps) + η * permutedQuarterDir σ c adjFaceSourceZeroBoxIndex 1 <
      1 / 2 - eps + gOne * (1 / 2 + eps) + gThree * (1 + alpha) * eps := by
    rw [dO]
    have hId : (1 / 2 - eps + gOne * (1 / 2 + eps) + gThree * (1 + alpha) * eps) -
        (1 / 2 - eps + η * (alpha * eps / 2)) =
        (1 + 2 * eps) * (10 * eps - 24 * alpha * eps ^ 2 - 1) / (4 * D) := by
      dsimp [η, gOne, gThree]; field_simp [hDNe]; dsimp [D]; ring
    have hQ : 0 < (6 * eps - 1) * (1 - 4 * eps) :=
      mul_pos (by linarith only [hepsLo]) (by linarith only [hepsHi])
    have hFac : 0 < (1 + 2 * eps) * (10 * eps - 24 * alpha * eps ^ 2 - 1) :=
      mul_pos (by linarith only [hepsLo]) (by nlinarith only [hQ, halphaHi, hepsLo])
    have hPos : 0 < (1 + 2 * eps) * (10 * eps - 24 * alpha * eps ^ 2 - 1) / (4 * D) :=
      div_pos hFac (by positivity)
    linarith only [hId, hPos]
  obtain ⟨γ, hγNonneg, hγSum, hOpen⟩ := threeVsOne_exists_orthotope_of_hi_three_boundary
    hc (by linarith only [hepsLo]) (le_of_lt hepsHi) halphaLo halphaHi hgOne hgTwo hgThree
    hSum hEqZero hLoOne hHiOne hEqTwo hEqThree
  have haEq : ∀ k : Fin 4, a k = c k - stdBasis k :=
    chord_basepoint_eq_contact_sub_stdBasis hcube ha hcUniq
  have hcSubMem : ∀ k : Fin 4, c k - stdBasis k ∈ K := by
    intro k; rw [← haEq k]; exact (ha k).1
  have hSigmaZero : σ 0 = 0 := by decide
  have hIllum : Illuminates K (permutedQuarterDir σ c adjFaceSourceZeroBoxIndex) (c (σ 0)) := by
    rw [hSigmaZero]
    exact ⟨η, hηPos, chordHull_orthotope_mem_interior hconv hcMem hcSubMem hγNonneg hγSum hOpen⟩
  exact coveredBySmallerHomothets_ninety_one_of_permuted_free_tip
    hcomp hconv hint hcube ha hLower hcMem hc.1 hcRel hcUniq hεPos hεCone hIllum

/-- Unconditional `H_4 ≤ 91` for `3`-vs-`1` contact matrices in the outer-corner regime `1 / 4 < eps < 1 / 2`. -/
theorem coveredBySmallerHomothets_ninety_one_of_threeVsOne_outer_eps {K : Set (Fin 4 → ℝ)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hcube : ∀ x ∈ K, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    {a : Fin 4 → (Fin 4 → ℝ)} (ha : ∀ k : Fin 4, a k ∈ K ∧ a k + stdBasis k ∈ K)
    (hLower : ∀ k : Fin 4, ¬ IsExceptionalFacet K (fun _ => 1) k 0)
    {c : Fin 4 → (Fin 4 → ℝ)} {ε : Fin 4 → ℝ} {eps alpha : ℝ}
    (hcMem : ∀ j : Fin 4, c j ∈ K)
    (hcRel : ∀ j : Fin 4, ∀ k : Fin 4, k ≠ j → 0 < c j k ∧ c j k < 1)
    (hcUniq : ∀ j : Fin 4, ∀ y ∈ K, y j = 1 → y = c j)
    (hεPos : ∀ j : Fin 4, 0 < ε j)
    (hεCone : ∀ j : Fin 4, ∀ y ∈ K, ε j * ‖y - c j‖ ≤ |y j - 1|)
    (hcThree : IsThreeVsOneContactMatrix c eps alpha)
    (hepsLo : (1 / 4 : ℝ) < eps) (_hepsHi : eps < (1 / 2 : ℝ)) :
    CoveredBySmallerHomothets K 91 := by
  refine coveredBySmallerHomothets_ninety_one_of_outer_corner_contact
    hcomp hconv hint hcube ha hLower hcMem hcThree.1 hcRel hcUniq hεPos hεCone (i := 0) ?_
  intro k hkZero
  rw [hcThree.2.1 0 k hkZero.symm (by decide)]
  left; linarith

/-- **Master Global Branch Closure on the Asymmetric `3`-vs-`1` Cone Outside the Critical Window**:
Unconditional `H_4 ≤ 91` across `(0, 1 / 256) ∪ (1 / 8, 1 / 6) ∪ (1 / 6, 1 / 4) ∪ (1 / 4, 1 / 2)`
for all `0 ≤ alpha ≤ 1`, and across all `0 < eps < 1 / 6` whenever `alpha * (3 - 12 * eps) < 1`. -/
theorem coveredBySmallerHomothets_ninety_one_of_threeVsOne_global_branches {K : Set (Fin 4 → ℝ)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hcube : ∀ x ∈ K, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    (hMaxDet : ∀ w : Fin 4 → (Fin 4 → ℝ), (∀ r, w r ∈ DiffPolar K) → |(Matrix.of w).det| ≤ 1)
    {a : Fin 4 → (Fin 4 → ℝ)} (ha : ∀ k : Fin 4, a k ∈ K ∧ a k + stdBasis k ∈ K)
    (hLower : ∀ k : Fin 4, ¬ IsExceptionalFacet K (fun _ => 1) k 0)
    {c : Fin 4 → (Fin 4 → ℝ)} {ε : Fin 4 → ℝ} {eps alpha : ℝ}
    (hcMem : ∀ j : Fin 4, c j ∈ K)
    (hcRel : ∀ j : Fin 4, ∀ k : Fin 4, k ≠ j → 0 < c j k ∧ c j k < 1)
    (hcUniq : ∀ j : Fin 4, ∀ y ∈ K, y j = 1 → y = c j)
    (hεPos : ∀ j : Fin 4, 0 < ε j)
    (hεCone : ∀ j : Fin 4, ∀ y ∈ K, ε j * ‖y - c j‖ ≤ |y j - 1|)
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps) (hepsHi : eps < (1 / 2 : ℝ))
    (halphaLo : 0 ≤ alpha) (halphaHi : alpha ≤ 1)
    (hBranch :
      eps < (1 / 256 : ℝ) ∨
      (eps < (1 / 6 : ℝ) ∧ alpha * (3 - 12 * eps) < 1) ∨
      ((1 / 8 : ℝ) < eps ∧ eps < (1 / 6 : ℝ)) ∨
      ((1 / 6 : ℝ) < eps ∧ eps < (1 / 4 : ℝ)) ∨
      (1 / 4 : ℝ) < eps) :
    CoveredBySmallerHomothets K 91 := by
  rcases hBranch with hTiny | ⟨hLtSix, hCurve⟩ | ⟨hGtEight, hLtSix⟩ | ⟨hGtSix, hLtFour⟩ | hOuter
  · refine coveredBySmallerHomothets_ninety_one_near_midpoint_wide
      hcomp hconv hint hcube hMaxDet ha hLower hcMem hc.1 hcRel hcUniq hεPos hεCone ?_
    intro j k hkj
    by_cases hjThree : j = 3
    · subst hjThree
      rw [hc.2.2 k hkj, abs_lt]
      exact ⟨by nlinarith only [hepsPos, hTiny, halphaLo],
             by nlinarith only [hepsPos, hTiny, halphaHi]⟩
    · rw [hc.2.1 j k hkj.symm hjThree, abs_lt]
      exact ⟨by linarith only [hTiny], by linarith only [hepsPos]⟩
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_diagFace_branch
      hcomp hconv hint hcube ha hLower hcMem hcRel hcUniq hεPos hεCone hc hepsPos hLtSix
      halphaLo halphaHi hCurve
  · by_cases hLowAlpha : alpha < (2 / 3 : ℝ)
    · refine coveredBySmallerHomothets_ninety_one_of_threeVsOne_diagFace_branch
        hcomp hconv hint hcube ha hLower hcMem hcRel hcUniq hεPos hεCone hc hepsPos hLtSix
        halphaLo halphaHi ?_
      nlinarith only [hLowAlpha, hGtEight, hLtSix, halphaLo]
    · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_mid_adjFace_branch
        hcomp hconv hint hcube ha hLower hcMem hcRel hcUniq hεPos hεCone hc hGtEight hLtSix
        (not_lt.mp hLowAlpha) halphaHi
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_upper_adjFace_branch
      hcomp hconv hint hcube ha hLower hcMem hcRel hcUniq hεPos hεCone hc hGtSix hLtFour
      halphaLo halphaHi
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_outer_eps
      hcomp hconv hint hcube ha hLower hcMem hcRel hcUniq hεPos hεCone hc hOuter hepsHi

/-! ## Section 3: Inner-Ring Exact Deficit, Off-Diagonal Sum Pinching, and `corner_3` + Hub Coupling -/

/-- Exact off-diagonal-free deficit identity on `{0, 1, 2}` pairs of a `3`-vs-`1` contact matrix:
`(1 - w i) + (1 + w j) = (4 * eps) / (1 + 2 * eps)`. -/
theorem threeVsOne_inner_ring_deficit_eq {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hcThree : IsThreeVsOneContactMatrix c eps alpha)
    {i j : Fin 4} (hij : i ≠ j) (hi : i ≠ 3) (hj : j ≠ 3)
    (hDenom : (1 + 2 * eps) ≠ 0) {w : Fin 4 → ℝ}
    (hwPair : (∑ k : Fin 4, w k * (c i k - c j k)) = 1) :
    (1 - w i) + (1 + w j) = (4 * eps) / (1 + 2 * eps) := by
  have hDefId := polar_pair_deficit_identity hcThree.1 hij hwPair
  have hJI : c j i = 1 / 2 - eps := hcThree.2.1 j i hij.symm hj
  have hIJ : c i j = 1 / 2 - eps := hcThree.2.1 i j hij hi
  have hOtherZero : ∀ k ∈ (Finset.univ.erase i).erase j, c i k - c j k = 0 := by
    intro k hkMem
    have hkj : k ≠ j := (Finset.mem_erase.mp hkMem).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hkMem).2).1
    rw [hcThree.2.1 i k hki.symm hi, hcThree.2.1 j k hkj.symm hj, sub_self]
  have hSumZero : (∑ k ∈ (Finset.univ.erase i).erase j, (c i k - c j k) * w k) = 0 :=
    Finset.sum_eq_zero fun k hk => by rw [hOtherZero k hk, zero_mul]
  rw [hJI, hIJ, hSumZero] at hDefId
  have hMul : ((1 - w i) + (1 + w j)) * (1 + 2 * eps) = 4 * eps := by linarith only [hDefId]
  exact (eq_div_iff hDenom).mpr hMul

/-- **Inner-Ring `2 × 2`-Minor Off-Diagonal Sum Bound (`|w p + w q| ≤ 1 + (4 * eps) / (1 + 2 * eps)`)**:
Pairing any `w ∈ PolarPool` (such as a hub witness `w^{(3, i)}` or `w^{(i, 3)}`) against the
inner-ring witness `wIn ∈ PolarPool` on `(p, q)` (`p, q ∈ {0, 1, 2}`, `p ≠ q`) bounds `|w p + w q|`
directly in zero pinching rounds. -/
theorem threeVsOne_hub_offDiag_sum_abs_le
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hcThree : IsThreeVsOneContactMatrix c eps alpha) (hDenom : (1 + 2 * eps) ≠ 0)
    {PointPool PolarPool : Set (Fin 4 → ℝ)}
    (hChords : ∀ k : Fin 4, c k ∈ PointPool ∧ c k - stdBasis k ∈ PointPool)
    (hPolar : ∀ v ∈ PolarPool, ∀ x ∈ PointPool, ∀ y ∈ PointPool,
      |∑ k : Fin 4, v k * (x k - y k)| ≤ 1)
    (hMaxDet : ∀ wTuple : Fin 4 → (Fin 4 → ℝ), (∀ r, wTuple r ∈ PolarPool) →
      |(Matrix.of wTuple).det| ≤ 1)
    (hBasis : ∀ k : Fin 4, stdBasis k ∈ PolarPool)
    {p q : Fin 4} (hpq : p ≠ q) (hp : p ≠ 3) (hq : q ≠ 3)
    {wIn w : Fin 4 → ℝ} (hwInMem : wIn ∈ PolarPool) (hwMem : w ∈ PolarPool)
    (hwInPair : (∑ k : Fin 4, wIn k * (c p k - c q k)) = 1) :
    |w p + w q| ≤ 1 + (4 * eps) / (1 + 2 * eps) := by
  have hwInSelf := polar_pair_self_bounds hChords hPolar hwInMem hwInPair
  have hDef := threeVsOne_inner_ring_deficit_eq hcThree hpq hp hq hDenom hwInPair
  have hMinor := local_twoByTwo_minor_le_one hMaxDet hBasis hwInMem hwMem hpq
  have hwAbs : ∀ r : Fin 4, |w r| ≤ 1 := by
    intro r
    have hPair := hPolar w hwMem (c r) (hChords r).1 (c r - stdBasis r) (hChords r).2
    have hSimp : (∑ k : Fin 4, w k * (c r k - (c r - stdBasis r) k)) = w r := by
      fin_cases r <;> simp [stdBasis]
    rwa [hSimp] at hPair
  have hId : w p + w q =
      (wIn p * w q - wIn q * w p) + ((1 - wIn p) * w q + (1 + wIn q) * w p) := by ring
  have hFirstTerm : |(1 - wIn p) * w q| ≤ 1 - wIn p := by
    rw [abs_mul, abs_of_nonneg (by linarith only [hwInSelf.2.1.2])]
    calc (1 - wIn p) * |w q| ≤ (1 - wIn p) * 1 :=
          mul_le_mul_of_nonneg_left (hwAbs q) (by linarith only [hwInSelf.2.1.2])
      _ = 1 - wIn p := mul_one _
  have hSecondTerm : |(1 + wIn q) * w p| ≤ 1 + wIn q := by
    rw [abs_mul, abs_of_nonneg (by linarith only [hwInSelf.2.2.1])]
    calc (1 + wIn q) * |w p| ≤ (1 + wIn q) * 1 :=
          mul_le_mul_of_nonneg_left (hwAbs p) (by linarith only [hwInSelf.2.2.1])
      _ = 1 + wIn q := mul_one _
  calc |w p + w q|
      ≤ |wIn p * w q - wIn q * w p| + |(1 - wIn p) * w q + (1 + wIn q) * w p| := by
        rw [hId]; exact abs_add_le _ _
    _ ≤ |wIn p * w q - wIn q * w p| + (|(1 - wIn p) * w q| + |(1 + wIn q) * w p|) := by
        linarith only [abs_add_le ((1 - wIn p) * w q) ((1 + wIn q) * w p)]
    _ ≤ 1 + ((1 - wIn p) + (1 + wIn q)) := by
        linarith only [hMinor, hFirstTerm, hSecondTerm]
    _ = 1 + (4 * eps) / (1 + 2 * eps) := by rw [hDef]

/-- Exact deficit identity for hub pairs `(3, i)` (`i ≠ 3`) on a `3`-vs-`1` contact matrix. -/
theorem threeVsOne_hub_deficit_eq {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hcThree : IsThreeVsOneContactMatrix c eps alpha)
    {i : Fin 4} (hi : i ≠ 3) {w : Fin 4 → ℝ}
    (hwPair : (∑ k : Fin 4, w k * (c 3 k - c i k)) = 1) :
    (1 / 2 + eps) * (1 - w 3) + (1 / 2 - alpha * eps) * (1 + w i) =
      (1 - alpha) * eps +
        (1 + alpha) * eps * ∑ k ∈ (Finset.univ.erase (3 : Fin 4)).erase i, w k := by
  have hDefId := polar_pair_deficit_identity hcThree.1 hi.symm hwPair
  have hIThree : c i 3 = 1 / 2 - eps := hcThree.2.1 i 3 hi hi
  have hThreeIOff : c 3 i = 1 / 2 + alpha * eps := hcThree.2.2 i hi
  have hEachOff : ∀ k ∈ (Finset.univ.erase (3 : Fin 4)).erase i,
      (c 3 k - c i k) * w k = (1 + alpha) * eps * w k := by
    intro k hkMem
    have hki : k ≠ i := (Finset.mem_erase.mp hkMem).1
    have hkThree : k ≠ 3 := (Finset.mem_erase.mp (Finset.mem_erase.mp hkMem).2).1
    rw [hcThree.2.2 k hkThree, hcThree.2.1 i k hki.symm hi]
    ring
  rw [Finset.sum_congr rfl hEachOff, ← Finset.mul_sum, hIThree, hThreeIOff] at hDefId
  linarith only [hDefId]

/-- Exact deficit identity for reverse hub pairs `(i, 3)` (`i ≠ 3`) on a `3`-vs-`1` contact matrix. -/
theorem threeVsOne_reverse_hub_deficit_eq {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hcThree : IsThreeVsOneContactMatrix c eps alpha)
    {i : Fin 4} (hi : i ≠ 3) {w : Fin 4 → ℝ}
    (hwPair : (∑ k : Fin 4, w k * (c i k - c 3 k)) = 1) :
    (1 / 2 - alpha * eps) * (1 - w i) + (1 / 2 + eps) * (1 + w 3) =
      (1 - alpha) * eps -
        (1 + alpha) * eps * ∑ k ∈ (Finset.univ.erase i).erase (3 : Fin 4), w k := by
  have hDefId := polar_pair_deficit_identity hcThree.1 hi hwPair
  have hThreeIOff : c 3 i = 1 / 2 + alpha * eps := hcThree.2.2 i hi
  have hIThree : c i 3 = 1 / 2 - eps := hcThree.2.1 i 3 hi hi
  have hEachOff : ∀ k ∈ (Finset.univ.erase i).erase (3 : Fin 4),
      (c i k - c 3 k) * w k = -((1 + alpha) * eps) * w k := by
    intro k hkMem
    have hkThree : k ≠ 3 := (Finset.mem_erase.mp hkMem).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hkMem).2).1
    rw [hcThree.2.1 i k hki.symm hi, hcThree.2.2 k hkThree]
    ring
  rw [Finset.sum_congr rfl hEachOff, ← Finset.mul_sum, hThreeIOff, hIThree] at hDefId
  linarith only [hDefId]

private lemma hub_triple_prod_ge_cube {μ x y z : ℝ} (hμ : 0 ≤ μ)
    (hx : μ ≤ x) (hy : μ ≤ y) (hz : μ ≤ z) :
    μ ^ 3 ≤ x * y * z := by
  have hxy : μ ^ 2 ≤ x * y := by
    calc μ ^ 2 = μ * μ := sq μ
      _ ≤ x * y := mul_le_mul hx hy hμ (le_trans hμ hx)
  calc μ ^ 3 = μ ^ 2 * μ := by ring
    _ ≤ (x * y) * z := mul_le_mul hxy hz hμ (mul_nonneg (le_trans hμ hx) (le_trans hμ hy))
    _ = x * y * z := by ring

private lemma hub_triple_abs_two_beta {β x y z : ℝ} (hβ : 0 ≤ β)
    (hx : |x| ≤ 1) (hy : |y| ≤ β) (hz : |z| ≤ β) :
    |x * y * z| ≤ β ^ 2 := by
  rw [abs_mul, abs_mul]
  have hxy : |x| * |y| ≤ 1 * β := mul_le_mul hx hy (abs_nonneg _) zero_le_one
  calc |x| * |y| * |z| ≤ (1 * β) * β := mul_le_mul hxy hz (abs_nonneg _) (by linarith only [hβ])
    _ = β ^ 2 := by ring

private lemma hub_triple_abs_one_beta {β x y z : ℝ} (_hβ : 0 ≤ β)
    (hx : |x| ≤ 1) (hy : |y| ≤ β) (hz : |z| ≤ 1) :
    |x * y * z| ≤ β := by
  rw [abs_mul, abs_mul]
  have hxy : |x| * |y| ≤ 1 * β := mul_le_mul hx hy (abs_nonneg _) zero_le_one
  calc |x| * |y| * |z| ≤ (1 * β) * 1 := mul_le_mul hxy hz (abs_nonneg _) (by linarith)
    _ = β := by ring

private lemma hub_detThreeCols_diag_ge {μ β : ℝ} (hμ : 0 ≤ μ) (hβ : 0 ≤ β) (hβLe : β ≤ 1)
    {rZero rOne rTwo : Fin 4 → ℝ}
    (hZZero : μ ≤ rZero 0 ∧ rZero 0 ≤ 1)
    (hZOne : |rZero 1| ≤ β) (hZTwo : |rZero 2| ≤ β)
    (hOZero : |rOne 0| ≤ β) (hOOne : μ ≤ rOne 1 ∧ rOne 1 ≤ 1) (hOTwo : |rOne 2| ≤ β)
    (hTwZero : |rTwo 0| ≤ β) (hTwOne : |rTwo 1| ≤ β)
    (hTwTwo : μ ≤ rTwo 2 ∧ rTwo 2 ≤ 1) :
    μ ^ 3 - 5 * β ^ 2 ≤ localDetThreeCols 0 1 2 rZero rOne rTwo := by
  have hMain := hub_triple_prod_ge_cube hμ hZZero.1 hOOne.1 hTwTwo.1
  have hAbsZ : |rZero 0| ≤ 1 := abs_le.mpr ⟨by linarith only [hμ, hZZero.1], hZZero.2⟩
  have hAbsO : |rOne 1| ≤ 1 := abs_le.mpr ⟨by linarith only [hμ, hOOne.1], hOOne.2⟩
  have hAbsTw : |rTwo 2| ≤ 1 := abs_le.mpr ⟨by linarith only [hμ, hTwTwo.1], hTwTwo.2⟩
  have hCycOne := (abs_le.mp (hub_triple_abs_two_beta hβ (le_trans hZOne hβLe) hOTwo hTwZero)).1
  have hCycTwo := (abs_le.mp (hub_triple_abs_two_beta hβ (le_trans hZTwo hβLe) hOZero hTwOne)).1
  have hSwOne := (abs_le.mp (hub_triple_abs_two_beta hβ hAbsZ hOTwo hTwOne)).2
  have hSwTwo := (abs_le.mp (hub_triple_abs_two_beta hβ hAbsTw hZOne hOZero)).2
  have hSwThree := (abs_le.mp (hub_triple_abs_two_beta hβ hAbsO hZTwo hTwZero)).2
  dsimp [localDetThreeCols]
  linarith only [hMain, hCycOne, hCycTwo, hSwOne, hSwTwo, hSwThree]

private lemma hub_detThreeCols_tail_neg_le {μ β : ℝ} (hμ : 0 ≤ μ) (hβ : 0 ≤ β)
    {colP colQ : Fin 4} {vLead vSec vThird : Fin 4 → ℝ}
    (hLeadThree : -1 ≤ vLead 3 ∧ vLead 3 ≤ -μ)
    (hLeadP : |vLead colP| ≤ β) (hLeadQ : |vLead colQ| ≤ β)
    (hSecP : μ ≤ vSec colP ∧ vSec colP ≤ 1) (hSecQ : |vSec colQ| ≤ β) (hSecThree : |vSec 3| ≤ 1)
    (hThirdP : |vThird colP| ≤ β) (hThirdQ : μ ≤ vThird colQ ∧ vThird colQ ≤ 1)
    (hThirdThree : |vThird 3| ≤ 1) :
    localDetThreeCols colP colQ 3 vLead vSec vThird ≤ -(μ ^ 3 - 3 * β ^ 2 - 2 * β) := by
  have hMain := hub_triple_prod_ge_cube hμ (x := -vLead 3) (by linarith only [hLeadThree.2])
    hSecP.1 hThirdQ.1
  have hMainNeg : vLead 3 * vSec colP * vThird colQ ≤ -(μ ^ 3) := by linarith only [hMain]
  have hAbsLead : |vLead 3| ≤ 1 := abs_le.mpr ⟨hLeadThree.1, by linarith only [hμ, hLeadThree.2]⟩
  have hAbsSecP : |vSec colP| ≤ 1 := abs_le.mpr ⟨by linarith only [hμ, hSecP.1], hSecP.2⟩
  have hAbsThirdQ : |vThird colQ| ≤ 1 := abs_le.mpr ⟨by linarith only [hμ, hThirdQ.1], hThirdQ.2⟩
  have hTOne := (abs_le.mp (hub_triple_abs_two_beta hβ hThirdThree hLeadP hSecQ)).2
  have hTTwo := (abs_le.mp (hub_triple_abs_two_beta hβ hSecThree hLeadQ hThirdP)).2
  have hTThree := (abs_le.mp (hub_triple_abs_one_beta hβ hSecThree hLeadP hAbsThirdQ)).1
  have hTFour := (abs_le.mp (hub_triple_abs_one_beta hβ hThirdThree hLeadQ hAbsSecP)).1
  have hTFive := (abs_le.mp (hub_triple_abs_two_beta hβ hAbsLead hSecQ hThirdP)).1
  dsimp [localDetThreeCols]
  linarith

/-- **General `corner_3` / Tip-`3` + Hub `6`-Pair Active-Positive Cofactor Inequality**:
For any three hub polar vectors `wThreeZero, wThreeOne, wThreeTwo ∈ PolarPool` with diagonal lower
bound `μ ∈ [0, 1]` and off-diagonal bound `β ∈ [0, 2 / 5]`, and any `u ∈ PolarPool` with `0 ≤ u 3`,
`(μ ^ 3 - 3 * β ^ 2 - 2 * β) * (max (u 0) 0 + max (u 1) 0 + max (u 2) 0 + u 3) ≤ 1`. -/
theorem threeVsOne_corner_three_active_positive_sum_le
    {PolarPool : Set (Fin 4 → ℝ)}
    (hMaxDet : ∀ wTuple : Fin 4 → (Fin 4 → ℝ), (∀ r, wTuple r ∈ PolarPool) →
      |(Matrix.of wTuple).det| ≤ 1)
    (hBasis : ∀ k : Fin 4, stdBasis k ∈ PolarPool)
    {μ β : ℝ} (hμLo : 0 ≤ μ) (hμHi : μ ≤ 1) (hβLo : 0 ≤ β) (hβHi : β ≤ (2 / 5 : ℝ))
    {wThreeZero wThreeOne wThreeTwo u : Fin 4 → ℝ}
    (hwMemZero : wThreeZero ∈ PolarPool) (hwMemOne : wThreeOne ∈ PolarPool)
    (hwMemTwo : wThreeTwo ∈ PolarPool) (huMem : u ∈ PolarPool)
    (huThree : 0 ≤ u 3)
    (hBZero : -1 ≤ wThreeZero 0 ∧ wThreeZero 0 ≤ -μ ∧
      |wThreeZero 1| ≤ β ∧ |wThreeZero 2| ≤ β ∧ μ ≤ wThreeZero 3 ∧ wThreeZero 3 ≤ 1)
    (hBOne : |wThreeOne 0| ≤ β ∧ -1 ≤ wThreeOne 1 ∧ wThreeOne 1 ≤ -μ ∧
      |wThreeOne 2| ≤ β ∧ μ ≤ wThreeOne 3 ∧ wThreeOne 3 ≤ 1)
    (hBTwo : |wThreeTwo 0| ≤ β ∧ |wThreeTwo 1| ≤ β ∧
      -1 ≤ wThreeTwo 2 ∧ wThreeTwo 2 ≤ -μ ∧ μ ≤ wThreeTwo 3 ∧ wThreeTwo 3 ≤ 1) :
    (μ ^ 3 - 3 * β ^ 2 - 2 * β) *
      (max (u 0) 0 + max (u 1) 0 + max (u 2) 0 + u 3) ≤ 1 := by
  let origZero : Fin 4 → ℝ := if 0 ≤ u 0 then wThreeZero else stdBasis 0
  let origOne : Fin 4 → ℝ := if 0 ≤ u 1 then wThreeOne else stdBasis 1
  let origTwo : Fin 4 → ℝ := if 0 ≤ u 2 then wThreeTwo else stdBasis 2
  let unitZero : Fin 4 → ℝ := if decide (0 ≤ u 0) then -origZero else origZero
  let unitOne : Fin 4 → ℝ := if decide (0 ≤ u 1) then -origOne else origOne
  let unitTwo : Fin 4 → ℝ := if decide (0 ≤ u 2) then -origTwo else origTwo
  have hDetOrig : |(Matrix.of ![origZero, origOne, origTwo, u]).det| ≤ 1 := by
    refine hMaxDet ![origZero, origOne, origTwo, u] fun idx => ?_
    fin_cases idx
    · dsimp [origZero]; split_ifs; exact hwMemZero; exact hBasis 0
    · dsimp [origOne]; split_ifs; exact hwMemOne; exact hBasis 1
    · dsimp [origTwo]; split_ifs; exact hwMemTwo; exact hBasis 2
    · exact huMem
  have hDetUnit : |(Matrix.of ![unitZero, unitOne, unitTwo, u]).det| ≤ 1 := by
    dsimp [unitZero, unitOne, unitTwo]
    rwa [local_abs_det_sign_rows (decide (0 ≤ u 0)) (decide (0 ≤ u 1)) (decide (0 ≤ u 2))]
  have hUZ : (μ ≤ unitZero 0 ∧ unitZero 0 ≤ 1) ∧
      |unitZero 1| ≤ β ∧ |unitZero 2| ≤ β ∧ |unitZero 3| ≤ 1 := by
    dsimp [unitZero, origZero]
    by_cases hP : 0 ≤ u 0
    · rw [decide_eq_true hP]; simp only [↓reduceIte, hP, Pi.neg_apply, abs_neg]
      exact ⟨⟨by linarith only [hBZero.2.1], by linarith only [hBZero.1]⟩,
        hBZero.2.2.1, hBZero.2.2.2.1,
        abs_le.mpr ⟨by linarith only [hμLo, hBZero.2.2.2.2.1], hBZero.2.2.2.2.2⟩⟩
    · rw [decide_eq_false hP]; simp only [Bool.false_eq_true, ↓reduceIte, hP, stdBasis, Fin.isValue]
      refine ⟨⟨hμHi, le_rfl⟩, ?_, ?_, ?_⟩ <;> norm_num [hβLo]
  have hUO : |unitOne 0| ≤ β ∧ (μ ≤ unitOne 1 ∧ unitOne 1 ≤ 1) ∧
      |unitOne 2| ≤ β ∧ |unitOne 3| ≤ 1 := by
    dsimp [unitOne, origOne]
    by_cases hP : 0 ≤ u 1
    · rw [decide_eq_true hP]; simp only [↓reduceIte, hP, Pi.neg_apply, abs_neg]
      exact ⟨hBOne.1, ⟨by linarith only [hBOne.2.2.1], by linarith only [hBOne.2.1]⟩,
        hBOne.2.2.2.1, abs_le.mpr ⟨by linarith only [hμLo, hBOne.2.2.2.2.1], hBOne.2.2.2.2.2⟩⟩
    · rw [decide_eq_false hP]; simp only [Bool.false_eq_true, ↓reduceIte, hP, stdBasis, Fin.isValue]
      refine ⟨?_, ⟨hμHi, le_rfl⟩, ?_, ?_⟩ <;> norm_num [hβLo]
  have hUTw : |unitTwo 0| ≤ β ∧ |unitTwo 1| ≤ β ∧
      (μ ≤ unitTwo 2 ∧ unitTwo 2 ≤ 1) ∧ |unitTwo 3| ≤ 1 := by
    dsimp [unitTwo, origTwo]
    by_cases hP : 0 ≤ u 2
    · rw [decide_eq_true hP]; simp only [↓reduceIte, hP, Pi.neg_apply, abs_neg]
      exact ⟨hBTwo.1, hBTwo.2.1, ⟨by linarith only [hBTwo.2.2.2.1], by linarith only [hBTwo.2.2.1]⟩,
        abs_le.mpr ⟨by linarith only [hμLo, hBTwo.2.2.2.2.1], hBTwo.2.2.2.2.2⟩⟩
    · rw [decide_eq_false hP]; simp only [Bool.false_eq_true, ↓reduceIte, hP, stdBasis, Fin.isValue]
      refine ⟨?_, ?_, ⟨hμHi, le_rfl⟩, ?_⟩ <;> norm_num [hβLo]
  have hβSqLe : 2 * β ^ 2 ≤ 2 * β := by nlinarith only [hβLo, hβHi]
  have hTermThree : (μ ^ 3 - 3 * β ^ 2 - 2 * β) * u 3 ≤
      u 3 * localDetThreeCols 0 1 2 unitZero unitOne unitTwo := by
    have hCof := hub_detThreeCols_diag_ge hμLo hβLo (by linarith only [hβHi])
      hUZ.1 hUZ.2.1 hUZ.2.2.1 hUO.1 hUO.2.1 hUO.2.2.1 hUTw.1 hUTw.2.1 hUTw.2.2.1
    have hCofGe : μ ^ 3 - 3 * β ^ 2 - 2 * β ≤ localDetThreeCols 0 1 2 unitZero unitOne unitTwo := by
      linarith only [hCof, hβSqLe]
    nlinarith only [huThree, hCofGe]
  have hTermZero : (μ ^ 3 - 3 * β ^ 2 - 2 * β) * max (u 0) 0 ≤
      -u 0 * localDetThreeCols 1 2 3 unitZero unitOne unitTwo := by
    by_cases hP : 0 ≤ u 0
    · have hLead : -1 ≤ unitZero 3 ∧ unitZero 3 ≤ -μ := by
        dsimp [unitZero, origZero]; rw [decide_eq_true hP]; simp [hP]
        exact ⟨hBZero.2.2.2.2.2, hBZero.2.2.2.2.1⟩
      have hCof := hub_detThreeCols_tail_neg_le hμLo hβLo hLead hUZ.2.1 hUZ.2.2.1
        hUO.2.1 hUO.2.2.1 hUO.2.2.2 hUTw.2.1 hUTw.2.2.1 hUTw.2.2.2
      rw [max_eq_left hP]; nlinarith only [hP, hCof]
    · have hEqB : unitZero = stdBasis 0 := by
        dsimp [unitZero, origZero]; rw [decide_eq_false hP]; simp [hP]
      have hZeroCof : localDetThreeCols 1 2 3 unitZero unitOne unitTwo = 0 := by
        rw [hEqB]; dsimp [localDetThreeCols, stdBasis]; ring
      rw [hZeroCof, mul_zero, max_eq_right (le_of_not_ge hP), mul_zero]
  have hTermOne : (μ ^ 3 - 3 * β ^ 2 - 2 * β) * max (u 1) 0 ≤
      u 1 * localDetThreeCols 0 2 3 unitZero unitOne unitTwo := by
    by_cases hP : 0 ≤ u 1
    · have hLead : -1 ≤ unitOne 3 ∧ unitOne 3 ≤ -μ := by
        dsimp [unitOne, origOne]; rw [decide_eq_true hP]; simp [hP]
        exact ⟨hBOne.2.2.2.2.2, hBOne.2.2.2.2.1⟩
      have hSwap : localDetThreeCols 0 2 3 unitZero unitOne unitTwo =
          -localDetThreeCols 0 2 3 unitOne unitZero unitTwo := by
        dsimp [localDetThreeCols]; ring
      have hCof := hub_detThreeCols_tail_neg_le hμLo hβLo hLead hUO.1 hUO.2.2.1
        hUZ.1 hUZ.2.2.1 hUZ.2.2.2 hUTw.1 hUTw.2.2.1 hUTw.2.2.2
      rw [hSwap, max_eq_left hP]; nlinarith only [hP, hCof]
    · have hEqB : unitOne = stdBasis 1 := by
        dsimp [unitOne, origOne]; rw [decide_eq_false hP]; simp [hP]
      have hZeroCof : localDetThreeCols 0 2 3 unitZero unitOne unitTwo = 0 := by
        rw [hEqB]; dsimp [localDetThreeCols, stdBasis]; ring
      rw [hZeroCof, mul_zero, max_eq_right (le_of_not_ge hP), mul_zero]
  have hTermTwo : (μ ^ 3 - 3 * β ^ 2 - 2 * β) * max (u 2) 0 ≤
      -u 2 * localDetThreeCols 0 1 3 unitZero unitOne unitTwo := by
    by_cases hP : 0 ≤ u 2
    · have hLead : -1 ≤ unitTwo 3 ∧ unitTwo 3 ≤ -μ := by
        dsimp [unitTwo, origTwo]; rw [decide_eq_true hP]; simp [hP]
        exact ⟨hBTwo.2.2.2.2.2, hBTwo.2.2.2.2.1⟩
      have hCycle : localDetThreeCols 0 1 3 unitZero unitOne unitTwo =
          localDetThreeCols 0 1 3 unitTwo unitZero unitOne := by
        dsimp [localDetThreeCols]; ring
      have hCof := hub_detThreeCols_tail_neg_le hμLo hβLo hLead hUTw.1 hUTw.2.1
        hUZ.1 hUZ.2.1 hUZ.2.2.2 hUO.1 hUO.2.1 hUO.2.2.2
      rw [hCycle, max_eq_left hP]; nlinarith only [hP, hCof]
    · have hEqB : unitTwo = stdBasis 2 := by
        dsimp [unitTwo, origTwo]; rw [decide_eq_false hP]; simp [hP]
      have hZeroCof : localDetThreeCols 0 1 3 unitZero unitOne unitTwo = 0 := by
        rw [hEqB]; dsimp [localDetThreeCols, stdBasis]; ring
      rw [hZeroCof, mul_zero, max_eq_right (le_of_not_ge hP), mul_zero]
  have hDetUpper := (abs_le.mp hDetUnit).2
  rw [local_det_four_rows_eq] at hDetUpper
  linarith only [hDetUpper, hTermZero, hTermOne, hTermTwo, hTermThree]

private lemma hub_offDiag_upper_of_same_source_minor
    {μ wASelf wATarget wBSelf wBTarget : ℝ} (hμPos : 0 < μ)
    (hwASelf : 0 ≤ wASelf ∧ wASelf ≤ 1)
    (hwBSelf : μ ≤ wBSelf ∧ wBSelf ≤ 1)
    (hwBTarget : -1 ≤ wBTarget ∧ wBTarget ≤ 0)
    (hDet : |wATarget * wBSelf - wASelf * wBTarget| ≤ 1) :
    μ * wATarget ≤ (1 - wASelf) + (1 + wBTarget) := by
  have hNonneg : 0 ≤ 1 - wASelf ∧ 0 ≤ 1 + wBTarget :=
    ⟨by linarith only [hwASelf.2], by linarith only [hwBTarget.1]⟩
  have hProd : 1 - (1 - wASelf) - (1 + wBTarget) ≤ wASelf * (-wBTarget) := by
    have hId : wASelf * (-wBTarget) - (1 - (1 - wASelf) - (1 + wBTarget)) =
        (1 - wASelf) * (1 + wBTarget) := by ring
    have hMul : 0 ≤ (1 - wASelf) * (1 + wBTarget) := mul_nonneg hNonneg.1 hNonneg.2
    linarith only [hId, hMul]
  have hDetHi := (abs_le.mp hDet).2
  by_cases hPos : 0 ≤ wATarget
  · have hMulLe : μ * wATarget ≤ wBSelf * wATarget :=
      mul_le_mul_of_nonneg_right hwBSelf.1 hPos
    linarith only [hMulLe, hProd, hDetHi]
  · have hNonpos : μ * wATarget ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hμPos) (by linarith only [hPos])
    linarith only [hNonpos, hNonneg.1, hNonneg.2]

private lemma high_alpha_small_eps_hub_pinching
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsLo : 0 ≤ eps) (hepsHi : eps ≤ (1 / 80 : ℝ))
    (halphaLo : (7 / 8 : ℝ) ≤ alpha) (halphaHi : alpha ≤ 1)
    {PointPool PolarPool : Set (Fin 4 → ℝ)}
    (hChords : ∀ k : Fin 4, c k ∈ PointPool ∧ c k - stdBasis k ∈ PointPool)
    (hPolar : ∀ w ∈ PolarPool, ∀ x ∈ PointPool, ∀ y ∈ PointPool,
      |∑ k : Fin 4, w k * (x k - y k)| ≤ 1)
    (hMaxDet : ∀ wTuple : Fin 4 → (Fin 4 → ℝ), (∀ r, wTuple r ∈ PolarPool) →
      |(Matrix.of wTuple).det| ≤ 1)
    (hBasis : ∀ k : Fin 4, stdBasis k ∈ PolarPool)
    (hPairs : ∀ i j : Fin 4, i ≠ j →
      ∃ w ∈ PolarPool, (∑ k : Fin 4, w k * (c i k - c j k)) = 1) :
    ∃ (wThreeZero wThreeOne wThreeTwo : Fin 4 → ℝ),
      wThreeZero ∈ PolarPool ∧ wThreeOne ∈ PolarPool ∧ wThreeTwo ∈ PolarPool ∧
      (∑ k : Fin 4, wThreeZero k * (c 3 k - c 0 k)) = 1 ∧
      (∑ k : Fin 4, wThreeOne k * (c 3 k - c 1 k)) = 1 ∧
      (∑ k : Fin 4, wThreeTwo k * (c 3 k - c 2 k)) = 1 ∧
      (-1 ≤ wThreeZero 0 ∧ wThreeZero 0 ≤ -(179 / 180 : ℝ) ∧
       |wThreeZero 1| ≤ (1 / 17 : ℝ) ∧ |wThreeZero 2| ≤ (1 / 17 : ℝ) ∧
       (179 / 180 : ℝ) ≤ wThreeZero 3 ∧ wThreeZero 3 ≤ 1) ∧
      (|wThreeOne 0| ≤ (1 / 17 : ℝ) ∧ -1 ≤ wThreeOne 1 ∧ wThreeOne 1 ≤ -(179 / 180 : ℝ) ∧
       |wThreeOne 2| ≤ (1 / 17 : ℝ) ∧ (179 / 180 : ℝ) ≤ wThreeOne 3 ∧ wThreeOne 3 ≤ 1) ∧
      (|wThreeTwo 0| ≤ (1 / 17 : ℝ) ∧ |wThreeTwo 1| ≤ (1 / 17 : ℝ) ∧
       -1 ≤ wThreeTwo 2 ∧ wThreeTwo 2 ≤ -(179 / 180 : ℝ) ∧
       (179 / 180 : ℝ) ≤ wThreeTwo 3 ∧ wThreeTwo 3 ≤ 1) := by
  have hChoice : ∀ p : {q : Fin 4 × Fin 4 // q.1 ≠ q.2},
      ∃ w ∈ PolarPool, (∑ k : Fin 4, w k * (c p.1.1 k - c p.1.2 k)) = 1 :=
    fun p => hPairs p.1.1 p.1.2 p.2
  choose wSub hwSubMem hwSubEq using hChoice
  have hwSelf : ∀ (p q : Fin 4) (hpq : p ≠ q),
      (∀ r : Fin 4, |wSub ⟨(p, q), hpq⟩ r| ≤ 1) ∧
      (0 ≤ wSub ⟨(p, q), hpq⟩ p ∧ wSub ⟨(p, q), hpq⟩ p ≤ 1) ∧
      (-1 ≤ wSub ⟨(p, q), hpq⟩ q ∧ wSub ⟨(p, q), hpq⟩ q ≤ 0) :=
    fun p q hpq => polar_pair_self_bounds hChords hPolar (hwSubMem ⟨(p, q), hpq⟩)
      (hwSubEq ⟨(p, q), hpq⟩)
  have hdInner : ∀ (p q : Fin 4) (hpq : p ≠ q), p ≠ 3 → q ≠ 3 →
      1 - wSub ⟨(p, q), hpq⟩ p ≤ (1 / 20 : ℝ) ∧
      1 + wSub ⟨(p, q), hpq⟩ q ≤ (1 / 20 : ℝ) := by
    intro p q hpq hp hq
    have hEq := threeVsOne_inner_ring_deficit_eq hc hpq hp hq (by linarith only [hepsLo])
      (hwSubEq ⟨(p, q), hpq⟩)
    have hBound : (4 * eps) / (1 + 2 * eps) ≤ (1 / 20 : ℝ) := by
      rw [div_le_iff₀ (by linarith only [hepsLo])]
      linarith only [hepsLo, hepsHi]
    have hA := (hwSelf p q hpq).2.1.2
    have hB := (hwSelf p q hpq).2.2.1
    exact ⟨by linarith only [hEq, hBound, hB], by linarith only [hEq, hBound, hA]⟩
  have hRefineHub : ∀ {oHi : ℝ}, 0 ≤ oHi →
      (∀ (i : Fin 4) (hi : (3 : Fin 4) ≠ i),
        ∀ k ∈ (Finset.univ.erase (3 : Fin 4)).erase i, wSub ⟨(3, i), hi⟩ k ≤ oHi) →
      ∀ (i : Fin 4) (hi : (3 : Fin 4) ≠ i),
        (1 - wSub ⟨(3, i), hi⟩ 3) + (1 + wSub ⟨(3, i), hi⟩ i) ≤
          ((1 / 640 : ℝ) + (1 / 20 : ℝ) * oHi) / (39 / 80 : ℝ) := by
    intro oHi hoHi hOff i hi
    have hEq := threeVsOne_hub_deficit_eq hc hi.symm (hwSubEq ⟨(3, i), hi⟩)
    have hFirstGe : (39 / 80 : ℝ) * (1 - wSub ⟨(3, i), hi⟩ 3) ≤
        (1 / 2 + eps) * (1 - wSub ⟨(3, i), hi⟩ 3) :=
      mul_le_mul_of_nonneg_right (by linarith only [hepsLo])
        (by linarith only [(hwSelf 3 i hi).2.1.2])
    have hSecondGe : (39 / 80 : ℝ) * (1 + wSub ⟨(3, i), hi⟩ i) ≤
        (1 / 2 - alpha * eps) * (1 + wSub ⟨(3, i), hi⟩ i) :=
      mul_le_mul_of_nonneg_right (by nlinarith only [hepsLo, hepsHi, halphaLo, halphaHi])
        (by linarith only [(hwSelf 3 i hi).2.2.1])
    have hExcess : (1 - alpha) * eps ≤ (1 / 640 : ℝ) := by
      nlinarith only [hepsLo, hepsHi, halphaLo, halphaHi]
    have hEach : ∀ k ∈ (Finset.univ.erase (3 : Fin 4)).erase i,
        (1 + alpha) * eps * wSub ⟨(3, i), hi⟩ k ≤ (1 / 40 : ℝ) * oHi := by
      intro k hk
      have hCoefNonneg : 0 ≤ (1 + alpha) * eps := by nlinarith only [hepsLo, halphaLo]
      have hCoefLe : (1 + alpha) * eps ≤ (1 / 40 : ℝ) := by
        nlinarith only [hepsLo, hepsHi, halphaLo, halphaHi]
      calc (1 + alpha) * eps * wSub ⟨(3, i), hi⟩ k
          ≤ (1 + alpha) * eps * oHi := mul_le_mul_of_nonneg_left (hOff i hi k hk) hCoefNonneg
        _ ≤ (1 / 40 : ℝ) * oHi := mul_le_mul_of_nonneg_right hCoefLe hoHi
    have hSum := Finset.sum_le_sum hEach
    have hCard : ((Finset.univ.erase (3 : Fin 4)).erase i).card = 2 := by
      fin_cases i <;> simp at hi ⊢
    rw [Finset.sum_const, hCard] at hSum; norm_num at hSum
    rw [Finset.mul_sum] at hEq
    linarith only [hEq, hFirstGe, hSecondGe, hExcess, hSum]
  -- Round 1: oHi = 1 -> dHub <= 1 / 9 -> oHi <= 1 / 4
  have hdOne : ∀ (i : Fin 4) (hi : (3 : Fin 4) ≠ i),
      1 - wSub ⟨(3, i), hi⟩ 3 ≤ (1 / 9 : ℝ) ∧ 1 + wSub ⟨(3, i), hi⟩ i ≤ (1 / 9 : ℝ) := by
    intro i hi
    have hS := hRefineHub zero_le_one
      (fun p hp k _ => (abs_le.mp ((hwSelf 3 p hp).1 k)).2) i hi
    have hA := (hwSelf 3 i hi).2.1.2; have hB := (hwSelf 3 i hi).2.2.1
    exact ⟨by linarith only [hS, hB], by linarith only [hS, hA]⟩
  have hoOne : ∀ (i : Fin 4) (hi : (3 : Fin 4) ≠ i),
      ∀ k ∈ (Finset.univ.erase (3 : Fin 4)).erase i, wSub ⟨(3, i), hi⟩ k ≤ (1 / 4 : ℝ) := by
    intro i hi k hk
    have hkThree : (3 : Fin 4) ≠ k := fun hEq =>
      (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 hEq.symm
    have hBound := hub_offDiag_upper_of_same_source_minor (by norm_num : (0 : ℝ) < 8 / 9)
      (hwSelf 3 i hi).2.1
      ⟨by linarith only [(hdOne k hkThree).1], (hwSelf 3 k hkThree).2.1.2⟩
      (hwSelf 3 k hkThree).2.2
      (local_twoByTwo_minor_le_one hMaxDet hBasis
        (hwSubMem ⟨(3, i), hi⟩) (hwSubMem ⟨(3, k), hkThree⟩) hkThree.symm)
    linarith only [hBound, (hdOne i hi).1, (hdOne k hkThree).2]
  -- Round 2: oHi = 1 / 4 -> dHub <= 1 / 33 -> oHi <= 1 / 16
  have hdTwo : ∀ (i : Fin 4) (hi : (3 : Fin 4) ≠ i),
      1 - wSub ⟨(3, i), hi⟩ 3 ≤ (1 / 33 : ℝ) ∧ 1 + wSub ⟨(3, i), hi⟩ i ≤ (1 / 33 : ℝ) := by
    intro i hi
    have hS := hRefineHub (by norm_num) hoOne i hi
    have hA := (hwSelf 3 i hi).2.1.2; have hB := (hwSelf 3 i hi).2.2.1
    exact ⟨by linarith only [hS, hB], by linarith only [hS, hA]⟩
  have hoTwo : ∀ (i : Fin 4) (hi : (3 : Fin 4) ≠ i),
      ∀ k ∈ (Finset.univ.erase (3 : Fin 4)).erase i, wSub ⟨(3, i), hi⟩ k ≤ (1 / 16 : ℝ) := by
    intro i hi k hk
    have hkThree : (3 : Fin 4) ≠ k := fun hEq =>
      (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 hEq.symm
    have hBound := hub_offDiag_upper_of_same_source_minor (by norm_num : (0 : ℝ) < 32 / 33)
      (hwSelf 3 i hi).2.1
      ⟨by linarith only [(hdTwo k hkThree).1], (hwSelf 3 k hkThree).2.1.2⟩
      (hwSelf 3 k hkThree).2.2
      (local_twoByTwo_minor_le_one hMaxDet hBasis
        (hwSubMem ⟨(3, i), hi⟩) (hwSubMem ⟨(3, k), hkThree⟩) hkThree.symm)
    linarith only [hBound, (hdTwo i hi).1, (hdTwo k hkThree).2]
  -- Round 3: oHi = 1 / 16 -> dHub <= 1 / 100 -> oHi <= 1 / 49
  have hdThree : ∀ (i : Fin 4) (hi : (3 : Fin 4) ≠ i),
      1 - wSub ⟨(3, i), hi⟩ 3 ≤ (1 / 100 : ℝ) ∧ 1 + wSub ⟨(3, i), hi⟩ i ≤ (1 / 100 : ℝ) := by
    intro i hi
    have hS := hRefineHub (by norm_num) hoTwo i hi
    have hA := (hwSelf 3 i hi).2.1.2; have hB := (hwSelf 3 i hi).2.2.1
    exact ⟨by linarith only [hS, hB], by linarith only [hS, hA]⟩
  have hoThree : ∀ (i : Fin 4) (hi : (3 : Fin 4) ≠ i),
      ∀ k ∈ (Finset.univ.erase (3 : Fin 4)).erase i, wSub ⟨(3, i), hi⟩ k ≤ (1 / 49 : ℝ) := by
    intro i hi k hk
    have hkThree : (3 : Fin 4) ≠ k := fun hEq =>
      (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 hEq.symm
    have hBound := hub_offDiag_upper_of_same_source_minor (by norm_num : (0 : ℝ) < 99 / 100)
      (hwSelf 3 i hi).2.1
      ⟨by linarith only [(hdThree k hkThree).1], (hwSelf 3 k hkThree).2.1.2⟩
      (hwSelf 3 k hkThree).2.2
      (local_twoByTwo_minor_le_one hMaxDet hBasis
        (hwSubMem ⟨(3, i), hi⟩) (hwSubMem ⟨(3, k), hkThree⟩) hkThree.symm)
    linarith only [hBound, (hdThree i hi).1, (hdThree k hkThree).2]
  -- Round 4: oHi = 1 / 49 -> dHub <= 1 / 180, and |off| <= 1 / 17 via chain with inner ring!
  have hdFour : ∀ (i : Fin 4) (hi : (3 : Fin 4) ≠ i),
      1 - wSub ⟨(3, i), hi⟩ 3 ≤ (1 / 180 : ℝ) ∧ 1 + wSub ⟨(3, i), hi⟩ i ≤ (1 / 180 : ℝ) := by
    intro i hi
    have hS := hRefineHub (by norm_num) hoThree i hi
    have hA := (hwSelf 3 i hi).2.1.2; have hB := (hwSelf 3 i hi).2.2.1
    exact ⟨by linarith only [hS, hB], by linarith only [hS, hA]⟩
  have hoAbsFour : ∀ (i : Fin 4) (hi : (3 : Fin 4) ≠ i),
      ∀ k ∈ (Finset.univ.erase (3 : Fin 4)).erase i, |wSub ⟨(3, i), hi⟩ k| ≤ (1 / 17 : ℝ) := by
    intro i hi k hk
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    have hkThree : k ≠ 3 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hHiLe : wSub ⟨(3, i), hi⟩ k ≤ (1 / 49 : ℝ) := hoThree i hi k hk
    have hDetChain := (abs_le.mp (local_twoByTwo_minor_le_one hMaxDet hBasis
      (hwSubMem ⟨(3, i), hi⟩) (hwSubMem ⟨(i, k), hki.symm⟩) hki.symm)).2
    have hTarget := (hwSelf 3 i hi).2.2
    have hChainSelf : (19 / 20 : ℝ) ≤ wSub ⟨(i, k), hki.symm⟩ i := by
      linarith only [(hdInner i k hki.symm hi.symm hkThree).1]
    have hChainTarget := (hwSelf i k hki.symm).2.2
    have hProd : 1 - (1 + wSub ⟨(3, i), hi⟩ i) - (1 + wSub ⟨(i, k), hki.symm⟩ k) ≤
        wSub ⟨(3, i), hi⟩ i * wSub ⟨(i, k), hki.symm⟩ k := by
      have hId : wSub ⟨(3, i), hi⟩ i * wSub ⟨(i, k), hki.symm⟩ k -
          (1 - (1 + wSub ⟨(3, i), hi⟩ i) - (1 + wSub ⟨(i, k), hki.symm⟩ k)) =
          (1 + wSub ⟨(3, i), hi⟩ i) * (1 + wSub ⟨(i, k), hki.symm⟩ k) := by ring
      have hMul : 0 ≤ (1 + wSub ⟨(3, i), hi⟩ i) * (1 + wSub ⟨(i, k), hki.symm⟩ k) :=
        mul_nonneg (by linarith only [hTarget.1]) (by linarith only [hChainTarget.1])
      linarith only [hId, hMul]
    have hLoLe : -(1 / 17 : ℝ) ≤ wSub ⟨(3, i), hi⟩ k := by
      by_cases hNeg : wSub ⟨(3, i), hi⟩ k ≤ 0
      · have hMulLe : (19 / 20 : ℝ) * (-wSub ⟨(3, i), hi⟩ k) ≤
            wSub ⟨(i, k), hki.symm⟩ i * (-wSub ⟨(3, i), hi⟩ k) :=
          mul_le_mul_of_nonneg_right hChainSelf (by linarith only [hNeg])
        have hRing : wSub ⟨(i, k), hki.symm⟩ i * (-wSub ⟨(3, i), hi⟩ k) =
            -(wSub ⟨(3, i), hi⟩ k * wSub ⟨(i, k), hki.symm⟩ i) := by ring
        linarith only [hMulLe, hRing, hProd, hDetChain, (hdFour i hi).2,
          (hdInner i k hki.symm hi.symm hkThree).2]
      · linarith only [hNeg]
    exact abs_le.mpr ⟨hLoLe, by linarith only [hHiLe]⟩
  refine ⟨wSub ⟨(3, 0), by decide⟩, wSub ⟨(3, 1), by decide⟩, wSub ⟨(3, 2), by decide⟩,
    hwSubMem _, hwSubMem _, hwSubMem _, hwSubEq _, hwSubEq _, hwSubEq _,
    ⟨(hwSelf 3 0 (by decide)).2.2.1, by linarith only [(hdFour 0 (by decide)).2],
     hoAbsFour 0 (by decide) 1 (by decide), hoAbsFour 0 (by decide) 2 (by decide),
     by linarith only [(hdFour 0 (by decide)).1], (hwSelf 3 0 (by decide)).2.1.2⟩,
    ⟨hoAbsFour 1 (by decide) 0 (by decide),
     (hwSelf 3 1 (by decide)).2.2.1, by linarith only [(hdFour 1 (by decide)).2],
     hoAbsFour 1 (by decide) 2 (by decide),
     by linarith only [(hdFour 1 (by decide)).1], (hwSelf 3 1 (by decide)).2.1.2⟩,
    ⟨hoAbsFour 2 (by decide) 0 (by decide), hoAbsFour 2 (by decide) 1 (by decide),
     (hwSelf 3 2 (by decide)).2.2.1, by linarith only [(hdFour 2 (by decide)).2],
     by linarith only [(hdFour 2 (by decide)).1], (hwSelf 3 2 (by decide)).2.1.2⟩⟩

private lemma high_alpha_small_eps_qk_diff_le
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsLo : 0 ≤ eps) (hepsHi : eps ≤ (1 / 80 : ℝ))
    (halphaLo : (7 / 8 : ℝ) ≤ alpha) (_halphaHi : alpha ≤ 1)
    {yMin w : Fin 4 → ℝ}
    (hyCube : ∀ k : Fin 4, 0 ≤ yMin k ∧ yMin k ≤ 1)
    {r : Fin 4} (hrThree : r ≠ 3)
    (hwTrunc : 0 ≤ ∑ k : Fin 4, w k * (yMin k - c r k))
    (hwThree : (179 / 180 : ℝ) ≤ w 3 ∧ w 3 ≤ 1)
    (hwR : -1 ≤ w r ∧ w r ≤ -(179 / 180 : ℝ))
    (hwOff : ∀ k : Fin 4, k ≠ 3 → k ≠ r → |w k| ≤ (1 / 17 : ℝ)) :
    yMin r - c 3 r ≤ yMin 3 + (1 / 15 : ℝ) := by
  have hThreeTerm : w 3 * (yMin 3 - c r 3) ≤
      yMin 3 - (1 / 2 : ℝ) + (1 / 360 : ℝ) + eps := by
    have hHyThree := hyCube 3
    rw [hc.2.1 r 3 hrThree hrThree]
    have hDecomp : w 3 * (yMin 3 - (1 / 2 - eps)) =
        (yMin 3 - 1 / 2) - (1 - w 3) * (yMin 3 - 1 / 2) + w 3 * eps := by ring
    have hMid : |(1 - w 3) * (yMin 3 - 1 / 2)| ≤ (1 / 180 : ℝ) * (1 / 2 : ℝ) := by
      rw [abs_mul]
      exact mul_le_mul (abs_le.mpr ⟨by linarith only [hwThree.2], by linarith only [hwThree.1]⟩)
        (abs_le.mpr ⟨by linarith only [hHyThree.1], by linarith only [hHyThree.2]⟩)
        (abs_nonneg _) (by norm_num)
    have hEps : w 3 * eps ≤ 1 * eps := mul_le_mul_of_nonneg_right hwThree.2 hepsLo
    linarith only [hDecomp, (abs_le.mp hMid).1, hEps]
  have hRTerm : w r * (yMin r - c r r) ≤ 1 - yMin r := by
    rw [hc.1 r]
    have hHyR := hyCube r
    have hId : w r * (yMin r - 1) = (1 - yMin r) - (1 + w r) * (1 - yMin r) := by ring
    have hNonneg : 0 ≤ (1 + w r) * (1 - yMin r) :=
      mul_nonneg (by linarith only [hwR.1]) (by linarith only [hHyR.2])
    linarith only [hId, hNonneg]
  have hOffTerm : ∀ k : Fin 4, k ≠ 3 → k ≠ r →
      w k * (yMin k - c r k) ≤ (1 / 17 : ℝ) * (41 / 80 : ℝ) := by
    intro k hkThree hkr
    have hHyK := hyCube k
    rw [hc.2.1 r k hkr.symm hrThree]
    have hDiffAbs : |yMin k - (1 / 2 - eps)| ≤ (41 / 80 : ℝ) :=
      abs_le.mpr ⟨by linarith only [hHyK.1, hepsLo], by linarith only [hHyK.2, hepsHi]⟩
    calc w k * (yMin k - (1 / 2 - eps))
        ≤ |w k * (yMin k - (1 / 2 - eps))| := le_abs_self _
      _ = |w k| * |yMin k - (1 / 2 - eps)| := abs_mul _ _
      _ ≤ (1 / 17 : ℝ) * (41 / 80 : ℝ) :=
          mul_le_mul (hwOff k hkThree hkr) hDiffAbs (abs_nonneg _) (by norm_num)
  have hCThreeR : (1 / 2 : ℝ) + (7 / 8 : ℝ) * eps ≤ c 3 r := by
    rw [hc.2.2 r hrThree]; nlinarith only [hepsLo, halphaLo]
  have hEpsDiff : eps - (7 / 8 : ℝ) * eps ≤ (1 / 640 : ℝ) := by linarith only [hepsHi]
  rw [Fin.sum_univ_four] at hwTrunc
  have hrCases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by fin_cases r <;> simp
  rcases hrCases with rfl | rfl | rfl | rfl
  · have hOne := hOffTerm 1 (by decide) (by decide)
    have hTwo := hOffTerm 2 (by decide) (by decide)
    linarith only [hwTrunc, hThreeTerm, hRTerm, hOne, hTwo, hCThreeR, hEpsDiff]
  · have hZero := hOffTerm 0 (by decide) (by decide)
    have hTwo := hOffTerm 2 (by decide) (by decide)
    linarith only [hwTrunc, hThreeTerm, hRTerm, hZero, hTwo, hCThreeR, hEpsDiff]
  · have hZero := hOffTerm 0 (by decide) (by decide)
    have hOne := hOffTerm 1 (by decide) (by decide)
    linarith only [hwTrunc, hThreeTerm, hRTerm, hZero, hOne, hCThreeR, hEpsDiff]
  · exact False.elim (hrThree rfl)

private lemma high_alpha_small_eps_corner_three_bounds
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsLo : 0 ≤ eps) (hepsHi : eps ≤ (1 / 80 : ℝ))
    (halphaLo : (7 / 8 : ℝ) ≤ alpha) (halphaHi : alpha ≤ 1)
    {PointPool PolarPool : Set (Fin 4 → ℝ)}
    (hChords : ∀ k : Fin 4, c k ∈ PointPool ∧ c k - stdBasis k ∈ PointPool)
    (hPolar : ∀ w ∈ PolarPool, ∀ x ∈ PointPool, ∀ y ∈ PointPool,
      |∑ k : Fin 4, w k * (x k - y k)| ≤ 1)
    {u : Fin 4 → ℝ} (huPolar : u ∈ PolarPool)
    (huSupport : ∀ y ∈ PointPool, (∑ k : Fin 4, u k * y k) ≤ ∑ k : Fin 4, u k * c 3 k)
    (huDir : 0 ≤ ∑ k : Fin 4,
      u k * contactQuarterDir c (cornerMaskOfFlags (fun k => decide (k = 3))) k) :
    (∀ k : Fin 4, |u k| ≤ 1) ∧
    0 ≤ u 3 ∧
    (∀ r : Fin 4, r ≠ 3 →
      -((41 / 39 : ℝ) * u 3 + (4 / 39 : ℝ)) ≤ u r ∧ u r ≤ (41 / 39 : ℝ) * u 3 + (4 / 39 : ℝ)) ∧
    -(1 / 10 : ℝ) ≤ u 0 + u 1 + u 2 - u 3 := by
  have huAbs : ∀ k : Fin 4, |u k| ≤ 1 := by
    intro k
    have hPair := hPolar u huPolar (c k) (hChords k).1 (c k - stdBasis k) (hChords k).2
    have hSimp : (∑ r : Fin 4, u r * (c k r - (c k - stdBasis k) r)) = u k := by
      fin_cases k <;> simp [stdBasis]
    rwa [hSimp] at hPair
  have huThree : 0 ≤ u 3 := by
    have hBase := huSupport (c 3 - stdBasis 3) (hChords 3).2
    simp only [Fin.sum_univ_four, Pi.sub_apply, stdBasis, Fin.isValue, ↓reduceIte] at hBase
    norm_num at hBase; linarith only [hBase]
  have huDom : ∀ r : Fin 4, r ≠ 3 →
      -((41 / 39 : ℝ) * u 3 + (4 / 39 : ℝ)) ≤ u r ∧ u r ≤ (41 / 39 : ℝ) * u 3 + (4 / 39 : ℝ) := by
    intro r hrThree
    have hUpper := huSupport (c r) (hChords r).1
    have hLower := huSupport (c r - stdBasis r) (hChords r).2
    have hOffDiff : ∀ k : Fin 4, k ≠ 3 → k ≠ r →
        |u k * (1 / 2 - eps) - u k * (1 / 2 + alpha * eps)| ≤ (1 / 40 : ℝ) := by
      intro k _ _
      have hSub : |u k * (1 / 2 - eps) - u k * (1 / 2 + alpha * eps)| =
          |(1 + alpha) * eps| * |u k| := by
        rw [show u k * (1 / 2 - eps) - u k * (1 / 2 + alpha * eps) =
          -((1 + alpha) * eps) * u k by ring, abs_mul, abs_neg]
      rw [hSub, abs_of_nonneg (by nlinarith only [hepsLo, halphaLo])]
      calc (1 + alpha) * eps * |u k| ≤ (1 / 40 : ℝ) * 1 :=
            mul_le_mul (by nlinarith only [hepsLo, hepsHi, halphaLo, halphaHi])
              (huAbs k) (abs_nonneg _) (by norm_num)
        _ = (1 / 40 : ℝ) := mul_one _
    have hAlphaEps : 0 ≤ alpha * eps ∧ alpha * eps ≤ (1 / 80 : ℝ) :=
      ⟨by nlinarith only [hepsLo, halphaLo], by nlinarith only [hepsLo, hepsHi, halphaLo, halphaHi]⟩
    have hrCases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by fin_cases r <;> simp
    rcases hrCases with rfl | rfl | rfl | rfl
    · simp only [Fin.sum_univ_four, Pi.sub_apply, stdBasis, Fin.isValue, ↓reduceIte] at hUpper hLower
      norm_num at hUpper hLower
      rw [hc.1 0, hc.1 3, hc.2.1 0 1 (by decide) (by decide), hc.2.1 0 2 (by decide) (by decide),
        hc.2.1 0 3 (by decide) (by decide), hc.2.2 0 (by decide), hc.2.2 1 (by decide),
        hc.2.2 2 (by decide)] at hUpper hLower
      have hA := abs_le.mp (hOffDiff 1 (by decide) (by decide))
      have hB := abs_le.mp (hOffDiff 2 (by decide) (by decide))
      have hUZeroAbs := abs_le.mp (huAbs 0)
      constructor
      · nlinarith only [hLower, hA.1, hA.2, hB.1, hB.2, hUZeroAbs.1, hUZeroAbs.2, huThree, hepsLo, hepsHi, hAlphaEps.1, hAlphaEps.2]
      · nlinarith only [hUpper, hA.1, hA.2, hB.1, hB.2, hUZeroAbs.1, hUZeroAbs.2, huThree, hepsLo, hepsHi, hAlphaEps.1, hAlphaEps.2]
    · simp only [Fin.sum_univ_four, Pi.sub_apply, stdBasis, Fin.isValue, ↓reduceIte] at hUpper hLower
      norm_num at hUpper hLower
      rw [hc.1 1, hc.1 3, hc.2.1 1 0 (by decide) (by decide), hc.2.1 1 2 (by decide) (by decide),
        hc.2.1 1 3 (by decide) (by decide), hc.2.2 0 (by decide), hc.2.2 1 (by decide),
        hc.2.2 2 (by decide)] at hUpper hLower
      have hA := abs_le.mp (hOffDiff 0 (by decide) (by decide))
      have hB := abs_le.mp (hOffDiff 2 (by decide) (by decide))
      have hUOneAbs := abs_le.mp (huAbs 1)
      constructor
      · nlinarith only [hLower, hA.1, hA.2, hB.1, hB.2, hUOneAbs.1, hUOneAbs.2, huThree, hepsLo, hepsHi, hAlphaEps.1, hAlphaEps.2]
      · nlinarith only [hUpper, hA.1, hA.2, hB.1, hB.2, hUOneAbs.1, hUOneAbs.2, huThree, hepsLo, hepsHi, hAlphaEps.1, hAlphaEps.2]
    · simp only [Fin.sum_univ_four, Pi.sub_apply, stdBasis, Fin.isValue, ↓reduceIte] at hUpper hLower
      norm_num at hUpper hLower
      rw [hc.1 2, hc.1 3, hc.2.1 2 0 (by decide) (by decide), hc.2.1 2 1 (by decide) (by decide),
        hc.2.1 2 3 (by decide) (by decide), hc.2.2 0 (by decide), hc.2.2 1 (by decide),
        hc.2.2 2 (by decide)] at hUpper hLower
      have hA := abs_le.mp (hOffDiff 0 (by decide) (by decide))
      have hB := abs_le.mp (hOffDiff 1 (by decide) (by decide))
      have hUTwoAbs := abs_le.mp (huAbs 2)
      constructor
      · nlinarith only [hLower, hA.1, hA.2, hB.1, hB.2, hUTwoAbs.1, hUTwoAbs.2, huThree, hepsLo, hepsHi, hAlphaEps.1, hAlphaEps.2]
      · nlinarith only [hUpper, hA.1, hA.2, hB.1, hB.2, hUTwoAbs.1, hUTwoAbs.2, huThree, hepsLo, hepsHi, hAlphaEps.1, hAlphaEps.2]
    · exact False.elim (hrThree rfl)
  have hCent : ∀ r : Fin 4, |contactCentroid c r - 1 / 2| ≤ (3 / 320 : ℝ) := by
    intro r
    fin_cases r
    · dsimp [contactCentroid, stdBasis]; simp only [Fin.sum_univ_four, Fin.isValue]
      rw [hc.1 0, hc.2.1 1 0 (by decide) (by decide), hc.2.1 2 0 (by decide) (by decide),
        hc.2.2 0 (by decide)]; norm_num; rw [abs_le]
      exact ⟨by nlinarith only [hepsLo, hepsHi, halphaLo, halphaHi],
             by nlinarith only [hepsLo, hepsHi, halphaLo, halphaHi]⟩
    · dsimp [contactCentroid, stdBasis]; simp only [Fin.sum_univ_four, Fin.isValue]
      rw [hc.2.1 0 1 (by decide) (by decide), hc.1 1, hc.2.1 2 1 (by decide) (by decide),
        hc.2.2 1 (by decide)]; norm_num; rw [abs_le]
      exact ⟨by nlinarith only [hepsLo, hepsHi, halphaLo, halphaHi],
             by nlinarith only [hepsLo, hepsHi, halphaLo, halphaHi]⟩
    · dsimp [contactCentroid, stdBasis]; simp only [Fin.sum_univ_four, Fin.isValue]
      rw [hc.2.1 0 2 (by decide) (by decide), hc.2.1 1 2 (by decide) (by decide), hc.1 2,
        hc.2.2 2 (by decide)]; norm_num; rw [abs_le]
      exact ⟨by nlinarith only [hepsLo, hepsHi, halphaLo, halphaHi],
             by nlinarith only [hepsLo, hepsHi, halphaLo, halphaHi]⟩
    · dsimp [contactCentroid, stdBasis]; simp only [Fin.sum_univ_four, Fin.isValue]
      rw [hc.2.1 0 3 (by decide) (by decide), hc.2.1 1 3 (by decide) (by decide),
        hc.2.1 2 3 (by decide) (by decide), hc.1 3]; norm_num; rw [abs_le]
      exact ⟨by nlinarith only [hepsLo, hepsHi, halphaLo, halphaHi],
             by nlinarith only [hepsLo, hepsHi, halphaLo, halphaHi]⟩
  have huCone : -(1 / 10 : ℝ) ≤ u 0 + u 1 + u 2 - u 3 := by
    let flagThree : Fin 4 → Bool := fun k => decide (k = 3)
    have hTerm : ∀ r : Fin 4,
        u r * contactQuarterDir c (cornerMaskOfFlags flagThree) r ≤
          (3 / 320 : ℝ) + u r * (1 / 2 - if flagThree r then 7 / 8 else 1 / 8) := by
      intro r
      have hP : |u r * (contactCentroid c r - 1 / 2)| ≤ (3 / 320 : ℝ) := by
        rw [abs_mul]
        calc |u r| * |contactCentroid c r - 1 / 2| ≤ 1 * (3 / 320 : ℝ) :=
              mul_le_mul (huAbs r) (hCent r) (abs_nonneg _) zero_le_one
          _ = (3 / 320 : ℝ) := one_mul _
      have hEq : u r * contactQuarterDir c (cornerMaskOfFlags flagThree) r =
          u r * (contactCentroid c r - 1 / 2) +
          u r * (1 / 2 - if flagThree r then 7 / 8 else 1 / 8) := by
        rw [contactQuarterDir_cornerMask]; ring
      linarith only [(abs_le.mp hP).2, hEq]
    have hZ := hTerm 0; have hO := hTerm 1; have hTw := hTerm 2; have hTh := hTerm 3
    dsimp [flagThree] at hZ hO hTw hTh; norm_num at hZ hO hTw hTh
    rw [Fin.sum_univ_four] at huDir
    linarith only [huDir, hZ, hO, hTw, hTh]
  exact ⟨huAbs, huThree, huDom, huCone⟩

private lemma high_alpha_four_var_small_contradiction {uZero uOne uTwo uThree : ℝ}
    (_huThree : 0 ≤ uThree)
    (_hDomZeroLo : -((41 / 39 : ℝ) * uThree + 4 / 39) ≤ uZero)
    (hDomZeroHi : uZero ≤ (41 / 39 : ℝ) * uThree + 4 / 39)
    (_hDomOneLo : -((41 / 39 : ℝ) * uThree + 4 / 39) ≤ uOne)
    (_hDomOneHi : uOne ≤ (41 / 39 : ℝ) * uThree + 4 / 39)
    (hDomTwoLo : -((41 / 39 : ℝ) * uThree + 4 / 39) ≤ uTwo)
    (_hDomTwoHi : uTwo ≤ (41 / 39 : ℝ) * uThree + 4 / 39)
    (hCone : -(1 / 10 : ℝ) ≤ uZero + uOne + uTwo - uThree)
    (hActive : max uZero 0 + max uOne 0 + max uTwo 0 + uThree ≤ (6 / 5 : ℝ))
    (hComb : 1 ≤ uThree +
      (41 / 80 : ℝ) * (max uZero 0 + max uOne 0 + max uTwo 0) +
      (19 / 60 : ℝ) * (max (-uZero) 0 + max (-uOne) 0 + max (-uTwo) 0)) :
    False := by
  rcases le_total 0 uZero with hZero | hZero
  · obtain ⟨pZero, nZero⟩ := (local_posPart_add_negPart uZero).1 hZero
    rw [pZero] at hActive hComb; rw [nZero] at hComb
    rcases le_total 0 uOne with hOne | hOne
    · obtain ⟨pOne, nOne⟩ := (local_posPart_add_negPart uOne).1 hOne
      rw [pOne] at hActive hComb; rw [nOne] at hComb
      rcases le_total 0 uTwo with hTwo | hTwo
      · obtain ⟨pTwo, nTwo⟩ := (local_posPart_add_negPart uTwo).1 hTwo
        rw [pTwo] at hActive hComb; rw [nTwo] at hComb; linarith
      · obtain ⟨pTwo, nTwo⟩ := (local_posPart_add_negPart uTwo).2 hTwo
        rw [pTwo] at hActive hComb; rw [nTwo] at hComb; linarith
    · obtain ⟨pOne, nOne⟩ := (local_posPart_add_negPart uOne).2 hOne
      rw [pOne] at hActive hComb; rw [nOne] at hComb
      rcases le_total 0 uTwo with hTwo | hTwo
      · obtain ⟨pTwo, nTwo⟩ := (local_posPart_add_negPart uTwo).1 hTwo
        rw [pTwo] at hActive hComb; rw [nTwo] at hComb; linarith
      · obtain ⟨pTwo, nTwo⟩ := (local_posPart_add_negPart uTwo).2 hTwo
        rw [pTwo] at hActive hComb; rw [nTwo] at hComb; linarith
  · obtain ⟨pZero, nZero⟩ := (local_posPart_add_negPart uZero).2 hZero
    rw [pZero] at hActive hComb; rw [nZero] at hComb
    rcases le_total 0 uOne with hOne | hOne
    · obtain ⟨pOne, nOne⟩ := (local_posPart_add_negPart uOne).1 hOne
      rw [pOne] at hActive hComb; rw [nOne] at hComb
      rcases le_total 0 uTwo with hTwo | hTwo
      · obtain ⟨pTwo, nTwo⟩ := (local_posPart_add_negPart uTwo).1 hTwo
        rw [pTwo] at hActive hComb; rw [nTwo] at hComb; linarith
      · obtain ⟨pTwo, nTwo⟩ := (local_posPart_add_negPart uTwo).2 hTwo
        rw [pTwo] at hActive hComb; rw [nTwo] at hComb; linarith
    · obtain ⟨pOne, nOne⟩ := (local_posPart_add_negPart uOne).2 hOne
      rw [pOne] at hActive hComb; rw [nOne] at hComb
      rcases le_total 0 uTwo with hTwo | hTwo
      · obtain ⟨pTwo, nTwo⟩ := (local_posPart_add_negPart uTwo).1 hTwo
        rw [pTwo] at hActive hComb; rw [nTwo] at hComb; linarith
      · obtain ⟨pTwo, nTwo⟩ := (local_posPart_add_negPart uTwo).2 hTwo
        rw [pTwo] at hActive hComb; rw [nTwo] at hComb; linarith

private lemma high_alpha_four_var_large_contradiction {uZero uOne uTwo uThree : ℝ}
    (_huThree : 0 ≤ uThree)
    (hDomZeroLo : -((41 / 39 : ℝ) * uThree + 4 / 39) ≤ uZero)
    (hDomZeroHi : uZero ≤ (41 / 39 : ℝ) * uThree + 4 / 39)
    (hDomOneLo : -((41 / 39 : ℝ) * uThree + 4 / 39) ≤ uOne)
    (hDomOneHi : uOne ≤ (41 / 39 : ℝ) * uThree + 4 / 39)
    (hDomTwoLo : -((41 / 39 : ℝ) * uThree + 4 / 39) ≤ uTwo)
    (hDomTwoHi : uTwo ≤ (41 / 39 : ℝ) * uThree + 4 / 39)
    (hCone : -(1 / 10 : ℝ) ≤ uZero + uOne + uTwo - uThree)
    (hActive : max uZero 0 + max uOne 0 + max uTwo 0 + uThree ≤ (6 / 5 : ℝ))
    (hComb : 1 ≤ (3 / 4 : ℝ) * uThree +
      (41 / 80 : ℝ) * (max uZero 0 + max uOne 0 + max uTwo 0) +
      (1 / 2 : ℝ) * (max (-uZero) 0 + max (-uOne) 0 + max (-uTwo) 0)) :
    False := by
  rcases le_total 0 uZero with hZero | hZero
  · obtain ⟨pZero, nZero⟩ := (local_posPart_add_negPart uZero).1 hZero
    rw [pZero] at hActive hComb; rw [nZero] at hComb
    rcases le_total 0 uOne with hOne | hOne
    · obtain ⟨pOne, nOne⟩ := (local_posPart_add_negPart uOne).1 hOne
      rw [pOne] at hActive hComb; rw [nOne] at hComb
      rcases le_total 0 uTwo with hTwo | hTwo
      · obtain ⟨pTwo, nTwo⟩ := (local_posPart_add_negPart uTwo).1 hTwo
        rw [pTwo] at hActive hComb; rw [nTwo] at hComb; linarith
      · obtain ⟨pTwo, nTwo⟩ := (local_posPart_add_negPart uTwo).2 hTwo
        rw [pTwo] at hActive hComb; rw [nTwo] at hComb; linarith
    · obtain ⟨pOne, nOne⟩ := (local_posPart_add_negPart uOne).2 hOne
      rw [pOne] at hActive hComb; rw [nOne] at hComb
      rcases le_total 0 uTwo with hTwo | hTwo
      · obtain ⟨pTwo, nTwo⟩ := (local_posPart_add_negPart uTwo).1 hTwo
        rw [pTwo] at hActive hComb; rw [nTwo] at hComb; linarith
      · obtain ⟨pTwo, nTwo⟩ := (local_posPart_add_negPart uTwo).2 hTwo
        rw [pTwo] at hActive hComb; rw [nTwo] at hComb; linarith
  · obtain ⟨pZero, nZero⟩ := (local_posPart_add_negPart uZero).2 hZero
    rw [pZero] at hActive hComb; rw [nZero] at hComb
    rcases le_total 0 uOne with hOne | hOne
    · obtain ⟨pOne, nOne⟩ := (local_posPart_add_negPart uOne).1 hOne
      rw [pOne] at hActive hComb; rw [nOne] at hComb
      rcases le_total 0 uTwo with hTwo | hTwo
      · obtain ⟨pTwo, nTwo⟩ := (local_posPart_add_negPart uTwo).1 hTwo
        rw [pTwo] at hActive hComb; rw [nTwo] at hComb; linarith
      · obtain ⟨pTwo, nTwo⟩ := (local_posPart_add_negPart uTwo).2 hTwo
        rw [pTwo] at hActive hComb; rw [nTwo] at hComb; linarith
    · obtain ⟨pOne, nOne⟩ := (local_posPart_add_negPart uOne).2 hOne
      rw [pOne] at hActive hComb; rw [nOne] at hComb
      rcases le_total 0 uTwo with hTwo | hTwo
      · obtain ⟨pTwo, nTwo⟩ := (local_posPart_add_negPart uTwo).1 hTwo
        rw [pTwo] at hActive hComb; rw [nTwo] at hComb; linarith
      · obtain ⟨pTwo, nTwo⟩ := (local_posPart_add_negPart uTwo).2 hTwo
        rw [pTwo] at hActive hComb; rw [nTwo] at hComb; linarith

/-- **`corner_3` + Hub `6`-Pair + Inner-Ring Coupled Polar Contradiction (`0 ≤ eps ≤ 1 / 80`, `7 / 8 ≤ alpha ≤ 1`)**:
Refutes `HasSubcaseTwoBPolarCertificate c` on the high-`alpha` edge of the `3`-vs-`1` cone `3.2×`
beyond the `< 1 / 256` symmetric midpoint hypercube. -/
theorem not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_high_alpha_small_eps
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsLo : 0 ≤ eps) (hepsHi : eps ≤ (1 / 80 : ℝ))
    (halphaLo : (7 / 8 : ℝ) ≤ alpha) (halphaHi : alpha ≤ 1) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  rintro ⟨_, _, _, PointPool, PolarPool, hCube, hChords, hPolar, hMaxDet, hBasis,
    hPairs, hBlocks⟩
  obtain ⟨wThreeZero, wThreeOne, wThreeTwo, hwMemZero, hwMemOne, hwMemTwo,
    hwEqZero, hwEqOne, hwEqTwo, hBZero, hBOne, hBTwo⟩ :=
    high_alpha_small_eps_hub_pinching hc hepsLo hepsHi halphaLo halphaHi
      hChords hPolar hMaxDet hBasis hPairs
  obtain ⟨u, huPolar, yMin, hyMinMem, huSupport, huDir, huWidth⟩ :=
    hBlocks 3 (cornerMaskOfFlags (fun k => decide (k = 3)))
  obtain ⟨_, huThree, huDom, huCone⟩ :=
    high_alpha_small_eps_corner_three_bounds hc hepsLo hepsHi halphaLo halphaHi
      hChords hPolar huPolar huSupport huDir
  have hCofRaw := threeVsOne_corner_three_active_positive_sum_le hMaxDet hBasis
    (μ := 179 / 180) (β := 1 / 17) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hwMemZero hwMemOne hwMemTwo huPolar huThree hBZero hBOne hBTwo
  have hActiveNonneg : 0 ≤ max (u 0) 0 + max (u 1) 0 + max (u 2) 0 + u 3 := by
    have hZ : 0 ≤ max (u 0) 0 := le_max_right _ _
    have hO : 0 ≤ max (u 1) 0 := le_max_right _ _
    have hTw : 0 ≤ max (u 2) 0 := le_max_right _ _
    linarith only [hZ, hO, hTw, huThree]
  have hActiveLe : max (u 0) 0 + max (u 1) 0 + max (u 2) 0 + u 3 ≤ (6 / 5 : ℝ) := by
    have hCofGe : (5 / 6 : ℝ) ≤ (179 / 180 : ℝ) ^ 3 - 3 * (1 / 17 : ℝ) ^ 2 - 2 * (1 / 17 : ℝ) := by
      norm_num
    have hMul := mul_le_mul_of_nonneg_right hCofGe hActiveNonneg
    linarith only [hMul, hCofRaw]
  have hyCube : ∀ k : Fin 4, 0 ≤ yMin k ∧ yMin k ≤ 1 := hCube yMin hyMinMem
  have hQKZero : yMin 0 - c 3 0 ≤ yMin 3 + (1 / 15 : ℝ) :=
    high_alpha_small_eps_qk_diff_le hc hepsLo hepsHi halphaLo halphaHi hyCube (by decide)
      (polar_witness_cross_truncation hChords hPolar hwMemZero hwEqZero hyMinMem)
      ⟨hBZero.2.2.2.2.1, hBZero.2.2.2.2.2⟩ ⟨hBZero.1, hBZero.2.1⟩
      (fun k hkTh hkZ => by
        fin_cases k
        · exact False.elim (hkZ rfl)
        · exact hBZero.2.2.1
        · exact hBZero.2.2.2.1
        · exact False.elim (hkTh rfl))
  have hQKOne : yMin 1 - c 3 1 ≤ yMin 3 + (1 / 15 : ℝ) :=
    high_alpha_small_eps_qk_diff_le hc hepsLo hepsHi halphaLo halphaHi hyCube (by decide)
      (polar_witness_cross_truncation hChords hPolar hwMemOne hwEqOne hyMinMem)
      ⟨hBOne.2.2.2.2.1, hBOne.2.2.2.2.2⟩ ⟨hBOne.2.1, hBOne.2.2.1⟩
      (fun k hkTh hkO => by
        fin_cases k
        · exact hBOne.1
        · exact False.elim (hkO rfl)
        · exact hBOne.2.2.2.1
        · exact False.elim (hkTh rfl))
  have hQKTwo : yMin 2 - c 3 2 ≤ yMin 3 + (1 / 15 : ℝ) :=
    high_alpha_small_eps_qk_diff_le hc hepsLo hepsHi halphaLo halphaHi hyCube (by decide)
      (polar_witness_cross_truncation hChords hPolar hwMemTwo hwEqTwo hyMinMem)
      ⟨hBTwo.2.2.2.2.1, hBTwo.2.2.2.2.2⟩ ⟨hBTwo.2.2.1, hBTwo.2.2.2.1⟩
      (fun k hkTh hkTw => by
        fin_cases k
        · exact hBTwo.1
        · exact hBTwo.2.1
        · exact False.elim (hkTw rfl)
        · exact False.elim (hkTh rfl))
  have hDiffThree : ∀ r : Fin 4, r ≠ 3 →
      -(1 / 2 : ℝ) ≤ c 3 r - yMin r ∧ c 3 r - yMin r ≤ (41 / 80 : ℝ) := by
    intro r hrTh
    rw [hc.2.2 r hrTh]
    have hY := hyCube r
    exact ⟨by nlinarith only [hepsLo, halphaLo, hY.2],
           by nlinarith only [hepsLo, hepsHi, halphaLo, halphaHi, hY.1]⟩
  obtain ⟨hDZLo, hDZHi⟩ := huDom 0 (by decide)
  obtain ⟨hDOLo, hDOHi⟩ := huDom 1 (by decide)
  obtain ⟨hDTwLo, hDTwHi⟩ := huDom 2 (by decide)
  have hBndZ := hDiffThree 0 (by decide)
  have hBndO := hDiffThree 1 (by decide)
  have hBndTw := hDiffThree 2 (by decide)
  have hyThreeB := hyCube 3
  rw [Fin.sum_univ_four, hc.1 3] at huWidth
  rcases le_total (yMin 3) (1 / 4 : ℝ) with hySmall | hyLarge
  · have hThreeTerm : u 3 * (1 - yMin 3) ≤ u 3 := by nlinarith only [huThree, hyThreeB.1]
    have hTZ : u 0 * (c 3 0 - yMin 0) ≤
        (41 / 80 : ℝ) * max (u 0) 0 + (19 / 60 : ℝ) * max (-u 0) 0 := by
      rcases le_total 0 (u 0) with hP | hN
      · rw [max_eq_left hP, max_eq_right (by linarith only [hP])]; nlinarith only [hP, hBndZ.2]
      · rw [max_eq_right hN, max_eq_left (by linarith only [hN])]
        nlinarith only [hN, hQKZero, hySmall]
    have hTO : u 1 * (c 3 1 - yMin 1) ≤
        (41 / 80 : ℝ) * max (u 1) 0 + (19 / 60 : ℝ) * max (-u 1) 0 := by
      rcases le_total 0 (u 1) with hP | hN
      · rw [max_eq_left hP, max_eq_right (by linarith only [hP])]; nlinarith only [hP, hBndO.2]
      · rw [max_eq_right hN, max_eq_left (by linarith only [hN])]
        nlinarith only [hN, hQKOne, hySmall]
    have hTTw : u 2 * (c 3 2 - yMin 2) ≤
        (41 / 80 : ℝ) * max (u 2) 0 + (19 / 60 : ℝ) * max (-u 2) 0 := by
      rcases le_total 0 (u 2) with hP | hN
      · rw [max_eq_left hP, max_eq_right (by linarith only [hP])]; nlinarith only [hP, hBndTw.2]
      · rw [max_eq_right hN, max_eq_left (by linarith only [hN])]
        nlinarith only [hN, hQKTwo, hySmall]
    have hComb : 1 ≤ u 3 +
        (41 / 80 : ℝ) * (max (u 0) 0 + max (u 1) 0 + max (u 2) 0) +
        (19 / 60 : ℝ) * (max (-u 0) 0 + max (-u 1) 0 + max (-u 2) 0) := by
      linarith only [huWidth, hThreeTerm, hTZ, hTO, hTTw]
    exact high_alpha_four_var_small_contradiction huThree hDZLo hDZHi hDOLo hDOHi hDTwLo hDTwHi
      huCone hActiveLe hComb
  · have hThreeTerm : u 3 * (1 - yMin 3) ≤ (3 / 4 : ℝ) * u 3 := by
      nlinarith only [huThree, hyLarge]
    have hTZ : u 0 * (c 3 0 - yMin 0) ≤
        (41 / 80 : ℝ) * max (u 0) 0 + (1 / 2 : ℝ) * max (-u 0) 0 := by
      rcases le_total 0 (u 0) with hP | hN
      · rw [max_eq_left hP, max_eq_right (by linarith only [hP])]; nlinarith only [hP, hBndZ.2]
      · rw [max_eq_right hN, max_eq_left (by linarith only [hN])]; nlinarith only [hN, hBndZ.1]
    have hTO : u 1 * (c 3 1 - yMin 1) ≤
        (41 / 80 : ℝ) * max (u 1) 0 + (1 / 2 : ℝ) * max (-u 1) 0 := by
      rcases le_total 0 (u 1) with hP | hN
      · rw [max_eq_left hP, max_eq_right (by linarith only [hP])]; nlinarith only [hP, hBndO.2]
      · rw [max_eq_right hN, max_eq_left (by linarith only [hN])]; nlinarith only [hN, hBndO.1]
    have hTTw : u 2 * (c 3 2 - yMin 2) ≤
        (41 / 80 : ℝ) * max (u 2) 0 + (1 / 2 : ℝ) * max (-u 2) 0 := by
      rcases le_total 0 (u 2) with hP | hN
      · rw [max_eq_left hP, max_eq_right (by linarith only [hP])]; nlinarith only [hP, hBndTw.2]
      · rw [max_eq_right hN, max_eq_left (by linarith only [hN])]; nlinarith only [hN, hBndTw.1]
    have hComb : 1 ≤ (3 / 4 : ℝ) * u 3 +
        (41 / 80 : ℝ) * (max (u 0) 0 + max (u 1) 0 + max (u 2) 0) +
        (1 / 2 : ℝ) * (max (-u 0) 0 + max (-u 1) 0 + max (-u 2) 0) := by
      linarith only [huWidth, hThreeTerm, hTZ, hTO, hTTw]
    exact high_alpha_four_var_large_contradiction huThree hDZLo hDZHi hDOLo hDOHi hDTwLo hDTwHi
      huCone hActiveLe hComb

/-- Unconditional `H_4 ≤ 91` corollary of `not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_high_alpha_small_eps`. -/
theorem coveredBySmallerHomothets_ninety_one_of_threeVsOne_high_alpha_small_eps
    {K : Set (Fin 4 → ℝ)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hcube : ∀ x ∈ K, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    (hMaxDet : ∀ w : Fin 4 → (Fin 4 → ℝ), (∀ r, w r ∈ DiffPolar K) → |(Matrix.of w).det| ≤ 1)
    {a : Fin 4 → (Fin 4 → ℝ)} (ha : ∀ k : Fin 4, a k ∈ K ∧ a k + stdBasis k ∈ K)
    (hLower : ∀ k : Fin 4, ¬ IsExceptionalFacet K (fun _ => 1) k 0)
    {c : Fin 4 → (Fin 4 → ℝ)} {ε : Fin 4 → ℝ} {eps alpha : ℝ}
    (hcMem : ∀ j : Fin 4, c j ∈ K)
    (hcRel : ∀ j : Fin 4, ∀ k : Fin 4, k ≠ j → 0 < c j k ∧ c j k < 1)
    (hcUniq : ∀ j : Fin 4, ∀ y ∈ K, y j = 1 → y = c j)
    (hεPos : ∀ j : Fin 4, 0 < ε j)
    (hεCone : ∀ j : Fin 4, ∀ y ∈ K, ε j * ‖y - c j‖ ≤ |y j - 1|)
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsLo : 0 ≤ eps) (hepsHi : eps ≤ (1 / 80 : ℝ))
    (halphaLo : (7 / 8 : ℝ) ≤ alpha) (halphaHi : alpha ≤ 1) :
    CoveredBySmallerHomothets K 91 :=
  coveredBySmallerHomothets_ninety_one_of_not_symmetricGroupPolarCertificate
    hcomp hconv hint hcube hMaxDet ha hLower hcMem hc.1 hcRel hcUniq hεPos hεCone
    (fun hSym => not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_high_alpha_small_eps
      hc hepsLo hepsHi halphaLo halphaHi (hasSubcaseTwoBPolarCertificate_of_symmetricGroup hSym))

/-! ## Section 4: `S_3`-Symmetric `diagFace` Triplet & Hub-`diagFace` Average Determinant Obstruction -/

/-- Canonical Quarter-Grid index `.diagFace 1 false false`: `[0, 0] × [1/4, 3/4] × [0, 0] × [1/4, 3/4]`,
whose `S_3` coordinate-permutation orbit under `{refl, swap 0 1, swap 1 2}` fixes source tip `3`
and generates the symmetric triple of tip-`3` central diagonal-face directions. -/
def diagFaceTipThreeOneIndex : Fin 88 :=
  indexToFin88 (.diagFace 1 false false)

theorem threeVsOne_diagFace_direction_one {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha) :
    contactQuarterDir c diagFaceTipThreeOneIndex 0 = 1 / 2 - (1 - alpha) * eps / 2 ∧
    contactQuarterDir c diagFaceTipThreeOneIndex 1 = alpha * eps / 2 ∧
    contactQuarterDir c diagFaceTipThreeOneIndex 2 = 1 / 2 - (1 - alpha) * eps / 2 ∧
    contactQuarterDir c diagFaceTipThreeOneIndex 3 = -eps / 2 := by
  dsimp [contactQuarterDir, diagFaceTipThreeOneIndex, symmetricQuarterBox]
  rw [fin88ToIndex_indexToFin88]
  simp only [Fin.sum_univ_four, Fin.isValue, QBox.width, QBox.center,
    quarterBox, cyclicOffset, endPtSeg, stdBasis]
  norm_num
  rw [hc.1 1, hc.1 3, hc.2.1 1 0 (by decide) (by decide), hc.2.1 1 2 (by decide) (by decide),
    hc.2.1 1 3 (by decide) (by decide), hc.2.2 0 (by decide), hc.2.2 1 (by decide),
    hc.2.2 2 (by decide)]
  exact ⟨by ring, by ring, by ring, by ring⟩

theorem threeVsOne_diagFace_direction_zero {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha) :
    permutedQuarterDir (Equiv.swap (0 : Fin 4) 1) c diagFaceTipThreeOneIndex 0 =
      alpha * eps / 2 ∧
    permutedQuarterDir (Equiv.swap (0 : Fin 4) 1) c diagFaceTipThreeOneIndex 1 =
      1 / 2 - (1 - alpha) * eps / 2 ∧
    permutedQuarterDir (Equiv.swap (0 : Fin 4) 1) c diagFaceTipThreeOneIndex 2 =
      1 / 2 - (1 - alpha) * eps / 2 ∧
    permutedQuarterDir (Equiv.swap (0 : Fin 4) 1) c diagFaceTipThreeOneIndex 3 =
      -eps / 2 := by
  dsimp [permutedQuarterDir]
  simp only [coordPermLinearEquiv_symm_apply, Equiv.symm_swap]
  have hZ : Equiv.swap (0 : Fin 4) 1 0 = 1 := by decide
  have hO : Equiv.swap (0 : Fin 4) 1 1 = 0 := by decide
  have hTw : Equiv.swap (0 : Fin 4) 1 2 = 2 := by decide
  have hTh : Equiv.swap (0 : Fin 4) 1 3 = 3 := by decide
  rw [hZ, hO, hTw, hTh]
  dsimp [contactQuarterDir, permutedContactMatrix, diagFaceTipThreeOneIndex, symmetricQuarterBox]
  rw [fin88ToIndex_indexToFin88]
  simp only [Fin.sum_univ_four, Fin.isValue, QBox.width, QBox.center,
    quarterBox, cyclicOffset, endPtSeg, stdBasis]
  norm_num
  rw [hTw, hTh, hc.1 0, hc.1 3, hc.2.1 0 1 (by decide) (by decide),
    hc.2.1 0 2 (by decide) (by decide), hc.2.1 0 3 (by decide) (by decide),
    hc.2.2 0 (by decide), hc.2.2 1 (by decide), hc.2.2 2 (by decide)]
  exact ⟨by ring, by ring, by ring, by ring⟩

theorem threeVsOne_diagFace_direction_two {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha) :
    permutedQuarterDir (Equiv.swap (1 : Fin 4) 2) c diagFaceTipThreeOneIndex 0 =
      1 / 2 - (1 - alpha) * eps / 2 ∧
    permutedQuarterDir (Equiv.swap (1 : Fin 4) 2) c diagFaceTipThreeOneIndex 1 =
      1 / 2 - (1 - alpha) * eps / 2 ∧
    permutedQuarterDir (Equiv.swap (1 : Fin 4) 2) c diagFaceTipThreeOneIndex 2 =
      alpha * eps / 2 ∧
    permutedQuarterDir (Equiv.swap (1 : Fin 4) 2) c diagFaceTipThreeOneIndex 3 =
      -eps / 2 := by
  dsimp [permutedQuarterDir]
  simp only [coordPermLinearEquiv_symm_apply, Equiv.symm_swap]
  have hZ : Equiv.swap (1 : Fin 4) 2 0 = 0 := by decide
  have hO : Equiv.swap (1 : Fin 4) 2 1 = 2 := by decide
  have hTw : Equiv.swap (1 : Fin 4) 2 2 = 1 := by decide
  have hTh : Equiv.swap (1 : Fin 4) 2 3 = 3 := by decide
  rw [hZ, hO, hTw, hTh]
  dsimp [contactQuarterDir, permutedContactMatrix, diagFaceTipThreeOneIndex, symmetricQuarterBox]
  rw [fin88ToIndex_indexToFin88]
  simp only [Fin.sum_univ_four, Fin.isValue, QBox.width, QBox.center,
    quarterBox, cyclicOffset, endPtSeg, stdBasis]
  norm_num
  rw [hZ, hTh, hc.1 2, hc.1 3, hc.2.1 2 0 (by decide) (by decide),
    hc.2.1 2 1 (by decide) (by decide), hc.2.1 2 3 (by decide) (by decide),
    hc.2.2 0 (by decide), hc.2.2 1 (by decide), hc.2.2 2 (by decide)]
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- Fourth-row linearity of `4 × 4` determinants across the `S_3` `diagFace` blocker triple. -/
theorem threeVsOne_hub_diagFace_avg_cofactor_eq
    (rZero rOne rTwo uZero uOne uTwo : Fin 4 → ℝ) :
    (Matrix.of ![rZero, rOne, rTwo, (1 / 3 : ℝ) • (uZero + uOne + uTwo)]).det =
      (1 / 3 : ℝ) * ((Matrix.of ![rZero, rOne, rTwo, uZero]).det +
        (Matrix.of ![rZero, rOne, rTwo, uOne]).det +
        (Matrix.of ![rZero, rOne, rTwo, uTwo]).det) := by
  rw [local_det_four_rows_eq, local_det_four_rows_eq, local_det_four_rows_eq, local_det_four_rows_eq]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

/-- **Hub `6`-Pair + `S_3`-Symmetric `diagFace` Triplet Average Determinant Inequality**:
For any three hub polar vectors `rZero, rOne, rTwo ∈ PolarPool` and any three `diagFace`
blockers `uZero, uOne, uTwo ∈ PolarPool`, their averaged fourth-row determinant satisfies
`|(Matrix.of ![rZero, rOne, rTwo, (1 / 3 : ℝ) • (uZero + uOne + uTwo)]).det| ≤ 1`. -/
theorem threeVsOne_hub_diagFace_avg_det_le_one
    {PolarPool : Set (Fin 4 → ℝ)}
    (hMaxDet : ∀ wTuple : Fin 4 → (Fin 4 → ℝ), (∀ r, wTuple r ∈ PolarPool) →
      |(Matrix.of wTuple).det| ≤ 1)
    {rZero rOne rTwo uZero uOne uTwo : Fin 4 → ℝ}
    (hrZero : rZero ∈ PolarPool) (hrOne : rOne ∈ PolarPool) (hrTwo : rTwo ∈ PolarPool)
    (huZero : uZero ∈ PolarPool) (huOne : uOne ∈ PolarPool) (huTwo : uTwo ∈ PolarPool) :
    |(Matrix.of ![rZero, rOne, rTwo, (1 / 3 : ℝ) • (uZero + uOne + uTwo)]).det| ≤ 1 := by
  rw [threeVsOne_hub_diagFace_avg_cofactor_eq]
  have hDetZero := abs_le.mp (hMaxDet ![rZero, rOne, rTwo, uZero] fun idx => by
    fin_cases idx <;> simp [hrZero, hrOne, hrTwo, huZero])
  have hDetOne := abs_le.mp (hMaxDet ![rZero, rOne, rTwo, uOne] fun idx => by
    fin_cases idx <;> simp [hrZero, hrOne, hrTwo, huOne])
  have hDetTwo := abs_le.mp (hMaxDet ![rZero, rOne, rTwo, uTwo] fun idx => by
    fin_cases idx <;> simp [hrZero, hrOne, hrTwo, huTwo])
  rw [abs_le]
  exact ⟨by linarith only [hDetZero.1, hDetOne.1, hDetTwo.1],
         by linarith only [hDetZero.2, hDetOne.2, hDetTwo.2]⟩

/-- **Exact `S_3`-Symmetric Hub-`diagFace` Determinant Factorization**:
For negated `S_3`-symmetric hub vectors `![q, -bp, -bp, -p]`, `![-bp, q, -bp, -p]`,
`![-bp, -bp, q, -p]` and any fourth row `uAvg`, the `4 × 4` determinant factors identically as
`(q + bp) ^ 2 * (p * (uAvg 0 + uAvg 1 + uAvg 2) + (q - 2 * bp) * uAvg 3)`. -/
theorem threeVsOne_symmetric_hub_avg_det_eq (q bp p : ℝ) (uAvg : Fin 4 → ℝ) :
    (Matrix.of ![![q, -bp, -bp, -p], ![-bp, q, -bp, -p], ![-bp, -bp, q, -p], uAvg]).det =
      (q + bp) ^ 2 * (p * (uAvg 0 + uAvg 1 + uAvg 2) + (q - 2 * bp) * uAvg 3) := by
  rw [local_det_four_rows_eq]
  dsimp [localDetThreeCols]
  ring

/-- **Non-Symmetric Hub + `S_3`-`diagFace` Triplet Averaged Active-Positive Sum Bound**:
Applicable across the intermediate regime `eps ∈ (1 / 48, 1 / 8]` without assuming `S_3` symmetry
of either the hub pair vectors or the three tip-`3` `diagFace` blockers: averaging
`threeVsOne_corner_three_active_positive_sum_le` across `uZero, uOne, uTwo ∈ PolarPool` bounds the
mean active-positive norm by `1 / (μ ^ 3 - 3 * β ^ 2 - 2 * β)`. -/
theorem threeVsOne_hub_diagFace_active_avg_sum_le
    {PolarPool : Set (Fin 4 → ℝ)}
    (hMaxDet : ∀ wTuple : Fin 4 → (Fin 4 → ℝ), (∀ r, wTuple r ∈ PolarPool) →
      |(Matrix.of wTuple).det| ≤ 1)
    (hBasis : ∀ k : Fin 4, stdBasis k ∈ PolarPool)
    {μ β : ℝ} (hμLo : 0 ≤ μ) (hμHi : μ ≤ 1) (hβLo : 0 ≤ β) (hβHi : β ≤ (2 / 5 : ℝ))
    {wThreeZero wThreeOne wThreeTwo uZero uOne uTwo : Fin 4 → ℝ}
    (hwMemZero : wThreeZero ∈ PolarPool) (hwMemOne : wThreeOne ∈ PolarPool)
    (hwMemTwo : wThreeTwo ∈ PolarPool)
    (huMemZero : uZero ∈ PolarPool) (huMemOne : uOne ∈ PolarPool) (huMemTwo : uTwo ∈ PolarPool)
    (huThreeZero : 0 ≤ uZero 3) (huThreeOne : 0 ≤ uOne 3) (huThreeTwo : 0 ≤ uTwo 3)
    (hBZero : -1 ≤ wThreeZero 0 ∧ wThreeZero 0 ≤ -μ ∧
      |wThreeZero 1| ≤ β ∧ |wThreeZero 2| ≤ β ∧ μ ≤ wThreeZero 3 ∧ wThreeZero 3 ≤ 1)
    (hBOne : |wThreeOne 0| ≤ β ∧ -1 ≤ wThreeOne 1 ∧ wThreeOne 1 ≤ -μ ∧
      |wThreeOne 2| ≤ β ∧ μ ≤ wThreeOne 3 ∧ wThreeOne 3 ≤ 1)
    (hBTwo : |wThreeTwo 0| ≤ β ∧ |wThreeTwo 1| ≤ β ∧
      -1 ≤ wThreeTwo 2 ∧ wThreeTwo 2 ≤ -μ ∧ μ ≤ wThreeTwo 3 ∧ wThreeTwo 3 ≤ 1) :
    (μ ^ 3 - 3 * β ^ 2 - 2 * β) * ((1 / 3 : ℝ) *
      ((max (uZero 0) 0 + max (uZero 1) 0 + max (uZero 2) 0 + uZero 3) +
       (max (uOne 0) 0 + max (uOne 1) 0 + max (uOne 2) 0 + uOne 3) +
       (max (uTwo 0) 0 + max (uTwo 1) 0 + max (uTwo 2) 0 + uTwo 3))) ≤ 1 := by
  have hZ := threeVsOne_corner_three_active_positive_sum_le hMaxDet hBasis hμLo hμHi hβLo hβHi
    hwMemZero hwMemOne hwMemTwo huMemZero huThreeZero hBZero hBOne hBTwo
  have hO := threeVsOne_corner_three_active_positive_sum_le hMaxDet hBasis hμLo hμHi hβLo hβHi
    hwMemZero hwMemOne hwMemTwo huMemOne huThreeOne hBZero hBOne hBTwo
  have hTw := threeVsOne_corner_three_active_positive_sum_le hMaxDet hBasis hμLo hμHi hβLo hβHi
    hwMemZero hwMemOne hwMemTwo huMemTwo huThreeTwo hBZero hBOne hBTwo
  linarith only [hZ, hO, hTw]

/-- **Extraction of the `S_3`-Symmetric Tip-`3` `diagFace` Blocker Triple on `(1 / 48, 1 / 8]`**:
From `HasSymmetricGroupPolarCertificate c` on any `3`-vs-`1` contact matrix, simultaneously extracts
the three tip-`3` `diagFace` blockers `(uZero, uOne, uTwo)` in `PolarPool`, proves `0 ≤ u_m 3`
for each `m ∈ {0, 1, 2}`, and establishes their exact directional cone inequalities against the
`S_3`-permuted `diagFace` directions. -/
theorem threeVsOne_extract_diagFace_triplet_blockers
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hCert : HasSymmetricGroupPolarCertificate c) :
    ∃ (PolarPool : Set (Fin 4 → ℝ)),
      (∀ wTuple : Fin 4 → (Fin 4 → ℝ), (∀ r, wTuple r ∈ PolarPool) →
        |(Matrix.of wTuple).det| ≤ 1) ∧
      (∀ k : Fin 4, stdBasis k ∈ PolarPool) ∧
      (∀ i j : Fin 4, i ≠ j →
        ∃ w ∈ PolarPool, (∑ k : Fin 4, w k * (c i k - c j k)) = 1) ∧
      ∃ (uZero uOne uTwo : Fin 4 → ℝ),
        uZero ∈ PolarPool ∧ uOne ∈ PolarPool ∧ uTwo ∈ PolarPool ∧
        0 ≤ uZero 3 ∧ 0 ≤ uOne 3 ∧ 0 ≤ uTwo 3 ∧
        (alpha * eps / 2) * uZero 0 + (1 / 2 - (1 - alpha) * eps / 2) * (uZero 1 + uZero 2) -
          (eps / 2) * uZero 3 ≥ 0 ∧
        (alpha * eps / 2) * uOne 1 + (1 / 2 - (1 - alpha) * eps / 2) * (uOne 0 + uOne 2) -
          (eps / 2) * uOne 3 ≥ 0 ∧
        (alpha * eps / 2) * uTwo 2 + (1 / 2 - (1 - alpha) * eps / 2) * (uTwo 0 + uTwo 1) -
          (eps / 2) * uTwo 3 ≥ 0 := by
  obtain ⟨_, _, _, PointPool, PolarPool, _, hChords, _, hMaxDet, hBasis, hPairs, hBlocks⟩ := hCert
  obtain ⟨uZero, huZeroMem, _, _, huZeroSupp, huZeroDir, _⟩ :=
    hBlocks (Equiv.swap (0 : Fin 4) 1) 3 diagFaceTipThreeOneIndex
  obtain ⟨uOne, huOneMem, _, _, huOneSupp, huOneDir, _⟩ :=
    hBlocks (Equiv.refl (Fin 4)) 3 diagFaceTipThreeOneIndex
  obtain ⟨uTwo, huTwoMem, _, _, huTwoSupp, huTwoDir, _⟩ :=
    hBlocks (Equiv.swap (1 : Fin 4) 2) 3 diagFaceTipThreeOneIndex
  have hSwapZeroThree : Equiv.swap (0 : Fin 4) 1 3 = 3 := by decide
  have hReflThree : Equiv.refl (Fin 4) 3 = 3 := rfl
  have hSwapTwoThree : Equiv.swap (1 : Fin 4) 2 3 = 3 := by decide
  rw [hSwapZeroThree] at huZeroSupp
  rw [hReflThree] at huOneSupp
  rw [hSwapTwoThree] at huTwoSupp
  rw [permutedQuarterDir_refl] at huOneDir
  have hNonnegThree : ∀ u : Fin 4 → ℝ,
      (∀ y ∈ PointPool, (∑ k : Fin 4, u k * y k) ≤ ∑ k : Fin 4, u k * c 3 k) → 0 ≤ u 3 := by
    intro u hSupp
    have hBase := hSupp (c 3 - stdBasis 3) (hChords 3).2
    simp only [Fin.sum_univ_four, Pi.sub_apply, stdBasis, Fin.isValue, ↓reduceIte] at hBase
    norm_num at hBase; linarith only [hBase]
  obtain ⟨dZZ, dZO, dZTw, dZTh⟩ := threeVsOne_diagFace_direction_zero hc
  obtain ⟨dOZ, dOO, dOTw, dOTh⟩ := threeVsOne_diagFace_direction_one hc
  obtain ⟨dTwZ, dTwO, dTwTw, dTwTh⟩ := threeVsOne_diagFace_direction_two hc
  rw [Fin.sum_univ_four, dZZ, dZO, dZTw, dZTh] at huZeroDir
  rw [Fin.sum_univ_four, dOZ, dOO, dOTw, dOTh] at huOneDir
  rw [Fin.sum_univ_four, dTwZ, dTwO, dTwTw, dTwTh] at huTwoDir
  exact ⟨PolarPool, hMaxDet, hBasis, hPairs,
    uZero, uOne, uTwo, huZeroMem, huOneMem, huTwoMem,
    hNonnegThree uZero huZeroSupp, hNonnegThree uOne huOneSupp, hNonnegThree uTwo huTwoSupp,
    by linarith only [huZeroDir], by linarith only [huOneDir], by linarith only [huTwoDir]⟩

end TruthMines.HadwigerCoveringFourDim
