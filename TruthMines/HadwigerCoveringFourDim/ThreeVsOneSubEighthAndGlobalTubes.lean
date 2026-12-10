import TruthMines.HadwigerCoveringFourDim.ThreeVsOneCriticalAndGlobalPartition

/-!
# Sub-Eighth `3`-vs-`1` Polar Closures and General `12`-Dimensional Open Tubes

This module advances both remaining fronts toward an unconditional `H_4 ≤ 91` covering proof:

1. **Unpermuted Tip-`3` Upper-Facet `diagFace` Blocker Structure (`diagFaceUpperThreeIndex`)**:
   Identifies the unpermuted quarter-box `[1 / 4, 3 / 4] × {0} × [1 / 4, 3 / 4] × {1}` (`Fin 88`)
   whose contact direction `[-eps / 2, 1 / 2 - eps, -eps / 2, -(1 / 2 + eps)]` is independent of
   `alpha`, forces `0 < u 1` and `(1 - alpha) * u 1 ≤ (1 / 2 + alpha) * (u 0 + u 2)` (`0 ≤ u 0 + u 2`)
   across all `0 < eps < 1 / 4, 0 ≤ alpha ≤ 1`, and yields a universal active-positive lower bound
   `68 / 67 ≤ max (u 0) 0 + u 1 + max (u 2) 0 + u 3` across `0 < eps ≤ 1 / 8, 0 ≤ alpha ≤ 1`
   without `S_4` permutations or `Q_K` cross-truncation.
2. **Zero-Round Hub-vs-Inner-Ring Linear Pinching & Sign-Aware Asymmetric Cofactor Obstruction**:
   Establishes `0 ≤ w k - w i` and `((1 - 2 * eps) / (1 + 2 * eps)) * (-w i) - w k ≤ 1` for every
   hub witness `w^{(3, i)}`, together with a sign-aware two-branch active-positive determinant
   obstruction separating `0 ≤ u 0 ∧ 0 ≤ u 2` (`4 × 4` cofactor) from `u 0 < 0 ∨ u 2 < 0`
   (`3 × 3` cofactor with `-1 * βNeg` on `(u 1, u_pos)` and `0 * βNeg` on `u 3`).
3. **Sub-Eighth `3`-vs-`1` Strip Closures (`0 < eps ≤ 1 / 48` Universal, `1 / 36`, `1 / 32`)**:
   Closes `100%` of `0 < eps ≤ 1 / 48, 0 ≤ alpha ≤ 1` (`5.33×` wider than `< 1 / 256` across all
   `alpha ∈ [0, 1]`), `0 < eps ≤ 1 / 36` for `7 / 8 ≤ alpha ≤ 1`, and `0 < eps ≤ 1 / 32` for
   `15 / 16 ≤ alpha ≤ 1`, compressing the remaining open `3`-vs-`1` region to `1 / 48 < eps < 1 / 8`.
4. **General `12`-Dimensional Open Tubes Around `(0, 1) \ {1 / 4, 1 / 3}`**:
   Promotes the `1`-dimensional symmetric-contact closures on `(1 / 4, 1 / 3)`, `(1 / 3, 1 / 2)`,
   and `(1 / 2, 1)` to explicit `12`-dimensional open `ℓ_∞`-tubes in `(0, 1)^{12}` without any
   symmetry assumptions.
-/

namespace TruthMines.HadwigerCoveringFourDim

open scoped BigOperators Matrix

noncomputable section

private def subDetThreeCols (colP colQ colR : Fin 4) (rowA rowB rowC : Fin 4 → ℝ) : ℝ :=
  rowA colP * rowB colQ * rowC colR +
  rowA colQ * rowB colR * rowC colP +
  rowA colR * rowB colP * rowC colQ -
  rowA colP * rowB colR * rowC colQ -
  rowA colQ * rowB colP * rowC colR -
  rowA colR * rowB colQ * rowC colP

private lemma sub_det_four_rows_eq (rowA rowB rowC rowD : Fin 4 → ℝ) :
    (Matrix.of ![rowA, rowB, rowC, rowD]).det =
      -rowD 0 * subDetThreeCols 1 2 3 rowA rowB rowC +
       rowD 1 * subDetThreeCols 0 2 3 rowA rowB rowC -
       rowD 2 * subDetThreeCols 0 1 3 rowA rowB rowC +
       rowD 3 * subDetThreeCols 0 1 2 rowA rowB rowC := by
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.submatrix_apply, Fin.succAbove_zero,
    Matrix.det_unique, Fin.default_eq_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  dsimp [Fin.succAbove, subDetThreeCols]
  norm_num
  ring

private lemma val_eq_posPart_sub_negPart (x : ℝ) : x = max x 0 - max (-x) 0 := by
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx, max_eq_right (by linarith only [hx])]; ring
  · rw [max_eq_right hx, max_eq_left (by linarith only [hx])]; ring

/-! ## Section 1: Unpermuted Tip-`3` Upper-Facet `diagFace` Box (`diagFaceUpperThreeIndex`) -/

/-- Unpermuted `Fin 88` index of the upper-facet diagonal-face box
`[1 / 4, 3 / 4] × {0} × [1 / 4, 3 / 4] × {1}`. -/
def diagFaceUpperThreeIndex : Fin 88 :=
  indexToFin88 (.diagFace ⟨0, by decide⟩ false true)

/-- Exact contact direction of `diagFaceUpperThreeIndex` on a `3`-vs-`1` contact matrix:
`[-eps / 2, 1 / 2 - eps, -eps / 2, -(1 / 2 + eps)]` (independent of `alpha`). -/
theorem threeVsOne_contactQuarterDir_diagFaceUpperThree
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha) :
    contactQuarterDir c diagFaceUpperThreeIndex 0 = -eps / 2 ∧
    contactQuarterDir c diagFaceUpperThreeIndex 1 = 1 / 2 - eps ∧
    contactQuarterDir c diagFaceUpperThreeIndex 2 = -eps / 2 ∧
    contactQuarterDir c diagFaceUpperThreeIndex 3 = -(1 / 2 + eps) := by
  dsimp [contactQuarterDir, diagFaceUpperThreeIndex, symmetricQuarterBox]
  rw [fin88ToIndex_indexToFin88]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    { simp only [Fin.sum_univ_four, Fin.isValue, QBox.width, QBox.center, quarterBox,
        cyclicOffset, endPtSeg, stdBasis, hc.1 0, hc.1 2,
        hc.2.1 0 1 (by decide) (by decide), hc.2.1 0 2 (by decide) (by decide),
        hc.2.1 0 3 (by decide) (by decide), hc.2.1 2 0 (by decide) (by decide),
        hc.2.1 2 1 (by decide) (by decide), hc.2.1 2 3 (by decide) (by decide)]
      norm_num
      ring }

/-- **Exact Blocker Positivity and Four-Inequality Structure for `diagFaceUpperThreeIndex`**:
For any `0 < eps < 1 / 4`, `0 ≤ alpha ≤ 1`, and any blocking witness `(u, yMin)` at tip `3` and
`diagFaceUpperThreeIndex`, using only `yMin ∈ [0, 1]^4` and the `8` chord endpoints:
- `0 ≤ u 3` and `0 < u 1`;
- `(1 - alpha) * u 1 ≤ (1 / 2 + alpha) * (u 0 + u 2)` and `0 ≤ u 0 + u 2` (so at most one of
  `u 0, u 2` is negative);
- `(1 / 2 + eps) * u 3 + (eps / 2) * (u 0 + u 2) ≤ (1 / 2 - eps) * u 1`;
- `(1 / 2 + alpha * eps) * (max (-u 0) 0 + max (-u 2) 0) ≤
    (1 / 2 + eps) * u 3 + (1 + alpha) * eps * (u 1 + max (u 0) 0 + max (u 2) 0)`;
- `1 ≤ (1 / 2 + alpha * eps) * (u 1 + max (u 0) 0 + max (u 2) 0) +
    (1 / 2 - alpha * eps) * (max (-u 0) 0 + max (-u 2) 0) + u 3`. -/
theorem threeVsOne_diagFaceUpperThree_blocker_structure
    {PointPool : Set (Fin 4 → ℝ)} {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps) (hepsHi : eps < (1 / 4 : ℝ))
    (halphaLo : 0 ≤ alpha) (halphaHi : alpha ≤ 1)
    (hCube : ∀ x ∈ PointPool, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    (hChords : ∀ k : Fin 4, c k ∈ PointPool ∧ c k - stdBasis k ∈ PointPool)
    {u yMin : Fin 4 → ℝ} (hyMinMem : yMin ∈ PointPool)
    (hSup : ∀ y ∈ PointPool, (∑ k : Fin 4, u k * y k) ≤ ∑ k : Fin 4, u k * c 3 k)
    (hDir : 0 ≤ ∑ k : Fin 4, u k * contactQuarterDir c diagFaceUpperThreeIndex k)
    (hWid : (∑ k : Fin 4, u k * (c 3 k - yMin k)) = 1) :
    0 ≤ u 3 ∧
    0 < u 1 ∧
    (1 - alpha) * u 1 ≤ (1 / 2 + alpha) * (u 0 + u 2) ∧
    0 ≤ u 0 + u 2 ∧
    (1 / 2 + eps) * u 3 + (eps / 2) * (u 0 + u 2) ≤ (1 / 2 - eps) * u 1 ∧
    (1 / 2 + alpha * eps) * (max (-u 0) 0 + max (-u 2) 0) ≤
      (1 / 2 + eps) * u 3 + (1 + alpha) * eps * (u 1 + max (u 0) 0 + max (u 2) 0) ∧
    1 ≤ (1 / 2 + alpha * eps) * (u 1 + max (u 0) 0 + max (u 2) 0) +
      (1 / 2 - alpha * eps) * (max (-u 0) 0 + max (-u 2) 0) + u 3 := by
  have huThree : 0 ≤ u 3 := by
    have hBase := hSup (c 3 - stdBasis 3) (hChords 3).2
    simp only [Fin.sum_univ_four, Pi.sub_apply, stdBasis, Fin.isValue, ↓reduceIte] at hBase
    norm_num at hBase; linarith only [hBase]
  obtain ⟨dZ, dO, dTw, dTh⟩ := threeVsOne_contactQuarterDir_diagFaceUpperThree hc
  rw [Fin.sum_univ_four, dZ, dO, dTw, dTh] at hDir
  have hDirIneq : (1 / 2 + eps) * u 3 + (eps / 2) * (u 0 + u 2) ≤ (1 / 2 - eps) * u 1 := by
    linarith only [hDir]
  have hSupOne := hSup (c 1) (hChords 1).1
  have hSupZeroLo := hSup (c 0 - stdBasis 0) (hChords 0).2
  have hSupTwoLo := hSup (c 2 - stdBasis 2) (hChords 2).2
  simp only [Fin.sum_univ_four, Pi.sub_apply, stdBasis, Fin.isValue, ↓reduceIte,
    hc.1 0, hc.1 1, hc.1 2, hc.1 3,
    hc.2.1 0 1 (by decide) (by decide), hc.2.1 0 2 (by decide) (by decide),
    hc.2.1 0 3 (by decide) (by decide), hc.2.1 1 0 (by decide) (by decide),
    hc.2.1 1 2 (by decide) (by decide), hc.2.1 1 3 (by decide) (by decide),
    hc.2.1 2 0 (by decide) (by decide), hc.2.1 2 1 (by decide) (by decide),
    hc.2.1 2 3 (by decide) (by decide), hc.2.2 0 (by decide), hc.2.2 1 (by decide),
    hc.2.2 2 (by decide)] at hSupOne hSupZeroLo hSupTwoLo
  norm_num at hSupOne hSupZeroLo hSupTwoLo
  have hTiltEps : eps * ((1 - alpha) * u 1) ≤ eps * ((1 / 2 + alpha) * (u 0 + u 2)) := by
    linarith only [hDirIneq, hSupOne]
  have hTilt : (1 - alpha) * u 1 ≤ (1 / 2 + alpha) * (u 0 + u 2) :=
    le_of_mul_le_mul_left hTiltEps hepsPos
  have hyZ := hCube yMin hyMinMem 0
  have hyO := hCube yMin hyMinMem 1
  have hyTw := hCube yMin hyMinMem 2
  have hyTh := hCube yMin hyMinMem 3
  simp only [Fin.sum_univ_four, Fin.isValue, hc.1 3, hc.2.2 0 (by decide),
    hc.2.2 1 (by decide), hc.2.2 2 (by decide)] at hWid
  have huOnePos : 0 < u 1 := by
    by_contra hNotPos
    have huOneLe : u 1 ≤ 0 := not_lt.mp hNotPos
    have hHalfAddPos : 0 < (1 / 2 : ℝ) + alpha := by linarith only [halphaLo]
    have hSumGe : -(2 * (-u 1)) ≤ u 0 + u 2 := by
      have hMul : (1 / 2 + alpha) * (-(2 * (-u 1))) ≤ (1 / 2 + alpha) * (u 0 + u 2) := by
        nlinarith only [hTilt, huOneLe, halphaLo, halphaHi]
      exact le_of_mul_le_mul_left hMul hHalfAddPos
    have hZeroCollapse : u 1 = 0 ∧ u 3 = 0 := by
      have hQuarterSub : 0 < 1 / 2 - 2 * eps := by linarith only [hepsHi]
      have hComb : (1 / 2 + eps) * u 3 + (1 / 2 - 2 * eps) * (-u 1) ≤ 0 := by
        nlinarith only [hDirIneq, hSumGe, hepsPos, huOneLe]
      have hTermOne : 0 ≤ (1 / 2 + eps) * u 3 := mul_nonneg (by linarith only [hepsPos]) huThree
      have hTermTwo : 0 ≤ (1 / 2 - 2 * eps) * (-u 1) :=
        mul_nonneg (le_of_lt hQuarterSub) (by linarith only [huOneLe])
      have hUThreeZero : u 3 = 0 := by
        have hEqZ : (1 / 2 + eps) * u 3 = 0 := by linarith only [hComb, hTermOne, hTermTwo]
        exact (mul_eq_zero.mp hEqZ).resolve_left (by linarith only [hepsPos])
      have hUOneZero : u 1 = 0 := by
        have hEqZ : (1 / 2 - 2 * eps) * (-u 1) = 0 := by linarith only [hComb, hTermOne, hTermTwo]
        have hNegZ := (mul_eq_zero.mp hEqZ).resolve_left (ne_of_gt hQuarterSub)
        linarith only [hNegZ]
      exact ⟨hUOneZero, hUThreeZero⟩
    have hSumZero : u 0 + u 2 = 0 := by
      have hGe : 0 ≤ u 0 + u 2 := by
        rw [hZeroCollapse.1] at hSumGe; norm_num at hSumGe; exact hSumGe
      have hLe : (eps / 2) * (u 0 + u 2) ≤ (eps / 2) * 0 := by
        rw [hZeroCollapse.1, hZeroCollapse.2] at hDirIneq
        linarith only [hDirIneq]
      have hLeZ : u 0 + u 2 ≤ 0 := le_of_mul_le_mul_left hLe (by linarith only [hepsPos])
      linarith only [hGe, hLeZ]
    have hTwoEq : u 2 = -u 0 := by linarith only [hSumZero]
    rw [hZeroCollapse.1, hZeroCollapse.2, hTwoEq] at hSupZeroLo hSupTwoLo hWid
    have hZGe : 0 ≤ (1 / 2 - eps) * u 0 := by linarith only [hSupZeroLo]
    have hZLe : (1 / 2 - eps) * u 0 ≤ 0 := by linarith only [hSupTwoLo]
    have hUZeroZero : u 0 = 0 := by
      have hEqZ : (1 / 2 - eps) * u 0 = 0 := le_antisymm hZLe hZGe
      exact (mul_eq_zero.mp hEqZ).resolve_left (by linarith only [hepsHi])
    rw [hUZeroZero] at hWid; norm_num at hWid
  have hSumNonneg : 0 ≤ u 0 + u 2 := by
    have hNonnegMul : 0 ≤ (1 / 2 + alpha) * (u 0 + u 2) :=
      le_trans (mul_nonneg (by linarith only [halphaHi]) (le_of_lt huOnePos)) hTilt
    exact nonneg_of_mul_nonneg_right hNonnegMul (by linarith only [halphaLo])
  have hNegBound : (1 / 2 + alpha * eps) * (max (-u 0) 0 + max (-u 2) 0) ≤
      (1 / 2 + eps) * u 3 + (1 + alpha) * eps * (u 1 + max (u 0) 0 + max (u 2) 0) := by
    rcases le_total 0 (u 0) with hZ | hZ
    · have hMaxZP : max (u 0) 0 = u 0 := max_eq_left hZ
      have hMaxZN : max (-u 0) 0 = 0 := max_eq_right (by linarith only [hZ])
      rw [hMaxZP, hMaxZN]
      rcases le_total 0 (u 2) with hTw | hTw
      · have hMaxTwP : max (u 2) 0 = u 2 := max_eq_left hTw
        have hMaxTwN : max (-u 2) 0 = 0 := max_eq_right (by linarith only [hTw])
        rw [hMaxTwP, hMaxTwN]
        have hOneNonneg : 0 ≤ (1 / 2 + eps) * u 3 := mul_nonneg (by linarith only [hepsPos]) huThree
        have hTwoNonneg : 0 ≤ (1 + alpha) * eps * (u 1 + u 0 + u 2) :=
          mul_nonneg (mul_nonneg (by linarith only [halphaLo]) (le_of_lt hepsPos))
            (by linarith only [huOnePos, hZ, hTw])
        linarith only [hOneNonneg, hTwoNonneg]
      · have hMaxTwP : max (u 2) 0 = 0 := max_eq_right hTw
        have hMaxTwN : max (-u 2) 0 = -u 2 := max_eq_left (by linarith only [hTw])
        rw [hMaxTwP, hMaxTwN]
        linarith only [hSupTwoLo]
    · have hMaxZP : max (u 0) 0 = 0 := max_eq_right hZ
      have hMaxZN : max (-u 0) 0 = -u 0 := max_eq_left (by linarith only [hZ])
      have hTwNonneg : 0 ≤ u 2 := by linarith only [hSumNonneg, hZ]
      have hMaxTwP : max (u 2) 0 = u 2 := max_eq_left hTwNonneg
      have hMaxTwN : max (-u 2) 0 = 0 := max_eq_right (by linarith only [hTwNonneg])
      rw [hMaxZP, hMaxZN, hMaxTwP, hMaxTwN]
      linarith only [hSupZeroLo]
  have hTermCoord : ∀ (val yCoord : ℝ), 0 ≤ yCoord → yCoord ≤ 1 →
      val * (1 / 2 + alpha * eps - yCoord) ≤
        (1 / 2 + alpha * eps) * max val 0 + (1 / 2 - alpha * eps) * max (-val) 0 := by
    intro val yCoord hyLo hyHi
    rcases le_total 0 val with hV | hV
    · rw [max_eq_left hV, max_eq_right (by linarith only [hV]), mul_zero, add_zero]
      nlinarith only [hV, hyLo]
    · rw [max_eq_right hV, max_eq_left (by linarith only [hV]), mul_zero, zero_add]
      nlinarith only [hV, hyHi]
  have hTZ := hTermCoord (u 0) (yMin 0) hyZ.1 hyZ.2
  have hTO : u 1 * (1 / 2 + alpha * eps - yMin 1) ≤ (1 / 2 + alpha * eps) * u 1 := by
    nlinarith only [huOnePos, hyO.1]
  have hTTw := hTermCoord (u 2) (yMin 2) hyTw.1 hyTw.2
  have hTTh : u 3 * (1 - yMin 3) ≤ u 3 := by nlinarith only [huThree, hyTh.1]
  have hWidthUpper : 1 ≤ (1 / 2 + alpha * eps) * (u 1 + max (u 0) 0 + max (u 2) 0) +
      (1 / 2 - alpha * eps) * (max (-u 0) 0 + max (-u 2) 0) + u 3 := by
    linarith only [hWid, hTZ, hTO, hTTw, hTTh]
  exact ⟨huThree, huOnePos, hTilt, hSumNonneg, hDirIneq, hNegBound, hWidthUpper⟩

/-- **Universal Active-Positive Lower Bound on `diagFaceUpperThreeIndex` (`0 < eps ≤ 1 / 8`)**:
Every tip-`3` blocking witness on `diagFaceUpperThreeIndex` across `0 < eps ≤ 1 / 8`,
`0 ≤ alpha ≤ 1` satisfies `(68 / 67 : ℝ) ≤ max (u 0) 0 + u 1 + max (u 2) 0 + u 3` (`> 1`). -/
theorem threeVsOne_diagFaceUpperThree_active_positive_ge
    {PointPool : Set (Fin 4 → ℝ)} {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps) (hepsHi : eps ≤ (1 / 8 : ℝ))
    (halphaLo : 0 ≤ alpha) (halphaHi : alpha ≤ 1)
    (hCube : ∀ x ∈ PointPool, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    (hChords : ∀ k : Fin 4, c k ∈ PointPool ∧ c k - stdBasis k ∈ PointPool)
    {u yMin : Fin 4 → ℝ} (hyMinMem : yMin ∈ PointPool)
    (hSup : ∀ y ∈ PointPool, (∑ k : Fin 4, u k * y k) ≤ ∑ k : Fin 4, u k * c 3 k)
    (hDir : 0 ≤ ∑ k : Fin 4, u k * contactQuarterDir c diagFaceUpperThreeIndex k)
    (hWid : (∑ k : Fin 4, u k * (c 3 k - yMin k)) = 1) :
    (68 / 67 : ℝ) ≤ max (u 0) 0 + u 1 + max (u 2) 0 + u 3 := by
  obtain ⟨huThree, huOnePos, _, hSumNonneg, hDirIneq, hNegBound, hWidthUpper⟩ :=
    threeVsOne_diagFaceUpperThree_blocker_structure hc hepsPos (by linarith only [hepsHi])
      halphaLo halphaHi hCube hChords hyMinMem hSup hDir hWid
  let posSum : ℝ := max (u 0) 0 + max (u 2) 0
  let negSum : ℝ := max (-u 0) 0 + max (-u 2) 0
  have hPosNonneg : 0 ≤ posSum := add_nonneg (le_max_right _ _) (le_max_right _ _)
  have hNegNonneg : 0 ≤ negSum := add_nonneg (le_max_right _ _) (le_max_right _ _)
  have hDecomp : u 0 + u 2 = posSum - negSum := by
    dsimp [posSum, negSum]
    have hZ := val_eq_posPart_sub_negPart (u 0)
    have hTw := val_eq_posPart_sub_negPart (u 2)
    linarith only [hZ, hTw]
  have hTargetEq : max (u 0) 0 + u 1 + max (u 2) 0 + u 3 = posSum + u 1 + u 3 := by
    dsimp [posSum]; ring
  rw [hTargetEq]
  have hAlphaEpsHi : alpha * eps ≤ (1 / 8 : ℝ) := by
    nlinarith only [hepsPos, hepsHi, halphaLo, halphaHi]
  have hAlphaEpsNonneg : 0 ≤ alpha * eps := mul_nonneg halphaLo (le_of_lt hepsPos)
  have hNegB : (1 / 2 + alpha * eps) * negSum ≤
      (1 / 2 + eps) * u 3 + (1 + alpha) * eps * (u 1 + posSum) := by
    dsimp [posSum, negSum]; linarith only [hNegBound]
  have hWidB : 1 ≤ (1 / 2 + alpha * eps) * (u 1 + posSum) +
      (1 / 2 - alpha * eps) * negSum + u 3 := by
    dsimp [posSum, negSum]; linarith only [hWidthUpper]
  rw [hDecomp] at hSumNonneg hDirIneq
  have hComb : (68 / 67 : ℝ) ≤
      (68 / 67 : ℝ) * ((1 / 2 + alpha * eps) * (u 1 + posSum) +
        (1 / 2 - alpha * eps) * negSum + u 3) +
      (35 / 134 : ℝ) * (posSum - negSum) +
      (38 / 67 : ℝ) * ((1 / 2 + eps) * u 3 + (1 + alpha) * eps * (u 1 + posSum) -
        (1 / 2 + alpha * eps) * negSum) +
      (40 / 67 : ℝ) * ((1 / 2 - eps) * u 1 - (eps / 2) * (posSum - negSum) -
        (1 / 2 + eps) * u 3) := by
    linarith only [hWidB, hSumNonneg, hNegB, hDirIneq]
  have hCoeffUOne : (68 / 67 : ℝ) * (1 / 2 + alpha * eps) + (38 / 67 : ℝ) * ((1 + alpha) * eps) +
      (40 / 67 : ℝ) * (1 / 2 - eps) ≤ 1 := by
    nlinarith only [hepsPos, hepsHi, halphaLo, halphaHi]
  have hCoeffPos : (68 / 67 : ℝ) * (1 / 2 + alpha * eps) + (35 / 134 : ℝ) +
      (38 / 67 : ℝ) * ((1 + alpha) * eps) - (40 / 67 : ℝ) * (eps / 2) ≤ 1 := by
    nlinarith only [hepsPos, hepsHi, halphaLo, halphaHi]
  have hCoeffNeg : (68 / 67 : ℝ) * (1 / 2 - alpha * eps) - (35 / 134 : ℝ) -
      (38 / 67 : ℝ) * (1 / 2 + alpha * eps) + (40 / 67 : ℝ) * (eps / 2) ≤ 0 := by
    nlinarith only [hepsPos, hepsHi, halphaLo, halphaHi]
  have hCoeffUThree : (68 / 67 : ℝ) + (38 / 67 : ℝ) * (1 / 2 + eps) -
      (40 / 67 : ℝ) * (1 / 2 + eps) ≤ 1 := by
    linarith only [hepsPos, hepsHi]
  nlinarith only [hComb, hCoeffUOne, hCoeffPos, hCoeffNeg, hCoeffUThree,
    huOnePos, hPosNonneg, hNegNonneg, huThree]

/-! ## Section 2: Zero-Round Hub-vs-Inner-Ring Linear Pinching & Asymmetric Cofactors -/

private lemma sub_twoByTwo_minor_abs_le_one
    {PolarPool : Set (Fin 4 → ℝ)}
    (hMaxDet : ∀ wTuple : Fin 4 → (Fin 4 → ℝ), (∀ r, wTuple r ∈ PolarPool) →
      |(Matrix.of wTuple).det| ≤ 1)
    (hBasis : ∀ k : Fin 4, stdBasis k ∈ PolarPool)
    {u v : Fin 4 → ℝ} (hu : u ∈ PolarPool) (hv : v ∈ PolarPool)
    {p q : Fin 4} (hpq : p ≠ q) :
    |u p * v q - u q * v p| ≤ 1 := by
  have hDet : ∀ (kA kB : Fin 4),
      |(Matrix.of ![u, v, stdBasis kA, stdBasis kB]).det| ≤ 1 := fun kA kB =>
    hMaxDet ![u, v, stdBasis kA, stdBasis kB] fun idx =>
      match idx with
      | ⟨0, _⟩ => hu
      | ⟨1, _⟩ => hv
      | ⟨2, _⟩ => hBasis kA
      | ⟨3, _⟩ => hBasis kB
  fin_cases p <;> fin_cases q <;> dsimp
  · exact False.elim (hpq rfl)
  · have h := hDet 2 3; rw [sub_det_four_rows_eq] at h
    dsimp [subDetThreeCols, stdBasis] at h; norm_num at h; exact h
  · have h := hDet 1 3; rw [sub_det_four_rows_eq] at h
    dsimp [subDetThreeCols, stdBasis] at h; norm_num at h
    rw [show u 0 * v 2 - u 2 * v 0 = -(u 2 * v 0 - u 0 * v 2) by ring, abs_neg]; exact h
  · have h := hDet 1 2; rw [sub_det_four_rows_eq] at h
    dsimp [subDetThreeCols, stdBasis] at h; norm_num at h; exact h
  · have h := hDet 2 3; rw [sub_det_four_rows_eq] at h
    dsimp [subDetThreeCols, stdBasis] at h; norm_num at h
    rw [show u 1 * v 0 - u 0 * v 1 = -(u 0 * v 1 - u 1 * v 0) by ring, abs_neg]; exact h
  · exact False.elim (hpq rfl)
  · have h := hDet 0 3; rw [sub_det_four_rows_eq] at h
    dsimp [subDetThreeCols, stdBasis] at h; norm_num at h; exact h
  · have h := hDet 0 2; rw [sub_det_four_rows_eq] at h
    dsimp [subDetThreeCols, stdBasis] at h; norm_num at h
    rw [show u 1 * v 3 - u 3 * v 1 = -(u 3 * v 1 - u 1 * v 3) by ring, abs_neg]; exact h
  · have h := hDet 1 3; rw [sub_det_four_rows_eq] at h
    dsimp [subDetThreeCols, stdBasis] at h; norm_num at h; exact h
  · have h := hDet 0 3; rw [sub_det_four_rows_eq] at h
    dsimp [subDetThreeCols, stdBasis] at h; norm_num at h
    rw [show u 2 * v 1 - u 1 * v 2 = -(u 1 * v 2 - u 2 * v 1) by ring, abs_neg]; exact h
  · exact False.elim (hpq rfl)
  · have h := hDet 0 1; rw [sub_det_four_rows_eq] at h
    dsimp [subDetThreeCols, stdBasis] at h; norm_num at h; exact h
  · have h := hDet 1 2; rw [sub_det_four_rows_eq] at h
    dsimp [subDetThreeCols, stdBasis] at h; norm_num at h
    rw [show u 3 * v 0 - u 0 * v 3 = -(u 0 * v 3 - u 3 * v 0) by ring, abs_neg]; exact h
  · have h := hDet 0 2; rw [sub_det_four_rows_eq] at h
    dsimp [subDetThreeCols, stdBasis] at h; norm_num at h; exact h
  · have h := hDet 0 1; rw [sub_det_four_rows_eq] at h
    dsimp [subDetThreeCols, stdBasis] at h; norm_num at h
    rw [show u 3 * v 2 - u 2 * v 3 = -(u 2 * v 3 - u 2 * v 3 + u 2 * v 3 - u 3 * v 2) by ring]
    rw [show -(u 2 * v 3 - u 2 * v 3 + u 2 * v 3 - u 3 * v 2) = -(u 2 * v 3 - u 3 * v 2) by ring,
      abs_neg]
    exact h
  · exact False.elim (hpq rfl)

/-- **Forward Hub Monotonicity (`0 ≤ w k - w i`)**:
Every forward hub witness `w ∈ PolarPool` on `(3, i)` (`i ≠ 3`) satisfies `0 ≤ w k - w i` for every
inner-ring index `k ≠ i, 3` whenever `-(1 / 2) < eps`. -/
theorem threeVsOne_hub_coord_diff_nonneg
    {PointPool PolarPool : Set (Fin 4 → ℝ)} {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha) (hHalfEps : (0 : ℝ) < 1 / 2 + eps)
    (hChords : ∀ r : Fin 4, c r ∈ PointPool ∧ c r - stdBasis r ∈ PointPool)
    (hPolar : ∀ v ∈ PolarPool, ∀ x ∈ PointPool, ∀ y ∈ PointPool,
      |∑ r : Fin 4, v r * (x r - y r)| ≤ 1)
    {i k : Fin 4} (hi : i ≠ 3) (hk : k ≠ 3) (hik : k ≠ i)
    {w : Fin 4 → ℝ} (hwMem : w ∈ PolarPool)
    (hwEq : (∑ r : Fin 4, w r * (c 3 r - c i r)) = 1) :
    0 ≤ w k - w i := by
  have hAlt := (abs_le.mp (hPolar w hwMem (c 3) (hChords 3).1 (c k) (hChords k).1)).2
  have hSub : 0 ≤ (∑ r : Fin 4, w r * (c 3 r - c i r)) - ∑ r : Fin 4, w r * (c 3 r - c k r) := by
    linarith only [hwEq, hAlt]
  have hDiffId : (∑ r : Fin 4, w r * (c 3 r - c i r)) - (∑ r : Fin 4, w r * (c 3 r - c k r)) =
      (1 / 2 + eps) * (w k - w i) := by
    fin_cases i <;> fin_cases k <;> dsimp at *
    all_goals try exact False.elim (hik rfl)
    all_goals try exact False.elim (hi rfl)
    all_goals try exact False.elim (hk rfl)
    · rw [Fin.sum_univ_four, Fin.sum_univ_four, hc.1 0, hc.1 1,
        hc.2.1 0 1 (by decide) (by decide), hc.2.1 0 2 (by decide) (by decide),
        hc.2.1 0 3 (by decide) (by decide), hc.2.1 1 0 (by decide) (by decide),
        hc.2.1 1 2 (by decide) (by decide), hc.2.1 1 3 (by decide) (by decide)]; ring
    · rw [Fin.sum_univ_four, Fin.sum_univ_four, hc.1 0, hc.1 2,
        hc.2.1 0 1 (by decide) (by decide), hc.2.1 0 2 (by decide) (by decide),
        hc.2.1 0 3 (by decide) (by decide), hc.2.1 2 0 (by decide) (by decide),
        hc.2.1 2 1 (by decide) (by decide), hc.2.1 2 3 (by decide) (by decide)]; ring
    · rw [Fin.sum_univ_four, Fin.sum_univ_four, hc.1 1, hc.1 0,
        hc.2.1 1 0 (by decide) (by decide), hc.2.1 1 2 (by decide) (by decide),
        hc.2.1 1 3 (by decide) (by decide), hc.2.1 0 1 (by decide) (by decide),
        hc.2.1 0 2 (by decide) (by decide), hc.2.1 0 3 (by decide) (by decide)]; ring
    · rw [Fin.sum_univ_four, Fin.sum_univ_four, hc.1 1, hc.1 2,
        hc.2.1 1 0 (by decide) (by decide), hc.2.1 1 2 (by decide) (by decide),
        hc.2.1 1 3 (by decide) (by decide), hc.2.1 2 0 (by decide) (by decide),
        hc.2.1 2 1 (by decide) (by decide), hc.2.1 2 3 (by decide) (by decide)]; ring
    · rw [Fin.sum_univ_four, Fin.sum_univ_four, hc.1 2, hc.1 0,
        hc.2.1 2 0 (by decide) (by decide), hc.2.1 2 1 (by decide) (by decide),
        hc.2.1 2 3 (by decide) (by decide), hc.2.1 0 1 (by decide) (by decide),
        hc.2.1 0 2 (by decide) (by decide), hc.2.1 0 3 (by decide) (by decide)]; ring
    · rw [Fin.sum_univ_four, Fin.sum_univ_four, hc.1 2, hc.1 1,
        hc.2.1 2 0 (by decide) (by decide), hc.2.1 2 1 (by decide) (by decide),
        hc.2.1 2 3 (by decide) (by decide), hc.2.1 1 0 (by decide) (by decide),
        hc.2.1 1 2 (by decide) (by decide), hc.2.1 1 3 (by decide) (by decide)]; ring
  rw [hDiffId] at hSub
  exact nonneg_of_mul_nonneg_right hSub hHalfEps

/-- **Zero-Round Hub-vs-Inner-Ring Linear `2 × 2` Pinching**:
Pairing any forward hub witness `w` on `(3, i)` (`i ≠ 3`) against the inner-ring witness `wIn` on
`(i, k)` (`k ≠ i, 3`) yields `((1 - 2 * eps) / (1 + 2 * eps)) * (-w i) - w k ≤ 1` in one step. -/
theorem threeVsOne_hub_inner_ring_linear_pinch
    {PointPool PolarPool : Set (Fin 4 → ℝ)} {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha) (hepsPos : 0 < eps)
    (hChords : ∀ r : Fin 4, c r ∈ PointPool ∧ c r - stdBasis r ∈ PointPool)
    (hPolar : ∀ v ∈ PolarPool, ∀ x ∈ PointPool, ∀ y ∈ PointPool,
      |∑ r : Fin 4, v r * (x r - y r)| ≤ 1)
    (hMaxDet : ∀ wTuple : Fin 4 → (Fin 4 → ℝ), (∀ r, wTuple r ∈ PolarPool) →
      |(Matrix.of wTuple).det| ≤ 1)
    (hBasis : ∀ r : Fin 4, stdBasis r ∈ PolarPool)
    {i k : Fin 4} (hi : i ≠ 3) (hk : k ≠ 3) (hik : k ≠ i)
    {w wIn : Fin 4 → ℝ} (hwMem : w ∈ PolarPool) (hwInMem : wIn ∈ PolarPool)
    (hwEq : (∑ r : Fin 4, w r * (c 3 r - c i r)) = 1)
    (hwInEq : (∑ r : Fin 4, wIn r * (c i r - c k r)) = 1) :
    ((1 - 2 * eps) / (1 + 2 * eps)) * (-w i) - w k ≤ 1 := by
  have hDenomPos : 0 < 1 + 2 * eps := by linarith only [hepsPos]
  have hDiffNonneg := threeVsOne_hub_coord_diff_nonneg hc (by linarith only [hepsPos])
    hChords hPolar hi hk hik hwMem hwEq
  have hDef := threeVsOne_inner_ring_deficit_eq hc hik.symm hi hk (ne_of_gt hDenomPos) hwInEq
  have hwInI : wIn i ≤ 1 := by
    have hP := (abs_le.mp (hPolar wIn hwInMem (c i) (hChords i).1 (c i - stdBasis i) (hChords i).2)).2
    have hSimp : (∑ r : Fin 4, wIn r * (c i r - (c i - stdBasis i) r)) = wIn i := by
      fin_cases i <;> simp [stdBasis]
    rwa [hSimp] at hP
  have hMinor := (abs_le.mp (sub_twoByTwo_minor_abs_le_one hMaxDet hBasis hwMem hwInMem hik.symm)).2
  have hWInKEq : wIn k = -((1 - 2 * eps) / (1 + 2 * eps) + (1 - wIn i)) := by
    have hRMinId : 1 - (1 - 2 * eps) / (1 + 2 * eps) = (4 * eps) / (1 + 2 * eps) := by
      field_simp [ne_of_gt hDenomPos]; ring
    linarith only [hDef, hRMinId]
  have hAlg : w i * wIn k - w k * wIn i =
      ((1 - 2 * eps) / (1 + 2 * eps)) * (-w i) - w k + (1 - wIn i) * (w k - w i) := by
    rw [hWInKEq]; ring
  have hExtraNonneg : 0 ≤ (1 - wIn i) * (w k - w i) :=
    mul_nonneg (by linarith only [hwInI]) hDiffNonneg
  linarith only [hMinor, hAlg, hExtraNonneg]

/-- Reusable single-step `2 × 2`-minor interval refinement for forward hub witnesses `w^{(3, 0)}`,
`w^{(3, 1)}`, `w^{(3, 2)}` given an off-diagonal sum bound `sumHi` on `0 < eps ≤ epsMax`,
`aLo ≤ alpha ≤ aHi`. -/
theorem threeVsOne_hub_pinching_step
    {PointPool PolarPool : Set (Fin 4 → ℝ)} {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    {epsMax aLo aHi sumHi dNew oNew : ℝ}
    (hepsPos : 0 < eps) (hepsHi : eps ≤ epsMax)
    (halphaLo : aLo ≤ alpha) (halphaHi : alpha ≤ aHi) (haLoNonneg : 0 ≤ aLo)
    (hHalfPos : 0 < 1 / 2 - aHi * epsMax)
    (hDefLo : ((1 - aLo) + (1 + aLo) * sumHi) * epsMax ≤ (1 / 2 - aHi * epsMax) * dNew)
    (hDefHi : ((1 - aHi) + (1 + aHi) * sumHi) * epsMax ≤ (1 / 2 - aHi * epsMax) * dNew)
    (hMuPos : 0 < 1 - dNew) (hMinorStep : 2 * dNew ≤ (1 - dNew) * oNew)
    (hChords : ∀ r : Fin 4, c r ∈ PointPool ∧ c r - stdBasis r ∈ PointPool)
    (hPolar : ∀ v ∈ PolarPool, ∀ x ∈ PointPool, ∀ y ∈ PointPool,
      |∑ r : Fin 4, v r * (x r - y r)| ≤ 1)
    (hMaxDet : ∀ wTuple : Fin 4 → (Fin 4 → ℝ), (∀ r, wTuple r ∈ PolarPool) →
      |(Matrix.of wTuple).det| ≤ 1)
    (hBasis : ∀ r : Fin 4, stdBasis r ∈ PolarPool)
    {w : Fin 4 → (Fin 4 → ℝ)}
    (hwMem : ∀ i : Fin 4, i ≠ 3 → w i ∈ PolarPool)
    (hwEq : ∀ i : Fin 4, i ≠ 3 → (∑ r : Fin 4, w i r * (c 3 r - c i r)) = 1)
    (hSumBound : ∀ i : Fin 4, i ≠ 3 →
      (∑ k ∈ (Finset.univ.erase (3 : Fin 4)).erase i, w i k) ≤ sumHi) :
    (∀ i : Fin 4, i ≠ 3 → 1 - (w i) 3 ≤ dNew ∧ 1 + (w i) i ≤ dNew) ∧
    (∀ i k : Fin 4, i ≠ 3 → k ≠ 3 → k ≠ i → (w i) k ≤ oNew) := by
  have hSelf : ∀ i : Fin 4, i ≠ 3 →
      -1 ≤ (w i) i ∧ (w i) 3 ≤ 1 := by
    intro i hi
    have hI := (abs_le.mp (hPolar (w i) (hwMem i hi) (c i) (hChords i).1
      (c i - stdBasis i) (hChords i).2)).1
    have hTh := (abs_le.mp (hPolar (w i) (hwMem i hi) (c 3) (hChords 3).1
      (c 3 - stdBasis 3) (hChords 3).2)).2
    have hSimpI : (∑ r : Fin 4, (w i) r * (c i r - (c i - stdBasis i) r)) = (w i) i := by
      fin_cases i <;> simp [stdBasis]
    have hSimpTh : (∑ r : Fin 4, (w i) r * (c 3 r - (c 3 - stdBasis 3) r)) = (w i) 3 := by
      simp [stdBasis]
    rw [hSimpI] at hI; rw [hSimpTh] at hTh
    exact ⟨hI, hTh⟩
  have hdStep : ∀ i : Fin 4, i ≠ 3 → 1 - (w i) 3 ≤ dNew ∧ 1 + (w i) i ≤ dNew := by
    intro i hi
    have hDef := threeVsOne_hub_deficit_eq hc hi (hwEq i hi)
    have hSLe := hSumBound i hi
    have hAlphaNonneg : 0 ≤ alpha := le_trans haLoNonneg halphaLo
    have hRhsLe : (1 - alpha) * eps +
        (1 + alpha) * eps * ∑ k ∈ (Finset.univ.erase (3 : Fin 4)).erase i, (w i) k ≤
        ((1 - alpha) + (1 + alpha) * sumHi) * eps := by
      have hFac : 0 ≤ (1 + alpha) * eps := mul_nonneg (by linarith only [hAlphaNonneg]) (le_of_lt hepsPos)
      nlinarith only [hFac, hSLe]
    -- Linear function of `alpha` on `[aLo, aHi]` bounded by max of endpoints:
    have hLinAlpha : (1 - alpha) + (1 + alpha) * sumHi ≤
        max ((1 - aLo) + (1 + aLo) * sumHi) ((1 - aHi) + (1 + aHi) * sumHi) := by
      by_cases hSlope : 0 ≤ sumHi - 1
      · refine le_trans ?_ (le_max_right _ _)
        nlinarith only [hSlope, halphaHi]
      · refine le_trans ?_ (le_max_left _ _)
        nlinarith only [hSlope, halphaLo]
    have hMaxBound : max ((1 - aLo) + (1 + aLo) * sumHi) ((1 - aHi) + (1 + aHi) * sumHi) * epsMax ≤
        (1 / 2 - aHi * epsMax) * dNew := by
      rcases max_choice ((1 - aLo) + (1 + aLo) * sumHi) ((1 - aHi) + (1 + aHi) * sumHi) with hC | hC
      · rw [hC]; exact hDefLo
      · rw [hC]; exact hDefHi
    have hdNonneg : 0 ≤ dNew := by
      have hZeroLe : 0 ≤ (1 / 2 - aHi * epsMax) * dNew := by
        -- From `1 - w3 >= 0` and `1 + wi >= 0`, LHS of `hDef` is `>= 0` so `((1-alpha)+(1+alpha)*sumHi)*eps >= 0`:
        have hLhsNonneg : 0 ≤ (1 / 2 + eps) * (1 - (w i) 3) + (1 / 2 - alpha * eps) * (1 + (w i) i) :=
          add_nonneg (mul_nonneg (by linarith only [hepsPos]) (by linarith only [(hSelf i hi).2]))
            (mul_nonneg (by nlinarith only [hepsPos, hepsHi, hAlphaNonneg, halphaHi, hHalfPos])
              (by linarith only [(hSelf i hi).1]))
        have hCoeffNonneg : 0 ≤ (1 - alpha) + (1 + alpha) * sumHi :=
          nonneg_of_mul_nonneg_left (by linarith only [hLhsNonneg, hDef, hRhsLe]) hepsPos
        exact le_trans (mul_nonneg (le_trans hCoeffNonneg hLinAlpha) (le_trans (le_of_lt hepsPos) hepsHi))
          hMaxBound
      exact nonneg_of_mul_nonneg_right hZeroLe hHalfPos
    have hRhsFinal : ((1 - alpha) + (1 + alpha) * sumHi) * eps ≤ (1 / 2 - aHi * epsMax) * dNew := by
      have hOne : ((1 - alpha) + (1 + alpha) * sumHi) * eps ≤
          max ((1 - aLo) + (1 + aLo) * sumHi) ((1 - aHi) + (1 + aHi) * sumHi) * eps :=
        mul_le_mul_of_nonneg_right hLinAlpha (le_of_lt hepsPos)
      have hLhsNonneg : 0 ≤ (1 / 2 + eps) * (1 - (w i) 3) + (1 / 2 - alpha * eps) * (1 + (w i) i) :=
        add_nonneg (mul_nonneg (by linarith only [hepsPos]) (by linarith only [(hSelf i hi).2]))
          (mul_nonneg (by nlinarith only [hepsPos, hepsHi, hAlphaNonneg, halphaHi, hHalfPos])
            (by linarith only [(hSelf i hi).1]))
      have hMaxNonneg : 0 ≤ max ((1 - aLo) + (1 + aLo) * sumHi) ((1 - aHi) + (1 + aHi) * sumHi) :=
        le_trans (nonneg_of_mul_nonneg_left (by linarith only [hLhsNonneg, hDef, hRhsLe]) hepsPos) hLinAlpha
      exact le_trans hOne (le_trans (mul_le_mul_of_nonneg_left hepsHi hMaxNonneg) hMaxBound)
    have hMinCoeff : (1 / 2 - aHi * epsMax) * ((1 - (w i) 3) + (1 + (w i) i)) ≤
        (1 / 2 + eps) * (1 - (w i) 3) + (1 / 2 - alpha * eps) * (1 + (w i) i) := by
      have hA : 1 / 2 - aHi * epsMax ≤ 1 / 2 + eps := by
        nlinarith only [hepsPos, hepsHi, haLoNonneg, halphaLo, halphaHi]
      have hB : 1 / 2 - aHi * epsMax ≤ 1 / 2 - alpha * eps := by
        nlinarith only [hepsPos, hepsHi, hAlphaNonneg, halphaHi]
      have hPNonneg : 0 ≤ 1 - (w i) 3 := by linarith only [(hSelf i hi).2]
      have hQNonneg : 0 ≤ 1 + (w i) i := by linarith only [(hSelf i hi).1]
      nlinarith only [hA, hB, hPNonneg, hQNonneg]
    have hSumDefLe : (1 - (w i) 3) + (1 + (w i) i) ≤ dNew :=
      le_of_mul_le_mul_left (by linarith only [hMinCoeff, hDef, hRhsLe, hRhsFinal]) hHalfPos
    exact ⟨by linarith only [hSumDefLe, (hSelf i hi).1],
           by linarith only [hSumDefLe, (hSelf i hi).2]⟩
  refine ⟨hdStep, ?_⟩
  intro i k hi hk hik
  -- Same-source minor `(w i) k * (w k) 3 - (w i) 3 * (w k) k ≤ 1`!
  have hMinor := (abs_le.mp (sub_twoByTwo_minor_abs_le_one hMaxDet hBasis
    (hwMem i hi) (hwMem k hk) hk.symm)).1
  -- `hMinor` gives `-1 ≤ (w i) 3 * (w k) k - (w i) k * (w k) 3`, i.e.,
  -- `(w i) k * (w k) 3 + (w i) 3 * (-(w k) k) ≤ 1`!
  have hMainProd : 1 - 2 * dNew ≤ (w i) 3 * (-(w k) k) := by
    have hP : 1 - dNew ≤ (w i) 3 := by linarith only [(hdStep i hi).1]
    have hQ : 1 - dNew ≤ -(w k) k := by linarith only [(hdStep k hk).2]
    have hPQ : (1 - dNew) * (1 - dNew) ≤ (w i) 3 * (-(w k) k) :=
      mul_le_mul hP hQ (le_of_lt hMuPos) (le_trans (le_of_lt hMuPos) hP)
    nlinarith only [hPQ, sq_nonneg dNew]
  have hUpper : (1 - dNew) * (w i) k ≤ (1 - dNew) * oNew := by
    by_cases hPos : 0 ≤ (w i) k
    · have hMul : (1 - dNew) * (w i) k ≤ (w k) 3 * (w i) k :=
        mul_le_mul_of_nonneg_right (by linarith only [(hdStep k hk).1]) hPos
      linarith only [hMinor, hMainProd, hMul, hMinorStep]
    · have hoNonneg : 0 ≤ oNew := by
        have hdNonneg : 0 ≤ dNew := by linarith only [(hdStep i hi).1, (hSelf i hi).2]
        exact nonneg_of_mul_nonneg_right (by linarith only [hdNonneg, hMinorStep]) hMuPos
      nlinarith only [hPos, hMuPos, hoNonneg]
  exact le_of_mul_le_mul_left hUpper hMuPos

/-- **Sign-Aware Two-Branch Asymmetric Active-Positive Determinant Theorem**:
Separates the `0 ≤ u 0 ∧ 0 ≤ u 2` branch (`4 × 4` determinant `![wZero, wOne, wTwo, u]`) from the
one-negative branches `u 2 < 0` (`![wZero, wOne, stdBasis 2, u]`) and `u 0 < 0`
(`![stdBasis 0, wOne, wTwo, u]`), eliminating the pessimistic `-2 * βPos` linear penalty and cutting
the `-βNeg` penalty on `u 3` to zero in the one-negative branches. -/
theorem threeVsOne_asymmetric_active_positive_det_bounds
    {PolarPool : Set (Fin 4 → ℝ)}
    (hMaxDet : ∀ wTuple : Fin 4 → (Fin 4 → ℝ), (∀ r, wTuple r ∈ PolarPool) →
      |(Matrix.of wTuple).det| ≤ 1)
    (hBasis : ∀ k : Fin 4, stdBasis k ∈ PolarPool)
    {μ βNeg βPos : ℝ} (hμLo : 0 ≤ μ) (hβNegLo : 0 ≤ βNeg)
    {wZero wOne wTwo u : Fin 4 → ℝ}
    (hwZero : wZero ∈ PolarPool) (hwOne : wOne ∈ PolarPool)
    (hwTwo : wTwo ∈ PolarPool) (hu : u ∈ PolarPool)
    (huOne : 0 ≤ u 1) (huThree : 0 ≤ u 3)
    (hBZ : -1 ≤ wZero 0 ∧ wZero 0 ≤ -μ ∧
      -βNeg ≤ wZero 1 ∧ wZero 1 ≤ βPos ∧
      -βNeg ≤ wZero 2 ∧ wZero 2 ≤ βPos ∧
      μ ≤ wZero 3 ∧ wZero 3 ≤ 1)
    (hBO : -βNeg ≤ wOne 0 ∧ wOne 0 ≤ βPos ∧
      -1 ≤ wOne 1 ∧ wOne 1 ≤ -μ ∧
      -βNeg ≤ wOne 2 ∧ wOne 2 ≤ βPos ∧
      μ ≤ wOne 3 ∧ wOne 3 ≤ 1)
    (hBTw : -βNeg ≤ wTwo 0 ∧ wTwo 0 ≤ βPos ∧
      -βNeg ≤ wTwo 1 ∧ wTwo 1 ≤ βPos ∧
      -1 ≤ wTwo 2 ∧ wTwo 2 ≤ -μ ∧
      μ ≤ wTwo 3 ∧ wTwo 3 ≤ 1) :
    (0 ≤ u 0 → 0 ≤ u 2 →
      (μ ^ 3 - 2 * βNeg - 3 * (max βNeg βPos) ^ 2) * (u 0 + u 1 + u 2) +
        (μ ^ 3 - 2 * (max βNeg βPos) ^ 3 - 3 * (max βNeg βPos) ^ 2) * u 3 ≤ 1) ∧
    (0 ≤ u 0 → u 2 ≤ 0 →
      (μ ^ 2 - βNeg) * (u 0 + u 1) + (μ ^ 2 - (max βNeg βPos) ^ 2) * u 3 ≤ 1) ∧
    (u 0 ≤ 0 → 0 ≤ u 2 →
      (μ ^ 2 - βNeg) * (u 1 + u 2) + (μ ^ 2 - (max βNeg βPos) ^ 2) * u 3 ≤ 1) := by
  let βMax : ℝ := max βNeg βPos
  have hβNegLe : βNeg ≤ βMax := le_max_left _ _
  have hβPosLe : βPos ≤ βMax := le_max_right _ _
  have hβMaxNonneg : 0 ≤ βMax := le_trans hβNegLo hβNegLe
  have hOffAbs : ∀ {x : ℝ}, -βNeg ≤ x → x ≤ βPos → |x| ≤ βMax := fun hxLo hxHi =>
    abs_le.mpr ⟨by linarith only [hxLo, hβNegLe], by linarith only [hxHi, hβPosLe]⟩
  have hDiagAbs : ∀ {x : ℝ}, μ ≤ x → x ≤ 1 → |x| ≤ 1 := fun hxLo hxHi =>
    abs_le.mpr ⟨by linarith only [hμLo, hxLo], hxHi⟩
  have hNegDiagAbs : ∀ {x : ℝ}, -1 ≤ x → x ≤ -μ → |x| ≤ 1 := fun hxLo hxHi =>
    abs_le.mpr ⟨hxLo, by linarith only [hμLo, hxHi]⟩
  have hProdSq : ∀ {x y : ℝ}, |x| ≤ βMax → |y| ≤ βMax → |x * y| ≤ βMax ^ 2 := by
    intro x y hx hy
    rw [abs_mul, sq]
    exact mul_le_mul hx hy (abs_nonneg _) hβMaxNonneg
  have hProdSqThree : ∀ {x y z : ℝ}, |x| ≤ βMax → |y| ≤ βMax → |z| ≤ 1 →
      |x * y * z| ≤ βMax ^ 2 := by
    intro x y z hx hy hz
    rw [abs_mul]
    calc |x * y| * |z| ≤ βMax ^ 2 * 1 :=
          mul_le_mul (hProdSq hx hy) hz (abs_nonneg _) (sq_nonneg _)
      _ = βMax ^ 2 := mul_one _
  have hProdCube : ∀ {x y z : ℝ}, |x| ≤ βMax → |y| ≤ βMax → |z| ≤ βMax →
      |x * y * z| ≤ βMax ^ 3 := by
    intro x y z hx hy hz
    rw [abs_mul]
    calc |x * y| * |z| ≤ βMax ^ 2 * βMax :=
          mul_le_mul (hProdSq hx hy) hz (abs_nonneg _) (sq_nonneg _)
      _ = βMax ^ 3 := by ring
  have hCubeGe : ∀ (x y z : ℝ), μ ≤ x → μ ≤ y → μ ≤ z → μ ^ 3 ≤ x * y * z := by
    intro x y z hx hy hz
    have hxy : μ ^ 2 ≤ x * y := by rw [sq]; exact mul_le_mul hx hy hμLo (le_trans hμLo hx)
    calc μ ^ 3 = μ ^ 2 * μ := by ring
      _ ≤ (x * y) * z := mul_le_mul hxy hz hμLo (mul_nonneg (le_trans hμLo hx) (le_trans hμLo hy))
      _ = x * y * z := by ring
  have hSqGe : ∀ (x y : ℝ), μ ≤ x → μ ≤ y → μ ^ 2 ≤ x * y := by
    intro x y hx hy; rw [sq]; exact mul_le_mul hx hy hμLo (le_trans hμLo hx)
  have hLinearAsym : ∀ (b p q : ℝ), -βNeg ≤ b → 0 ≤ p → p ≤ 1 → 0 ≤ q → q ≤ 1 →
      -(βNeg : ℝ) ≤ b * p * q := by
    intro b p q hb hpLo hpHi hqLo hqHi
    have hpqLo : 0 ≤ p * q := mul_nonneg hpLo hqLo
    have hpqHi : p * q ≤ 1 := by nlinarith only [hpLo, hpHi, hqLo, hqHi]
    by_cases hbNonneg : 0 ≤ b
    · have hProdNonneg : 0 ≤ b * (p * q) := mul_nonneg hbNonneg hpqLo
      linarith [show b * p * q = b * (p * q) by ring, hProdNonneg, hβNegLo]
    · have hMul : (-b) * (p * q) ≤ βNeg * 1 :=
        mul_le_mul (by linarith only [hb]) hpqHi hpqLo hβNegLo
      linarith [show b * p * q = -((-b) * (p * q)) by ring, hMul]
  have hLinearTwo : ∀ (b p : ℝ), -βNeg ≤ b → 0 ≤ p → p ≤ 1 → -(βNeg : ℝ) ≤ b * p := by
    intro b p hb hpLo hpHi
    have h := hLinearAsym b p 1 hb hpLo hpHi zero_le_one le_rfl
    simpa only [mul_one] using h
  have hAbsZZero := hNegDiagAbs hBZ.1 hBZ.2.1
  have hAbsZOne := hOffAbs hBZ.2.2.1 hBZ.2.2.2.1
  have hAbsZTwo := hOffAbs hBZ.2.2.2.2.1 hBZ.2.2.2.2.2.1
  have hAbsZThree := hDiagAbs hBZ.2.2.2.2.2.2.1 hBZ.2.2.2.2.2.2.2
  have hAbsOZero := hOffAbs hBO.1 hBO.2.1
  have hAbsOOne := hNegDiagAbs hBO.2.2.1 hBO.2.2.2.1
  have hAbsOTwo := hOffAbs hBO.2.2.2.2.1 hBO.2.2.2.2.2.1
  have hAbsOThree := hDiagAbs hBO.2.2.2.2.2.2.1 hBO.2.2.2.2.2.2.2
  have hAbsTwZero := hOffAbs hBTw.1 hBTw.2.1
  have hAbsTwOne := hOffAbs hBTw.2.2.1 hBTw.2.2.2.1
  have hAbsTwTwo := hNegDiagAbs hBTw.2.2.2.2.1 hBTw.2.2.2.2.2.1
  have hAbsTwThree := hDiagAbs hBTw.2.2.2.2.2.2.1 hBTw.2.2.2.2.2.2.2
  refine ⟨?_, ?_, ?_⟩
  · intro huZero huTwo
    have hDet := (abs_le.mp (hMaxDet ![wZero, wOne, wTwo, u] fun idx =>
      match idx with
      | ⟨0, _⟩ => hwZero
      | ⟨1, _⟩ => hwOne
      | ⟨2, _⟩ => hwTwo
      | ⟨3, _⟩ => hu)).1
    have hNegDet : -(Matrix.of ![wZero, wOne, wTwo, u]).det ≤ 1 := by linarith only [hDet]
    rw [sub_det_four_rows_eq] at hNegDet
    have hCofZero : μ ^ 3 - 2 * βNeg - 3 * βMax ^ 2 ≤ subDetThreeCols 1 2 3 wZero wOne wTwo := by
      have hM := hCubeGe (wZero 3) (-wOne 1) (-wTwo 2) hBZ.2.2.2.2.2.2.1
        (by linarith only [hBO.2.2.2.1]) (by linarith only [hBTw.2.2.2.2.2.1])
      have hLFirst := hLinearAsym (wZero 1) (wOne 3) (-wTwo 2) hBZ.2.2.1
        (le_trans hμLo hBO.2.2.2.2.2.2.1) hBO.2.2.2.2.2.2.2
        (by linarith only [hμLo, hBTw.2.2.2.2.2.1]) (by linarith only [hBTw.2.2.2.2.1])
      have hLSecond := hLinearAsym (wZero 2) (-wOne 1) (wTwo 3) hBZ.2.2.2.2.1
        (by linarith only [hμLo, hBO.2.2.2.1]) (by linarith only [hBO.2.2.1])
        (le_trans hμLo hBTw.2.2.2.2.2.2.1) hBTw.2.2.2.2.2.2.2
      have hQFirst := (abs_le.mp (hProdSqThree hAbsZOne hAbsOTwo hAbsTwThree)).1
      have hQSecond := (abs_le.mp (hProdSqThree hAbsZTwo hAbsTwOne hAbsOThree)).1
      have hQThird := (abs_le.mp (hProdSqThree hAbsOTwo hAbsTwOne hAbsZThree)).2
      dsimp [subDetThreeCols]
      have hId : wZero 1 * wOne 2 * wTwo 3 + wZero 2 * wOne 3 * wTwo 1 +
          wZero 3 * wOne 1 * wTwo 2 - wZero 1 * wOne 3 * wTwo 2 -
          wZero 2 * wOne 1 * wTwo 3 - wZero 3 * wOne 2 * wTwo 1 =
          wZero 3 * (-wOne 1) * (-wTwo 2) + wZero 1 * wOne 3 * (-wTwo 2) +
          wZero 2 * (-wOne 1) * wTwo 3 + (wZero 1 * wOne 2 * wTwo 3) +
          (wZero 2 * wTwo 1 * wOne 3) - (wOne 2 * wTwo 1 * wZero 3) := by ring
      linarith only [hId, hM, hLFirst, hLSecond, hQFirst, hQSecond, hQThird]
    have hCofOne : μ ^ 3 - 2 * βNeg - 3 * βMax ^ 2 ≤ -subDetThreeCols 0 2 3 wZero wOne wTwo := by
      have hM := hCubeGe (-wZero 0) (wOne 3) (-wTwo 2) (by linarith only [hBZ.2.1])
        hBO.2.2.2.2.2.2.1 (by linarith only [hBTw.2.2.2.2.2.1])
      have hLFirst := hLinearAsym (wOne 0) (wZero 3) (-wTwo 2) hBO.1
        (le_trans hμLo hBZ.2.2.2.2.2.2.1) hBZ.2.2.2.2.2.2.2
        (by linarith only [hμLo, hBTw.2.2.2.2.2.1]) (by linarith only [hBTw.2.2.2.2.1])
      have hLSecond := hLinearAsym (wOne 2) (-wZero 0) (wTwo 3) hBO.2.2.2.2.1
        (by linarith only [hμLo, hBZ.2.1]) (by linarith only [hBZ.1])
        (le_trans hμLo hBTw.2.2.2.2.2.2.1) hBTw.2.2.2.2.2.2.2
      have hQFirst := (abs_le.mp (hProdSqThree hAbsZTwo hAbsTwZero hAbsOThree)).2
      have hQSecond := (abs_le.mp (hProdSqThree hAbsZTwo hAbsOZero hAbsTwThree)).1
      have hQThird := (abs_le.mp (hProdSqThree hAbsOTwo hAbsTwZero hAbsZThree)).1
      dsimp [subDetThreeCols]
      have hId : -(wZero 0 * wOne 2 * wTwo 3 + wZero 2 * wOne 3 * wTwo 0 +
          wZero 3 * wOne 0 * wTwo 2 - wZero 0 * wOne 3 * wTwo 2 -
          wZero 2 * wOne 0 * wTwo 3 - wZero 3 * wOne 2 * wTwo 0) =
          (-wZero 0) * wOne 3 * (-wTwo 2) + wOne 0 * wZero 3 * (-wTwo 2) +
          wOne 2 * (-wZero 0) * wTwo 3 - (wZero 2 * wTwo 0 * wOne 3) +
          (wZero 2 * wOne 0 * wTwo 3) + (wOne 2 * wTwo 0 * wZero 3) := by ring
      linarith only [hId, hM, hLFirst, hLSecond, hQFirst, hQSecond, hQThird]
    have hCofTwo : μ ^ 3 - 2 * βNeg - 3 * βMax ^ 2 ≤ subDetThreeCols 0 1 3 wZero wOne wTwo := by
      have hM := hCubeGe (-wZero 0) (-wOne 1) (wTwo 3) (by linarith only [hBZ.2.1])
        (by linarith only [hBO.2.2.2.1]) hBTw.2.2.2.2.2.2.1
      have hLFirst := hLinearAsym (wTwo 1) (-wZero 0) (wOne 3) hBTw.2.2.1
        (by linarith only [hμLo, hBZ.2.1]) (by linarith only [hBZ.1])
        (le_trans hμLo hBO.2.2.2.2.2.2.1) hBO.2.2.2.2.2.2.2
      have hLSecond := hLinearAsym (wTwo 0) (wZero 3) (-wOne 1) hBTw.1
        (le_trans hμLo hBZ.2.2.2.2.2.2.1) hBZ.2.2.2.2.2.2.2
        (by linarith only [hμLo, hBO.2.2.2.1]) (by linarith only [hBO.2.2.1])
      have hQFirst := (abs_le.mp (hProdSqThree hAbsZOne hAbsTwZero hAbsOThree)).1
      have hQSecond := (abs_le.mp (hProdSqThree hAbsOZero hAbsTwOne hAbsZThree)).1
      have hQThird := (abs_le.mp (hProdSqThree hAbsZOne hAbsOZero hAbsTwThree)).2
      dsimp [subDetThreeCols]
      have hId : wZero 0 * wOne 1 * wTwo 3 + wZero 1 * wOne 3 * wTwo 0 +
          wZero 3 * wOne 0 * wTwo 1 - wZero 0 * wOne 3 * wTwo 1 -
          wZero 1 * wOne 0 * wTwo 3 - wZero 3 * wOne 1 * wTwo 0 =
          (-wZero 0) * (-wOne 1) * wTwo 3 + wTwo 1 * (-wZero 0) * wOne 3 +
          wTwo 0 * wZero 3 * (-wOne 1) + (wZero 1 * wTwo 0 * wOne 3) +
          (wOne 0 * wTwo 1 * wZero 3) - (wZero 1 * wOne 0 * wTwo 3) := by ring
      linarith only [hId, hM, hLFirst, hLSecond, hQFirst, hQSecond, hQThird]
    have hCofThree : μ ^ 3 - 2 * βMax ^ 3 - 3 * βMax ^ 2 ≤
        -subDetThreeCols 0 1 2 wZero wOne wTwo := by
      have hM := hCubeGe (-wZero 0) (-wOne 1) (-wTwo 2) (by linarith only [hBZ.2.1])
        (by linarith only [hBO.2.2.2.1]) (by linarith only [hBTw.2.2.2.2.2.1])
      have hCFirst := (abs_le.mp (hProdCube hAbsZOne hAbsOTwo hAbsTwZero)).2
      have hCSecond := (abs_le.mp (hProdCube hAbsZTwo hAbsOZero hAbsTwOne)).2
      have hQFirst := (abs_le.mp (hProdSqThree hAbsOTwo hAbsTwOne hAbsZZero)).1
      have hQSecond := (abs_le.mp (hProdSqThree hAbsZOne hAbsOZero hAbsTwTwo)).1
      have hQThird := (abs_le.mp (hProdSqThree hAbsZTwo hAbsTwZero hAbsOOne)).1
      dsimp [subDetThreeCols]
      have hId : -(wZero 0 * wOne 1 * wTwo 2 + wZero 1 * wOne 2 * wTwo 0 +
          wZero 2 * wOne 0 * wTwo 1 - wZero 0 * wOne 2 * wTwo 1 -
          wZero 1 * wOne 0 * wTwo 2 - wZero 2 * wOne 1 * wTwo 0) =
          (-wZero 0) * (-wOne 1) * (-wTwo 2) - (wZero 1 * wOne 2 * wTwo 0) -
          (wZero 2 * wOne 0 * wTwo 1) + (wOne 2 * wTwo 1 * wZero 0) +
          (wZero 1 * wOne 0 * wTwo 2) + (wZero 2 * wTwo 0 * wOne 1) := by ring
      linarith only [hId, hM, hCFirst, hCSecond, hQFirst, hQSecond, hQThird]
    have hMZero := mul_le_mul_of_nonneg_right hCofZero huZero
    have hMOne := mul_le_mul_of_nonneg_right hCofOne huOne
    have hMTwo := mul_le_mul_of_nonneg_right hCofTwo huTwo
    have hMThree := mul_le_mul_of_nonneg_right hCofThree huThree
    dsimp [βMax] at hMZero hMOne hMTwo hMThree
    linarith only [hNegDet, hMZero, hMOne, hMTwo, hMThree]
  · intro huZero _huTwo
    have hBasisTwo : stdBasis 2 ∈ PolarPool := hBasis 2
    have hDet := (abs_le.mp (hMaxDet ![wZero, wOne, stdBasis 2, u] fun idx =>
      match idx with
      | ⟨0, _⟩ => hwZero
      | ⟨1, _⟩ => hwOne
      | ⟨2, _⟩ => hBasisTwo
      | ⟨3, _⟩ => hu)).2
    rw [sub_det_four_rows_eq] at hDet
    have hSB : stdBasis 2 0 = 0 ∧ stdBasis 2 1 = 0 ∧ stdBasis 2 2 = 1 ∧ stdBasis 2 3 = 0 := by
      simp [stdBasis]
    dsimp [subDetThreeCols] at hDet
    rw [hSB.1, hSB.2.1, hSB.2.2.1, hSB.2.2.2] at hDet
    have hCofZero : μ ^ 2 - βNeg ≤ wZero 3 * (-wOne 1) + wZero 1 * wOne 3 := by
      have hM := hSqGe (wZero 3) (-wOne 1) hBZ.2.2.2.2.2.2.1 (by linarith only [hBO.2.2.2.1])
      have hL := hLinearTwo (wZero 1) (wOne 3) hBZ.2.2.1 (le_trans hμLo hBO.2.2.2.2.2.2.1)
        hBO.2.2.2.2.2.2.2
      linarith only [hM, hL]
    have hCofOne : μ ^ 2 - βNeg ≤ (-wZero 0) * wOne 3 + wZero 3 * wOne 0 := by
      have hM := hSqGe (-wZero 0) (wOne 3) (by linarith only [hBZ.2.1]) hBO.2.2.2.2.2.2.1
      have hL := hLinearTwo (wOne 0) (wZero 3) hBO.1 (le_trans hμLo hBZ.2.2.2.2.2.2.1)
        hBZ.2.2.2.2.2.2.2
      linarith only [hM, hL]
    have hCofThree : μ ^ 2 - βMax ^ 2 ≤ (-wZero 0) * (-wOne 1) - wZero 1 * wOne 0 := by
      have hM := hSqGe (-wZero 0) (-wOne 1) (by linarith only [hBZ.2.1])
        (by linarith only [hBO.2.2.2.1])
      have hQ := (abs_le.mp (hProdSq hAbsZOne hAbsOZero)).2
      linarith only [hM, hQ]
    have hMZero := mul_le_mul_of_nonneg_right hCofZero huZero
    have hMOne := mul_le_mul_of_nonneg_right hCofOne huOne
    have hMThree := mul_le_mul_of_nonneg_right hCofThree huThree
    dsimp [βMax] at hMThree
    have hExpand : -u 0 * (wZero 1 * wOne 2 * 0 + wZero 2 * wOne 3 * 0 + wZero 3 * wOne 1 * 1 -
          wZero 1 * wOne 3 * 1 - wZero 2 * wOne 1 * 0 - wZero 3 * wOne 2 * 0) +
        u 1 * (wZero 0 * wOne 2 * 0 + wZero 2 * wOne 3 * 0 + wZero 3 * wOne 0 * 1 -
          wZero 0 * wOne 3 * 1 - wZero 2 * wOne 0 * 0 - wZero 3 * wOne 2 * 0) -
        u 2 * (wZero 0 * wOne 1 * 0 + wZero 1 * wOne 3 * 0 + wZero 3 * wOne 0 * 0 -
          wZero 0 * wOne 3 * 0 - wZero 1 * wOne 0 * 0 - wZero 3 * wOne 1 * 0) +
        u 3 * (wZero 0 * wOne 1 * 1 + wZero 1 * wOne 2 * 0 + wZero 2 * wOne 0 * 0 -
          wZero 0 * wOne 2 * 0 - wZero 1 * wOne 0 * 1 - wZero 2 * wOne 1 * 0) =
        (wZero 3 * (-wOne 1) + wZero 1 * wOne 3) * u 0 +
        ((-wZero 0) * wOne 3 + wZero 3 * wOne 0) * u 1 +
        ((-wZero 0) * (-wOne 1) - wZero 1 * wOne 0) * u 3 := by ring
    linarith only [hDet, hExpand, hMZero, hMOne, hMThree]
  · intro _huZero huTwo
    have hBasisZero : stdBasis 0 ∈ PolarPool := hBasis 0
    have hDet := (abs_le.mp (hMaxDet ![stdBasis 0, wOne, wTwo, u] fun idx =>
      match idx with
      | ⟨0, _⟩ => hBasisZero
      | ⟨1, _⟩ => hwOne
      | ⟨2, _⟩ => hwTwo
      | ⟨3, _⟩ => hu)).2
    rw [sub_det_four_rows_eq] at hDet
    have hSB : stdBasis 0 0 = 1 ∧ stdBasis 0 1 = 0 ∧ stdBasis 0 2 = 0 ∧ stdBasis 0 3 = 0 := by
      simp [stdBasis]
    dsimp [subDetThreeCols] at hDet
    rw [hSB.1, hSB.2.1, hSB.2.2.1, hSB.2.2.2] at hDet
    have hCofOne : μ ^ 2 - βNeg ≤ wOne 3 * (-wTwo 2) + wOne 2 * wTwo 3 := by
      have hM := hSqGe (wOne 3) (-wTwo 2) hBO.2.2.2.2.2.2.1 (by linarith only [hBTw.2.2.2.2.2.1])
      have hL := hLinearTwo (wOne 2) (wTwo 3) hBO.2.2.2.2.1 (le_trans hμLo hBTw.2.2.2.2.2.2.1)
        hBTw.2.2.2.2.2.2.2
      linarith only [hM, hL]
    have hCofTwo : μ ^ 2 - βNeg ≤ (-wOne 1) * wTwo 3 + wOne 3 * wTwo 1 := by
      have hM := hSqGe (-wOne 1) (wTwo 3) (by linarith only [hBO.2.2.2.1]) hBTw.2.2.2.2.2.2.1
      have hL := hLinearTwo (wTwo 1) (wOne 3) hBTw.2.2.1 (le_trans hμLo hBO.2.2.2.2.2.2.1)
        hBO.2.2.2.2.2.2.2
      linarith only [hM, hL]
    have hCofThree : μ ^ 2 - βMax ^ 2 ≤ (-wOne 1) * (-wTwo 2) - wOne 2 * wTwo 1 := by
      have hM := hSqGe (-wOne 1) (-wTwo 2) (by linarith only [hBO.2.2.2.1])
        (by linarith only [hBTw.2.2.2.2.2.1])
      have hQ := (abs_le.mp (hProdSq hAbsOTwo hAbsTwOne)).2
      linarith only [hM, hQ]
    have hMOne := mul_le_mul_of_nonneg_right hCofOne huOne
    have hMTwo := mul_le_mul_of_nonneg_right hCofTwo huTwo
    have hMThree := mul_le_mul_of_nonneg_right hCofThree huThree
    dsimp [βMax] at hMThree
    have hExpand : -u 0 * (0 * wOne 2 * wTwo 3 + 0 * wOne 3 * wTwo 1 + 0 * wOne 1 * wTwo 2 -
          0 * wOne 3 * wTwo 2 - 0 * wOne 1 * wTwo 3 - 0 * wOne 2 * wTwo 1) +
        u 1 * (1 * wOne 2 * wTwo 3 + 0 * wOne 3 * wTwo 0 + 0 * wOne 0 * wTwo 2 -
          1 * wOne 3 * wTwo 2 - 0 * wOne 0 * wTwo 3 - 0 * wOne 2 * wTwo 0) -
        u 2 * (1 * wOne 1 * wTwo 3 + 0 * wOne 3 * wTwo 0 + 0 * wOne 0 * wTwo 1 -
          1 * wOne 3 * wTwo 1 - 0 * wOne 0 * wTwo 3 - 0 * wOne 1 * wTwo 0) +
        u 3 * (1 * wOne 1 * wTwo 2 + 0 * wOne 2 * wTwo 0 + 0 * wOne 0 * wTwo 1 -
          1 * wOne 2 * wTwo 1 - 0 * wOne 0 * wTwo 2 - 0 * wOne 1 * wTwo 0) =
        (wOne 3 * (-wTwo 2) + wOne 2 * wTwo 3) * u 1 +
        ((-wOne 1) * wTwo 3 + wOne 3 * wTwo 1) * u 2 +
        ((-wOne 1) * (-wTwo 2) - wOne 2 * wTwo 1) * u 3 := by ring
    linarith only [hDet, hExpand, hMOne, hMTwo, hMThree]

/-! ## Section 3: Sub-Eighth `3`-vs-`1` Strip Closures (`1 / 48` Universal, `1 / 40`, `1 / 36`, `1 / 32`) -/

private lemma sub_hub_offDiag_sum_le_two_mul
    {w : Fin 4 → (Fin 4 → ℝ)} {oBound : ℝ}
    (ho : ∀ i k : Fin 4, i ≠ 3 → k ≠ 3 → k ≠ i → (w i) k ≤ oBound) :
    ∀ i : Fin 4, i ≠ 3 →
      (∑ k ∈ (Finset.univ.erase (3 : Fin 4)).erase i, (w i) k) ≤ 2 * oBound := by
  intro i hi
  fin_cases i <;> dsimp at hi ⊢
  · have hSet : (Finset.univ.erase (3 : Fin 4)).erase 0 = {1, 2} := by decide
    rw [hSet, Finset.sum_pair (by decide)]
    linarith only [ho 0 1 (by decide) (by decide) (by decide),
      ho 0 2 (by decide) (by decide) (by decide)]
  · have hSet : (Finset.univ.erase (3 : Fin 4)).erase 1 = {0, 2} := by decide
    rw [hSet, Finset.sum_pair (by decide)]
    linarith only [ho 1 0 (by decide) (by decide) (by decide),
      ho 1 2 (by decide) (by decide) (by decide)]
  · have hSet : (Finset.univ.erase (3 : Fin 4)).erase 2 = {0, 1} := by decide
    rw [hSet, Finset.sum_pair (by decide)]
    linarith only [ho 2 0 (by decide) (by decide) (by decide),
      ho 2 1 (by decide) (by decide) (by decide)]
  · exact False.elim (hi rfl)

/-- Zero-round inner-ring `2 × 2` minor bound on the off-diagonal sum of any polar vector `v` across
the two non-`i` inner-ring coordinates: `∑_{k ∈ {0, 1, 2} \ {i}} v k ≤ (1 + 2 * epsMax) / (1 - 2 * epsMax)`. -/
theorem threeVsOne_hub_offDiag_sum_init_le
    {PointPool PolarPool : Set (Fin 4 → ℝ)} {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha epsMax : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps) (hepsHi : eps ≤ epsMax) (hEpsMaxHi : epsMax < (1 / 2 : ℝ))
    (hChords : ∀ r : Fin 4, c r ∈ PointPool ∧ c r - stdBasis r ∈ PointPool)
    (hPolar : ∀ v ∈ PolarPool, ∀ x ∈ PointPool, ∀ y ∈ PointPool,
      |∑ r : Fin 4, v r * (x r - y r)| ≤ 1)
    (hMaxDet : ∀ wTuple : Fin 4 → (Fin 4 → ℝ), (∀ r, wTuple r ∈ PolarPool) →
      |(Matrix.of wTuple).det| ≤ 1)
    (hBasis : ∀ r : Fin 4, stdBasis r ∈ PolarPool)
    (hPairs : ∀ p q : Fin 4, p ≠ q →
      ∃ wPair ∈ PolarPool, (∑ r : Fin 4, wPair r * (c p r - c q r)) = 1)
    {v : Fin 4 → ℝ} (hvMem : v ∈ PolarPool) {i : Fin 4} (hi : i ≠ 3) :
    (∑ k ∈ (Finset.univ.erase (3 : Fin 4)).erase i, v k) ≤
      (1 + 2 * epsMax) / (1 - 2 * epsMax) := by
  have hCoordLeOne : ∀ r : Fin 4, v r ≤ 1 := by
    intro r
    have hP := (abs_le.mp (hPolar v hvMem (c r) (hChords r).1 (c r - stdBasis r) (hChords r).2)).2
    have hSimp : (∑ s : Fin 4, v s * (c r s - (c r - stdBasis r) s)) = v r := by
      fin_cases r <;> simp [stdBasis]
    rwa [hSimp] at hP
  have hPairBound : ∀ k m : Fin 4, k ≠ 3 → m ≠ 3 → k ≠ m →
      v k + v m ≤ (1 + 2 * epsMax) / (1 - 2 * epsMax) := by
    intro k m hk hm hkm
    obtain ⟨wIn, hwInMem, hwInEq⟩ := hPairs m k hkm.symm
    have hDenPos : 0 < 1 + 2 * eps := by linarith only [hepsPos]
    have hDef := threeVsOne_inner_ring_deficit_eq hc hkm.symm hm hk (ne_of_gt hDenPos) hwInEq
    have hwInM : wIn m ≤ 1 := by
      have hP := (abs_le.mp (hPolar wIn hwInMem (c m) (hChords m).1
        (c m - stdBasis m) (hChords m).2)).2
      have hSimp : (∑ s : Fin 4, wIn s * (c m s - (c m - stdBasis m) s)) = wIn m := by
        fin_cases m <;> simp [stdBasis]
      rwa [hSimp] at hP
    have hwInK : -1 ≤ wIn k := by
      have hP := (abs_le.mp (hPolar wIn hwInMem (c k) (hChords k).1
        (c k - stdBasis k) (hChords k).2)).1
      have hSimp : (∑ s : Fin 4, wIn s * (c k s - (c k - stdBasis k) s)) = wIn k := by
        fin_cases k <;> simp [stdBasis]
      rwa [hSimp] at hP
    let rCur : ℝ := (1 - 2 * eps) / (1 + 2 * eps)
    let rMin : ℝ := (1 - 2 * epsMax) / (1 + 2 * epsMax)
    have hDenMaxPos : 0 < 1 + 2 * epsMax := by linarith only [hepsPos, hepsHi]
    have hNumMaxPos : 0 < 1 - 2 * epsMax := by linarith only [hEpsMaxHi]
    have hrMinPos : 0 < rMin := div_pos hNumMaxPos hDenMaxPos
    have hrMinLeOne : rMin ≤ 1 := by
      dsimp [rMin]; rw [div_le_one hDenMaxPos]; linarith only [hepsPos, hepsHi]
    have hrMinLeCur : rMin ≤ rCur := by
      dsimp [rMin, rCur]; rw [div_le_div_iff₀ hDenMaxPos hDenPos]
      nlinarith only [hepsPos, hepsHi]
    have hRCurId : 1 - rCur = (4 * eps) / (1 + 2 * eps) := by
      dsimp [rCur]; field_simp [ne_of_gt hDenPos]; ring
    have hwInMLo : rMin ≤ wIn m := by linarith only [hDef, hRCurId, hwInK, hrMinLeCur]
    have hwInKHi : rMin ≤ -wIn k := by linarith only [hDef, hRCurId, hwInM, hrMinLeCur]
    have hMinor := (abs_le.mp (sub_twoByTwo_minor_abs_le_one hMaxDet hBasis hvMem hwInMem hkm)).2
    have hProdLe : rMin * (v k + v m) ≤ 1 := by
      by_cases hvk : 0 ≤ v k
      · by_cases hvm : 0 ≤ v m
        · have hA := mul_le_mul_of_nonneg_right hwInMLo hvk
          have hB := mul_le_mul_of_nonneg_right hwInKHi hvm
          linarith only [hA, hB, hMinor]
        · have hSumLeOne : v k + v m ≤ 1 := by linarith only [hCoordLeOne k, hvm]
          nlinarith only [hSumLeOne, hrMinPos, hrMinLeOne]
      · have hSumLeOne : v k + v m ≤ 1 := by linarith only [hvk, hCoordLeOne m]
        nlinarith only [hSumLeOne, hrMinPos, hrMinLeOne]
    have hInv : 1 / rMin = (1 + 2 * epsMax) / (1 - 2 * epsMax) := by
      dsimp [rMin]; field_simp [ne_of_gt hDenMaxPos, ne_of_gt hNumMaxPos]
    rw [← hInv, le_div_iff₀ hrMinPos, mul_comm]
    exact hProdLe
  fin_cases i <;> dsimp at hi ⊢
  · have hSet : (Finset.univ.erase (3 : Fin 4)).erase 0 = {1, 2} := by decide
    rw [hSet, Finset.sum_pair (by decide)]
    exact hPairBound 1 2 (by decide) (by decide) (by decide)
  · have hSet : (Finset.univ.erase (3 : Fin 4)).erase 1 = {0, 2} := by decide
    rw [hSet, Finset.sum_pair (by decide)]
    exact hPairBound 0 2 (by decide) (by decide) (by decide)
  · have hSet : (Finset.univ.erase (3 : Fin 4)).erase 2 = {0, 1} := by decide
    rw [hSet, Finset.sum_pair (by decide)]
    exact hPairBound 0 1 (by decide) (by decide) (by decide)
  · exact False.elim (hi rfl)

private inductive PinchingScheduleValid (epsMax aLo aHi : ℝ) :
    ℝ → List (ℝ × ℝ) → ℝ → ℝ → Prop
  | single (sumHi dNew oNew : ℝ)
      (hDefLo : ((1 - aLo) + (1 + aLo) * sumHi) * epsMax ≤ (1 / 2 - aHi * epsMax) * dNew)
      (hDefHi : ((1 - aHi) + (1 + aHi) * sumHi) * epsMax ≤ (1 / 2 - aHi * epsMax) * dNew)
      (hMuPos : 0 < 1 - dNew)
      (hMinor : 2 * dNew ≤ (1 - dNew) * oNew) :
      PinchingScheduleValid epsMax aLo aHi sumHi [(dNew, oNew)] dNew oNew
  | cons (sumHi dStep oStep dFin oFin : ℝ) (rest : List (ℝ × ℝ))
      (hDefLo : ((1 - aLo) + (1 + aLo) * sumHi) * epsMax ≤ (1 / 2 - aHi * epsMax) * dStep)
      (hDefHi : ((1 - aHi) + (1 + aHi) * sumHi) * epsMax ≤ (1 / 2 - aHi * epsMax) * dStep)
      (hMuPos : 0 < 1 - dStep)
      (hMinor : 2 * dStep ≤ (1 - dStep) * oStep)
      (hRest : PinchingScheduleValid epsMax aLo aHi (2 * oStep) rest dFin oFin) :
      PinchingScheduleValid epsMax aLo aHi sumHi ((dStep, oStep) :: rest) dFin oFin

private lemma sub_run_pinching_schedule
    {PointPool PolarPool : Set (Fin 4 → ℝ)} {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    {epsMax aLo aHi sumHi dFin oFin : ℝ} {sched : List (ℝ × ℝ)}
    (hepsPos : 0 < eps) (hepsHi : eps ≤ epsMax)
    (halphaLo : aLo ≤ alpha) (halphaHi : alpha ≤ aHi) (haLoNonneg : 0 ≤ aLo)
    (hHalfPos : 0 < 1 / 2 - aHi * epsMax)
    (hChords : ∀ r : Fin 4, c r ∈ PointPool ∧ c r - stdBasis r ∈ PointPool)
    (hPolar : ∀ v ∈ PolarPool, ∀ x ∈ PointPool, ∀ y ∈ PointPool,
      |∑ r : Fin 4, v r * (x r - y r)| ≤ 1)
    (hMaxDet : ∀ wTuple : Fin 4 → (Fin 4 → ℝ), (∀ r, wTuple r ∈ PolarPool) →
      |(Matrix.of wTuple).det| ≤ 1)
    (hBasis : ∀ r : Fin 4, stdBasis r ∈ PolarPool)
    {w : Fin 4 → (Fin 4 → ℝ)}
    (hwMem : ∀ i : Fin 4, i ≠ 3 → w i ∈ PolarPool)
    (hwEq : ∀ i : Fin 4, i ≠ 3 → (∑ r : Fin 4, w i r * (c 3 r - c i r)) = 1)
    (hValid : PinchingScheduleValid epsMax aLo aHi sumHi sched dFin oFin)
    (hSumInit : ∀ i : Fin 4, i ≠ 3 →
      (∑ k ∈ (Finset.univ.erase (3 : Fin 4)).erase i, w i k) ≤ sumHi) :
    0 < 1 - dFin ∧
    (∀ i : Fin 4, i ≠ 3 → 1 - (w i) 3 ≤ dFin ∧ 1 + (w i) i ≤ dFin) ∧
    (∀ i k : Fin 4, i ≠ 3 → k ≠ 3 → k ≠ i → (w i) k ≤ oFin) := by
  induction hValid with
  | single sumCur dNew oNew hDefLo hDefHi hMuPos hMinor =>
    exact ⟨hMuPos, threeVsOne_hub_pinching_step hc hepsPos hepsHi halphaLo halphaHi haLoNonneg
      hHalfPos hDefLo hDefHi hMuPos hMinor hChords hPolar hMaxDet hBasis hwMem hwEq hSumInit⟩
  | cons sumCur dStep oStep dEnd oEnd _ hDefLo hDefHi hMuPos hMinor _ ih =>
    obtain ⟨_, hoStep⟩ := threeVsOne_hub_pinching_step hc hepsPos hepsHi halphaLo halphaHi
      haLoNonneg hHalfPos hDefLo hDefHi hMuPos hMinor hChords hPolar hMaxDet hBasis
      hwMem hwEq hSumInit
    exact ih (sub_hub_offDiag_sum_le_two_mul hoStep)

private lemma not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_pinched_box
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    {epsLo epsMax aLo aHi dFin oFin : ℝ} {sched : List (ℝ × ℝ)}
    {yAFirst yASecond yBFirst yBSecond yBThird : ℝ}
    (hepsPos : 0 < eps) (hepsLo : epsLo ≤ eps) (hepsHi : eps ≤ epsMax)
    (hEpsLoNonneg : 0 ≤ epsLo) (hEpsMaxLtQuarter : epsMax < (1 / 4 : ℝ))
    (haLoNonneg : 0 ≤ aLo) (halphaLo : aLo ≤ alpha) (halphaHi : alpha ≤ aHi) (haHiLeOne : aHi ≤ 1)
    (hHalfPos : 0 < 1 / 2 - aHi * epsMax)
    (hValid : PinchingScheduleValid epsMax aLo aHi ((1 + 2 * epsMax) / (1 - 2 * epsMax))
      sched dFin oFin)
    (hyAFirst : 0 ≤ yAFirst) (hyASecond : 0 ≤ yASecond)
    (hyBFirst : 0 ≤ yBFirst) (hyBSecond : 0 ≤ yBSecond) (hyBThird : 0 ≤ yBThird)
    (hAS : 1 / 2 + aHi * epsMax + yAFirst * (1 / 2 + aHi) - yASecond * (epsLo / 2) ≤
      (1 - dFin) ^ 3 - 2 * (1 - ((1 - 2 * epsMax) / (1 + 2 * epsMax)) * (1 - dFin)) -
        3 * (max (1 - ((1 - 2 * epsMax) / (1 + 2 * epsMax)) * (1 - dFin)) oFin) ^ 2)
    (hAUOne : 1 / 2 + aHi * epsMax - yAFirst * (1 - aHi) + yASecond * (1 / 2 - epsLo) <
      (1 - dFin) ^ 3 - 2 * (1 - ((1 - 2 * epsMax) / (1 + 2 * epsMax)) * (1 - dFin)) -
        3 * (max (1 - ((1 - 2 * epsMax) / (1 + 2 * epsMax)) * (1 - dFin)) oFin) ^ 2)
    (hAUThree : 1 - yASecond * (1 / 2 + epsLo) ≤
      (1 - dFin) ^ 3 -
        2 * (max (1 - ((1 - 2 * epsMax) / (1 + 2 * epsMax)) * (1 - dFin)) oFin) ^ 3 -
        3 * (max (1 - ((1 - 2 * epsMax) / (1 + 2 * epsMax)) * (1 - dFin)) oFin) ^ 2)
    (hBNeg : (1 / 2 - aLo * epsLo) - yBFirst * (1 / 2 + aHi) + yBSecond * (epsLo / 2) -
      yBThird * (1 / 2 + aLo * epsLo) ≤ 0)
    (hBPos : (1 / 2 + aHi * epsMax) + yBFirst * (1 / 2 + aHi) - yBSecond * (epsLo / 2) +
      yBThird * ((1 + aHi) * epsMax) ≤
      (1 - dFin) ^ 2 - (1 - ((1 - 2 * epsMax) / (1 + 2 * epsMax)) * (1 - dFin)))
    (hBUOne : (1 / 2 + aHi * epsMax) - yBFirst * (1 - aHi) + yBSecond * (1 / 2 - epsLo) +
      yBThird * ((1 + aHi) * epsMax) <
      (1 - dFin) ^ 2 - (1 - ((1 - 2 * epsMax) / (1 + 2 * epsMax)) * (1 - dFin)))
    (hBUThree : 1 - yBSecond * (1 / 2 + epsLo) + yBThird * (1 / 2 + epsMax) ≤
      (1 - dFin) ^ 2 -
        (max (1 - ((1 - 2 * epsMax) / (1 + 2 * epsMax)) * (1 - dFin)) oFin) ^ 2) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  rintro ⟨_, _, _, PointPool, PolarPool, hCube, hChords, hPolar, hMaxDet, hBasis,
    hPairs, hBlocks⟩
  obtain ⟨wZero, hwZeroMem, hwZeroEq⟩ := hPairs 3 0 (by decide)
  obtain ⟨wOne, hwOneMem, hwOneEq⟩ := hPairs 3 1 (by decide)
  obtain ⟨wTwo, hwTwoMem, hwTwoEq⟩ := hPairs 3 2 (by decide)
  let wFam : Fin 4 → (Fin 4 → ℝ) := ![wZero, wOne, wTwo, fun _ => 0]
  have hwFamMem : ∀ i : Fin 4, i ≠ 3 → wFam i ∈ PolarPool := by
    intro i hi; fin_cases i <;> dsimp [wFam] at hi ⊢
    · exact hwZeroMem
    · exact hwOneMem
    · exact hwTwoMem
    · exact False.elim (hi rfl)
  have hwFamEq : ∀ i : Fin 4, i ≠ 3 → (∑ r : Fin 4, wFam i r * (c 3 r - c i r)) = 1 := by
    intro i hi; fin_cases i <;> dsimp [wFam] at hi ⊢
    · exact hwZeroEq
    · exact hwOneEq
    · exact hwTwoEq
    · exact False.elim (hi rfl)
  have hSumInit : ∀ i : Fin 4, i ≠ 3 →
      (∑ k ∈ (Finset.univ.erase (3 : Fin 4)).erase i, wFam i k) ≤
        (1 + 2 * epsMax) / (1 - 2 * epsMax) := fun i hi =>
    threeVsOne_hub_offDiag_sum_init_le hc hepsPos hepsHi (by linarith only [hEpsMaxLtQuarter])
      hChords hPolar hMaxDet hBasis hPairs (hwFamMem i hi) hi
  obtain ⟨hMuPos, hdFin, hoFin⟩ := sub_run_pinching_schedule hc hepsPos hepsHi halphaLo halphaHi
    haLoNonneg hHalfPos hChords hPolar hMaxDet hBasis hwFamMem hwFamEq hValid hSumInit
  let μ : ℝ := 1 - dFin
  let rMin : ℝ := (1 - 2 * epsMax) / (1 + 2 * epsMax)
  let βNeg : ℝ := 1 - rMin * μ
  have hSelfPolar : ∀ v ∈ PolarPool, ∀ r : Fin 4, -1 ≤ v r ∧ v r ≤ 1 := by
    intro v hv r
    have hP := abs_le.mp (hPolar v hv (c r) (hChords r).1 (c r - stdBasis r) (hChords r).2)
    have hSimp : (∑ s : Fin 4, v s * (c r s - (c r - stdBasis r) s)) = v r := by
      fin_cases r <;> simp [stdBasis]
    rwa [hSimp] at hP
  have hdFinNonneg : 0 ≤ dFin := by
    have hZ := (hSelfPolar wZero hwZeroMem 0).1
    have hD := (hdFin 0 (by decide)).2
    dsimp [wFam] at hD
    linarith only [hZ, hD]
  have hrMinPos : 0 < rMin :=
    div_pos (by linarith only [hEpsMaxLtQuarter]) (by linarith only [hepsPos, hepsHi])
  have hrMinLeOne : rMin ≤ 1 := by
    dsimp [rMin]; rw [div_le_one (by linarith only [hepsPos, hepsHi])]
    linarith only [hepsPos, hepsHi]
  have hβNegNonneg : 0 ≤ βNeg := by
    dsimp [βNeg, μ]
    nlinarith only [hrMinPos, hrMinLeOne, hMuPos, hdFinNonneg]
  have hrMinLeCur : rMin ≤ (1 - 2 * eps) / (1 + 2 * eps) := by
    dsimp [rMin]
    rw [div_le_div_iff₀ (by linarith only [hepsPos, hepsHi]) (by linarith only [hepsPos])]
    nlinarith only [hepsPos, hepsHi]
  have hOffLo : ∀ i k : Fin 4, i ≠ 3 → k ≠ 3 → k ≠ i → -βNeg ≤ wFam i k := by
    intro i k hi hk hik
    obtain ⟨wIn, hwInMem, hwInEq⟩ := hPairs i k hik.symm
    have hLin := threeVsOne_hub_inner_ring_linear_pinch hc hepsPos hChords hPolar hMaxDet hBasis
      hi hk hik (hwFamMem i hi) hwInMem (hwFamEq i hi) hwInEq
    have hDiagGe : μ ≤ -(wFam i i) := by dsimp [μ]; linarith only [(hdFin i hi).2]
    have hDiagNonneg : 0 ≤ -(wFam i i) := le_trans (le_of_lt hMuPos) hDiagGe
    have hStepA := mul_le_mul_of_nonneg_right hrMinLeCur hDiagNonneg
    have hStepB := mul_le_mul_of_nonneg_left hDiagGe (le_of_lt hrMinPos)
    dsimp [βNeg]
    linarith only [hLin, hStepA, hStepB]
  obtain ⟨u, huMem, yMin, hyMinMem, hSup, hDir, hWid⟩ := hBlocks 3 diagFaceUpperThreeIndex
  obtain ⟨huThree, huOnePos, hTilt, hSumNonneg, hDirIneq, hNegBound, hWidthUpper⟩ :=
    threeVsOne_diagFaceUpperThree_blocker_structure hc hepsPos
      (lt_of_le_of_lt hepsHi hEpsMaxLtQuarter) (le_trans haLoNonneg halphaLo)
      (le_trans halphaHi haHiLeOne) hCube hChords hyMinMem hSup hDir hWid
  have hdZ := hdFin 0 (by decide); dsimp [wFam] at hdZ
  have hdO := hdFin 1 (by decide); dsimp [wFam] at hdO
  have hdTw := hdFin 2 (by decide); dsimp [wFam] at hdTw
  have hDetBounds := threeVsOne_asymmetric_active_positive_det_bounds hMaxDet hBasis
    (μ := μ) (βNeg := βNeg) (βPos := oFin) (le_of_lt hMuPos) hβNegNonneg
    hwZeroMem hwOneMem hwTwoMem huMem (le_of_lt huOnePos) huThree
    ⟨(hSelfPolar wZero hwZeroMem 0).1, by dsimp [μ]; linarith only [hdZ.2],
     hOffLo 0 1 (by decide) (by decide) (by decide), hoFin 0 1 (by decide) (by decide) (by decide),
     hOffLo 0 2 (by decide) (by decide) (by decide), hoFin 0 2 (by decide) (by decide) (by decide),
     by dsimp [μ]; linarith only [hdZ.1], (hSelfPolar wZero hwZeroMem 3).2⟩
    ⟨hOffLo 1 0 (by decide) (by decide) (by decide), hoFin 1 0 (by decide) (by decide) (by decide),
     (hSelfPolar wOne hwOneMem 1).1, by dsimp [μ]; linarith only [hdO.2],
     hOffLo 1 2 (by decide) (by decide) (by decide), hoFin 1 2 (by decide) (by decide) (by decide),
     by dsimp [μ]; linarith only [hdO.1], (hSelfPolar wOne hwOneMem 3).2⟩
    ⟨hOffLo 2 0 (by decide) (by decide) (by decide), hoFin 2 0 (by decide) (by decide) (by decide),
     hOffLo 2 1 (by decide) (by decide) (by decide), hoFin 2 1 (by decide) (by decide) (by decide),
     (hSelfPolar wTwo hwTwoMem 2).1, by dsimp [μ]; linarith only [hdTw.2],
     by dsimp [μ]; linarith only [hdTw.1], (hSelfPolar wTwo hwTwoMem 3).2⟩
  have hTiltUnif : (1 - aHi) * u 1 ≤ (1 / 2 + aHi) * (u 0 + u 2) := by
    nlinarith only [hTilt, halphaHi, huOnePos, hSumNonneg]
  have hDirUnif : (1 / 2 + epsLo) * u 3 + (epsLo / 2) * (u 0 + u 2) ≤ (1 / 2 - epsLo) * u 1 := by
    nlinarith only [hDirIneq, hepsLo, huThree, hSumNonneg, huOnePos]
  have hAEpsLo : aLo * epsLo ≤ alpha * eps :=
    mul_le_mul halphaLo hepsLo hEpsLoNonneg (le_trans haLoNonneg halphaLo)
  have hAEpsHi : alpha * eps ≤ aHi * epsMax :=
    mul_le_mul halphaHi hepsHi (le_of_lt hepsPos)
      (le_trans haLoNonneg (le_trans halphaLo halphaHi))
  by_cases hBoth : 0 ≤ u 0 ∧ 0 ≤ u 2
  · obtain ⟨huZero, huTwo⟩ := hBoth
    have hMaxPZero : max (u 0) 0 = u 0 := max_eq_left huZero
    have hMaxPTwo : max (u 2) 0 = u 2 := max_eq_left huTwo
    have hMaxNZero : max (-u 0) 0 = 0 := max_eq_right (by linarith only [huZero])
    have hMaxNTwo : max (-u 2) 0 = 0 := max_eq_right (by linarith only [huTwo])
    rw [hMaxPZero, hMaxPTwo, hMaxNZero, hMaxNTwo] at hWidthUpper
    let s : ℝ := u 0 + u 2
    have hWidUnif : 1 ≤ (1 / 2 + aHi * epsMax) * (u 1 + s) + u 3 := by
      dsimp [s]; nlinarith only [hWidthUpper, hAEpsHi, huOnePos, huZero, huTwo]
    have hDetA := hDetBounds.1 huZero huTwo
    dsimp [μ, βNeg, rMin] at hDetA
    have hSlAOne : 0 ≤ yAFirst * ((1 / 2 + aHi) * s - (1 - aHi) * u 1) :=
      mul_nonneg hyAFirst (by dsimp [s]; linarith only [hTiltUnif])
    have hSlATwo : 0 ≤ yASecond * ((1 / 2 - epsLo) * u 1 - (epsLo / 2) * s - (1 / 2 + epsLo) * u 3) :=
      mul_nonneg hyASecond (by dsimp [s]; linarith only [hDirUnif])
    have hTermS := mul_le_mul_of_nonneg_right hAS (show 0 ≤ s by dsimp [s]; linarith only [hSumNonneg])
    have hTermUOne := mul_lt_mul_of_pos_right hAUOne huOnePos
    have hTermUThree := mul_le_mul_of_nonneg_right hAUThree huThree
    have hSId : u 0 + u 1 + u 2 = u 1 + s := by dsimp [s]; ring
    rw [hSId] at hDetA
    linarith only [hWidUnif, hSlAOne, hSlATwo, hTermS, hTermUOne, hTermUThree, hDetA]
  · let posSum : ℝ := max (u 0) 0 + max (u 2) 0
    let negSum : ℝ := max (-u 0) 0 + max (-u 2) 0
    have hPosNonneg : 0 ≤ posSum := add_nonneg (le_max_right _ _) (le_max_right _ _)
    have hNegNonneg : 0 ≤ negSum := add_nonneg (le_max_right _ _) (le_max_right _ _)
    have hDecomp : u 0 + u 2 = posSum - negSum := by
      dsimp [posSum, negSum]
      linarith only [val_eq_posPart_sub_negPart (u 0), val_eq_posPart_sub_negPart (u 2)]
    have hDetB : ((1 - dFin) ^ 2 - (1 - ((1 - 2 * epsMax) / (1 + 2 * epsMax)) * (1 - dFin))) *
          (u 1 + posSum) +
        ((1 - dFin) ^ 2 -
          (max (1 - ((1 - 2 * epsMax) / (1 + 2 * epsMax)) * (1 - dFin)) oFin) ^ 2) * u 3 ≤ 1 := by
      by_cases huZero : 0 ≤ u 0
      · have huTwoLe : u 2 ≤ 0 := le_of_not_ge fun huTwo => hBoth ⟨huZero, huTwo⟩
        have hEqPos : u 1 + posSum = u 0 + u 1 := by
          dsimp [posSum]; rw [max_eq_left huZero, max_eq_right huTwoLe]; ring
        have hDB := hDetBounds.2.1 huZero huTwoLe
        dsimp [μ, βNeg, rMin] at hDB
        rwa [hEqPos]
      · have huZeroLe : u 0 ≤ 0 := le_of_not_ge huZero
        have huTwo : 0 ≤ u 2 := by linarith only [hSumNonneg, huZeroLe]
        have hEqPos : u 1 + posSum = u 1 + u 2 := by
          dsimp [posSum]; rw [max_eq_right huZeroLe, max_eq_left huTwo]; ring
        have hDB := hDetBounds.2.2 huZeroLe huTwo
        dsimp [μ, βNeg, rMin] at hDB
        rwa [hEqPos]
    have hWidUnif : 1 ≤ (1 / 2 + aHi * epsMax) * (u 1 + posSum) +
        (1 / 2 - aLo * epsLo) * negSum + u 3 := by
      dsimp [posSum, negSum]
      have hUOnePosSumNonneg : 0 ≤ u 1 + (max (u 0) 0 + max (u 2) 0) := by
        linarith only [huOnePos, hPosNonneg]
      nlinarith only [hWidthUpper, hAEpsLo, hAEpsHi, hUOnePosSumNonneg, hNegNonneg]
    have hNegUnif : (1 / 2 + aLo * epsLo) * negSum ≤
        (1 / 2 + epsMax) * u 3 + (1 + aHi) * epsMax * (u 1 + posSum) := by
      have hOnePlus : (1 + alpha) * eps ≤ (1 + aHi) * epsMax := by
        nlinarith only [hepsPos, hepsHi, haLoNonneg, halphaLo, halphaHi]
      have hUOnePosSumNonneg : 0 ≤ u 1 + posSum := by linarith only [huOnePos, hPosNonneg]
      have hNB : (1 / 2 + alpha * eps) * negSum ≤
          (1 / 2 + eps) * u 3 + (1 + alpha) * eps * (u 1 + posSum) := by
        dsimp [posSum, negSum]; linarith only [hNegBound]
      nlinarith only [hNB, hAEpsLo, hepsHi, hOnePlus, hNegNonneg, huThree, hUOnePosSumNonneg]
    rw [hDecomp] at hTiltUnif hDirUnif
    have hSlBOne : 0 ≤ yBFirst * ((1 / 2 + aHi) * (posSum - negSum) - (1 - aHi) * u 1) :=
      mul_nonneg hyBFirst (by linarith only [hTiltUnif])
    have hSlBTwo : 0 ≤ yBSecond *
        ((1 / 2 - epsLo) * u 1 - (epsLo / 2) * (posSum - negSum) - (1 / 2 + epsLo) * u 3) :=
      mul_nonneg hyBSecond (by linarith only [hDirUnif])
    have hSlBThree : 0 ≤ yBThird *
        ((1 / 2 + epsMax) * u 3 + (1 + aHi) * epsMax * (u 1 + posSum) -
          (1 / 2 + aLo * epsLo) * negSum) :=
      mul_nonneg hyBThird (by linarith only [hNegUnif])
    have hTermNeg := mul_le_mul_of_nonneg_right hBNeg hNegNonneg
    have hTermPos := mul_le_mul_of_nonneg_right hBPos hPosNonneg
    have hTermUOne := mul_lt_mul_of_pos_right hBUOne huOnePos
    have hTermUThree := mul_le_mul_of_nonneg_right hBUThree huThree
    linarith only [hWidUnif, hSlBOne, hSlBTwo, hSlBThree,
      hTermNeg, hTermPos, hTermUOne, hTermUThree, hDetB]

/-- **Polar Refutation on `0 < eps ≤ 1 / 48`, `1 / 3 ≤ alpha ≤ 1`**:
Combines `diagFaceUpperThreeIndex`, zero-round inner-ring linear pinching, and the sign-aware
asymmetric cofactor obstruction across `[1 / 3, 1 / 2]`, `[1 / 2, 2 / 3]`, and `[2 / 3, 1]`
(without `S_4` permutations or `Q_K` cross-truncation). -/
theorem not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_le_forty_eighth
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps) (hepsHi : eps ≤ (1 / 48 : ℝ))
    (halphaLo : (1 / 3 : ℝ) ≤ alpha) (halphaHi : alpha ≤ 1) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  by_cases hHalf : alpha ≤ (1 / 2 : ℝ)
  · refine not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_pinched_box hc
      (epsLo := 0) (epsMax := 1 / 48) (aLo := 1 / 3) (aHi := 1 / 2)
      (dFin := 1 / 26) (oFin := 1 / 12)
      (sched := [(1 / 10, 2 / 9), (1 / 18, 3 / 25), (1 / 23, 1 / 10),
        (1 / 25, 1 / 12), (1 / 26, 1 / 12)])
      (yAFirst := 21 / 200) (yASecond := 63 / 200)
      (yBFirst := 253 / 1000) (yBSecond := 19 / 25) (yBThird := 247 / 500)
      hepsPos (le_of_lt hepsPos) hepsHi le_rfl (by norm_num) (by norm_num) halphaLo hHalf
      (by norm_num) (by norm_num) ?_
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    refine .cons _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    refine .cons _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    refine .cons _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    refine .cons _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    exact .single _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · by_cases hTwoThirds : alpha ≤ (2 / 3 : ℝ)
    · refine not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_pinched_box hc
        (epsLo := 0) (epsMax := 1 / 48) (aLo := 1 / 2) (aHi := 2 / 3)
        (dFin := 1 / 31) (oFin := 1 / 15)
        (sched := [(1 / 10, 2 / 9), (1 / 19, 1 / 9), (1 / 27, 2 / 25), (1 / 31, 1 / 15)])
        (yAFirst := 103 / 1000) (yASecond := 309 / 1000)
        (yBFirst := 231 / 1000) (yBSecond := 693 / 1000) (yBThird := 461 / 1000)
        hepsPos (le_of_lt hepsPos) hepsHi le_rfl (by norm_num) (by norm_num)
        (le_of_not_ge hHalf) hTwoThirds (by norm_num) (by norm_num) ?_
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      refine .cons _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      refine .cons _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      refine .cons _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      exact .single _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · refine not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_pinched_box hc
        (epsLo := 0) (epsMax := 1 / 48) (aLo := 2 / 3) (aHi := 1)
        (dFin := 1 / 41) (oFin := 1 / 20)
        (sched := [(1 / 10, 2 / 9), (1 / 20, 1 / 9), (1 / 32, 1 / 15), (1 / 41, 1 / 20)])
        (yAFirst := 0) (yASecond := 57 / 200)
        (yBFirst := 49 / 250) (yBSecond := 587 / 1000) (yBThird := 103 / 250)
        hepsPos (le_of_lt hepsPos) hepsHi le_rfl (by norm_num) (by norm_num)
        (le_of_not_ge hTwoThirds) halphaHi le_rfl (by norm_num) ?_
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      refine .cons _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      refine .cons _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      refine .cons _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      exact .single _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Universal Sub-Forty-Eighth `3`-vs-`1` Closure (`0 < eps ≤ 1 / 48`, All `0 ≤ alpha ≤ 1`)**:
Expands the `3`-vs-`1` universal neighborhood around `eps = 0` by `5.33×` beyond `< 1 / 256`,
closing `100%` of `[0, 1]` for every `0 < eps ≤ 1 / 48`. -/
theorem coveredBySmallerHomothets_ninety_one_of_threeVsOne_le_forty_eighth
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
    (hepsPos : 0 < eps) (hepsHi : eps ≤ (1 / 48 : ℝ))
    (halphaLo : 0 ≤ alpha) (halphaHi : alpha ≤ 1) :
    CoveredBySmallerHomothets K 91 := by
  by_cases hThird : alpha < (1 / 3 : ℝ)
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_diagFace_branch
      hcomp hconv hint hcube ha hLower hcMem hcRel hcUniq hεPos hεCone hc
      hepsPos (by linarith only [hepsHi]) halphaLo halphaHi
      (by nlinarith only [hepsPos, hepsHi, halphaLo, hThird])
  · exact coveredBySmallerHomothets_ninety_one_of_not_symmetricGroupPolarCertificate
      hcomp hconv hint hcube hMaxDet ha hLower hcMem hc.1 hcRel hcUniq hεPos hεCone
      (fun hSym => not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_le_forty_eighth hc
        hepsPos hepsHi (not_lt.mp hThird) halphaHi
        (hasSubcaseTwoBPolarCertificate_of_symmetricGroup hSym))

/-- Polar refutation on `0 < eps ≤ 1 / 40` for all `2 / 3 ≤ alpha ≤ 1`. -/
theorem not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_upper_third_fortieth
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps) (hepsHi : eps ≤ (1 / 40 : ℝ))
    (halphaLo : (2 / 3 : ℝ) ≤ alpha) (halphaHi : alpha ≤ 1) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  by_cases hSmall : eps ≤ (1 / 48 : ℝ)
  · exact not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_le_forty_eighth hc
      hepsPos hSmall (by linarith only [halphaLo]) halphaHi
  · by_cases hFiveSixths : alpha ≤ (5 / 6 : ℝ)
    · refine not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_pinched_box hc
        (epsLo := 1 / 48) (epsMax := 1 / 40) (aLo := 2 / 3) (aHi := 5 / 6)
        (dFin := 2 / 73) (oFin := 4 / 71)
        (sched := [(11 / 96, 22 / 85), (1 / 16, 2 / 15), (2 / 49, 4 / 47),
          (1 / 31, 1 / 15), (2 / 69, 4 / 67), (1 / 36, 2 / 35), (2 / 73, 4 / 71)])
        (yAFirst := 17 / 200) (yASecond := 13 / 50)
        (yBFirst := 1 / 5) (yBSecond := 31 / 50) (yBThird := 3253 / 7400)
        hepsPos (le_of_not_ge hSmall) hepsHi (by norm_num) (by norm_num) (by norm_num)
        halphaLo hFiveSixths (by norm_num) (by norm_num) ?_
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      refine .cons _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      refine .cons _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      refine .cons _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      refine .cons _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      refine .cons _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      refine .cons _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      exact .single _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · refine not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_pinched_box hc
        (epsLo := 1 / 48) (epsMax := 1 / 40) (aLo := 5 / 6) (aHi := 1)
        (dFin := 1 / 60) (oFin := 2 / 59)
        (sched := [(7 / 60, 14 / 53), (3 / 50, 6 / 47), (2 / 59, 4 / 57),
          (1 / 44, 2 / 43), (1 / 56, 2 / 55), (1 / 60, 2 / 59)])
        (yAFirst := 0) (yASecond := 27 / 100)
        (yBFirst := 37 / 200) (yBSecond := 57 / 100) (yBThird := 6079 / 14900)
        hepsPos (le_of_not_ge hSmall) hepsHi (by norm_num) (by norm_num) (by norm_num)
        (le_of_not_ge hFiveSixths) halphaHi le_rfl (by norm_num) ?_
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      refine .cons _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      refine .cons _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      refine .cons _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      refine .cons _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      refine .cons _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      exact .single _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Unconditional `H_4 ≤ 91` on `0 < eps ≤ 1 / 40` for all `2 / 3 ≤ alpha ≤ 1`. -/
theorem coveredBySmallerHomothets_ninety_one_of_threeVsOne_upper_third_fortieth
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
    (hepsPos : 0 < eps) (hepsHi : eps ≤ (1 / 40 : ℝ))
    (halphaLo : (2 / 3 : ℝ) ≤ alpha) (halphaHi : alpha ≤ 1) :
    CoveredBySmallerHomothets K 91 :=
  coveredBySmallerHomothets_ninety_one_of_not_symmetricGroupPolarCertificate
    hcomp hconv hint hcube hMaxDet ha hLower hcMem hc.1 hcRel hcUniq hεPos hεCone
    (fun hSym => not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_upper_third_fortieth hc
      hepsPos hepsHi halphaLo halphaHi
      (hasSubcaseTwoBPolarCertificate_of_symmetricGroup hSym))

/-- Polar refutation on `0 < eps ≤ 1 / 36` for all `7 / 8 ≤ alpha ≤ 1` (`2.22×` wider than `1 / 80`). -/
theorem not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_high_alpha_thirty_sixth
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps) (hepsHi : eps ≤ (1 / 36 : ℝ))
    (halphaLo : (7 / 8 : ℝ) ≤ alpha) (halphaHi : alpha ≤ 1) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  by_cases hSmall : eps ≤ (1 / 48 : ℝ)
  · exact not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_le_forty_eighth hc
      hepsPos hSmall (by linarith only [halphaLo]) halphaHi
  · refine not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_pinched_box hc
      (epsLo := 1 / 48) (epsMax := 1 / 36) (aLo := 7 / 8) (aHi := 1)
      (dFin := 1 / 49) (oFin := 1 / 24)
      (sched := [(1 / 7, 1 / 3), (1 / 12, 2 / 11), (1 / 20, 1 / 9),
        (1 / 31, 1 / 14), (1 / 43, 1 / 21), (1 / 49, 1 / 24)])
      (yAFirst := 0) (yASecond := 29 / 125)
      (yBFirst := 183 / 1000) (yBSecond := 14 / 25) (yBThird := 10229 / 24875)
      hepsPos (le_of_not_ge hSmall) hepsHi (by norm_num) (by norm_num) (by norm_num)
      halphaLo halphaHi le_rfl (by norm_num) ?_
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    refine .cons _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    refine .cons _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    refine .cons _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    refine .cons _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    refine .cons _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    exact .single _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Unconditional `H_4 ≤ 91` on `0 < eps ≤ 1 / 36` for all `7 / 8 ≤ alpha ≤ 1`. -/
theorem coveredBySmallerHomothets_ninety_one_of_threeVsOne_high_alpha_thirty_sixth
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
    (hepsPos : 0 < eps) (hepsHi : eps ≤ (1 / 36 : ℝ))
    (halphaLo : (7 / 8 : ℝ) ≤ alpha) (halphaHi : alpha ≤ 1) :
    CoveredBySmallerHomothets K 91 :=
  coveredBySmallerHomothets_ninety_one_of_not_symmetricGroupPolarCertificate
    hcomp hconv hint hcube hMaxDet ha hLower hcMem hc.1 hcRel hcUniq hεPos hεCone
    (fun hSym => not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_high_alpha_thirty_sixth hc
      hepsPos hepsHi halphaLo halphaHi
      (hasSubcaseTwoBPolarCertificate_of_symmetricGroup hSym))

/-- Polar refutation on `0 < eps ≤ 1 / 32` for all `15 / 16 ≤ alpha ≤ 1`. -/
theorem not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_top_alpha_thirty_second
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps) (hepsHi : eps ≤ (1 / 32 : ℝ))
    (halphaLo : (15 / 16 : ℝ) ≤ alpha) (halphaHi : alpha ≤ 1) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  by_cases hSmall : eps ≤ (1 / 36 : ℝ)
  · exact not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_high_alpha_thirty_sixth hc
      hepsPos hSmall (by linarith only [halphaLo]) halphaHi
  · refine not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_pinched_box hc
      (epsLo := 1 / 36) (epsMax := 1 / 32) (aLo := 15 / 16) (aHi := 1)
      (dFin := 1 / 70) (oFin := 2 / 69)
      (sched := [(5 / 33, 5 / 14), (3 / 31, 3 / 14), (4 / 67, 8 / 63),
        (1 / 27, 1 / 13), (1 / 41, 1 / 20), (1 / 58, 2 / 57), (1 / 70, 2 / 69)])
      (yAFirst := 0) (yASecond := 11 / 50)
      (yBFirst := 9 / 50) (yBSecond := 11 / 20) (yBThird := 3047 / 7575)
      hepsPos (le_of_not_ge hSmall) hepsHi (by norm_num) (by norm_num) (by norm_num)
      halphaLo halphaHi le_rfl (by norm_num) ?_
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    refine .cons _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    refine .cons _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    refine .cons _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    refine .cons _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    refine .cons _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    refine .cons _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    exact .single _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Unconditional `H_4 ≤ 91` on `0 < eps ≤ 1 / 32` for all `15 / 16 ≤ alpha ≤ 1`. -/
theorem coveredBySmallerHomothets_ninety_one_of_threeVsOne_top_alpha_thirty_second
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
    (hepsPos : 0 < eps) (hepsHi : eps ≤ (1 / 32 : ℝ))
    (halphaLo : (15 / 16 : ℝ) ≤ alpha) (halphaHi : alpha ≤ 1) :
    CoveredBySmallerHomothets K 91 :=
  coveredBySmallerHomothets_ninety_one_of_not_symmetricGroupPolarCertificate
    hcomp hconv hint hcube hMaxDet ha hLower hcMem hc.1 hcRel hcUniq hεPos hεCone
    (fun hSym => not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_top_alpha_thirty_second hc
      hepsPos hepsHi halphaLo halphaHi
      (hasSubcaseTwoBPolarCertificate_of_symmetricGroup hSym))

/-- **Expanded Unified `3`-vs-`1` Covering Master Theorem**:
Proves `CoveredBySmallerHomothets K 91` across all seven verified `3`-vs-`1` domains in
`(0, 1 / 2) × [0, 1]`, compressing the remaining open `3`-vs-`1` triangle to
`1 / 48 < eps < 1 / 8`, `1 / (3 - 12 * eps) ≤ alpha ≤ (1 - 6 * eps) / (4 * eps * (1 - 2 * eps))`
outside the closed sub-eighth strips `(0, 1 / 40] × [2 / 3, 1]`, `(0, 1 / 36] × [7 / 8, 1]`,
and `(0, 1 / 32] × [15 / 16, 1]`. -/
theorem coveredBySmallerHomothets_ninety_one_of_threeVsOne_expanded_master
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
    (hepsPos : 0 < eps) (hepsHi : eps < (1 / 2 : ℝ))
    (halphaLo : 0 ≤ alpha) (halphaHi : alpha ≤ 1)
    (hRegime :
      eps ≤ (1 / 48 : ℝ) ∨
      (eps ≤ (1 / 40 : ℝ) ∧ (2 / 3 : ℝ) ≤ alpha) ∨
      (eps ≤ (1 / 36 : ℝ) ∧ (7 / 8 : ℝ) ≤ alpha) ∨
      (eps ≤ (1 / 32 : ℝ) ∧ (15 / 16 : ℝ) ≤ alpha) ∨
      (1 / 8 : ℝ) ≤ eps ∨
      alpha * (3 - 12 * eps) < 1 ∨
      1 < 6 * eps + 4 * alpha * eps * (1 - 2 * eps)) :
    CoveredBySmallerHomothets K 91 := by
  rcases hRegime with hFortyEighth | ⟨hFortieth, hTwoThirds⟩ | ⟨hThirtySixth, hSevenEighths⟩ |
      ⟨hThirtySecond, hFifteenSixteenths⟩ | hGeEighth | hDF | hAF
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_le_forty_eighth
      hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc
      hepsPos hFortyEighth halphaLo halphaHi
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_upper_third_fortieth
      hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc
      hepsPos hFortieth hTwoThirds halphaHi
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_high_alpha_thirty_sixth
      hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc
      hepsPos hThirtySixth hSevenEighths halphaHi
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_top_alpha_thirty_second
      hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc
      hepsPos hThirtySecond hFifteenSixteenths halphaHi
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_outside_window
      hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc
      hepsPos hepsHi halphaLo halphaHi (Or.inr (Or.inl hGeEighth))
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_outside_window
      hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc
      hepsPos hepsHi halphaLo halphaHi (Or.inr (Or.inr (Or.inl hDF)))
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_outside_window
      hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc
      hepsPos hepsHi halphaLo halphaHi (Or.inr (Or.inr (Or.inr (Or.inl hAF))))

/-! ## Section 4: General `12`-Dimensional Open Tubes and `S_4`-Hub-Indexed Asymmetric Cones -/

private def symContactMat (t : ℝ) : Fin 4 → (Fin 4 → ℝ) :=
  fun j k => if k = j then 1 else t

private lemma sub_symContactMat_weightedContactSum {t : ℝ} {γ : Fin 4 → ℝ}
    (hγSum : (∑ k : Fin 4, γ k) = 1) (r : Fin 4) :
    weightedContactSum (symContactMat t) γ r = t + (1 - t) * γ r := by
  dsimp [weightedContactSum, symContactMat]
  rw [Fin.sum_univ_four] at hγSum
  have hMul : t * (γ 0 + γ 1 + γ 2 + γ 3) = t := by rw [hγSum]; ring
  fin_cases r <;> dsimp <;> simp only [Fin.sum_univ_four, ↓reduceIte] <;> norm_num <;>
    linarith only [hMul]

private lemma sub_symContactMat_dir_adjFace_and_diagFace (t : ℝ) :
    (contactQuarterDir (symContactMat t) adjFaceSourceZeroBoxIndex 0 = t - 1 ∧
     contactQuarterDir (symContactMat t) adjFaceSourceZeroBoxIndex 1 = t / 2 - 1 / 4 ∧
     contactQuarterDir (symContactMat t) adjFaceSourceZeroBoxIndex 2 = t / 2 ∧
     contactQuarterDir (symContactMat t) adjFaceSourceZeroBoxIndex 3 = t) ∧
    (contactQuarterDir (symContactMat t) diagFaceSourceZeroBoxIndex 0 = t - 1 ∧
     contactQuarterDir (symContactMat t) diagFaceSourceZeroBoxIndex 1 = t / 2 - 1 / 4 ∧
     contactQuarterDir (symContactMat t) diagFaceSourceZeroBoxIndex 2 = t ∧
     contactQuarterDir (symContactMat t) diagFaceSourceZeroBoxIndex 3 = t / 2 - 1 / 4) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    { dsimp [contactQuarterDir, adjFaceSourceZeroBoxIndex, diagFaceSourceZeroBoxIndex,
        symmetricQuarterBox, symContactMat]
      rw [fin88ToIndex_indexToFin88]
      simp only [Fin.sum_univ_four, Fin.isValue, QBox.width, QBox.center, quarterBox,
        cyclicOffset, halfSeg, endPtSeg, stdBasis, ↓reduceIte]
      norm_num
      ring }

private lemma sub_box_perturbation_lt_three_mul
    {c : Fin 4 → (Fin 4 → ℝ)} {t δ step : ℝ} {γ : Fin 4 → ℝ} {m : Fin 88}
    (hcTop : ∀ j : Fin 4, c j j = 1)
    (hδPos : 0 < δ) (hStepPos : 0 < step) (hStepHi : step ≤ 1)
    (hγNonneg : ∀ k : Fin 4, 0 ≤ γ k) (hγSum : (∑ k : Fin 4, γ k) = 1)
    (hm : m = adjFaceSourceZeroBoxIndex ∨ m = diagFaceSourceZeroBoxIndex)
    (hcTube : ∀ j k : Fin 4, k ≠ j → |c j k - t| < δ) (r : Fin 4) :
    |(c 0 r + step * contactQuarterDir c m r - weightedContactSum c γ r) -
      (symContactMat t 0 r + step * contactQuarterDir (symContactMat t) m r -
        weightedContactSum (symContactMat t) γ r)| < 3 * δ := by
  have hCoordLe : ∀ j k : Fin 4, |c j k - symContactMat t j k| ≤ δ := by
    intro j k; dsimp [symContactMat]
    by_cases hkj : k = j
    · subst hkj; simp only [↓reduceIte, hcTop k, sub_self, abs_zero]; exact le_of_lt hδPos
    · simp only [hkj, ↓reduceIte]; exact le_of_lt (hcTube j k hkj)
  have hBaseLe : |c 0 r - symContactMat t 0 r| ≤ δ := hCoordLe 0 r
  have hWcsLe : |weightedContactSum c γ r - weightedContactSum (symContactMat t) γ r| ≤ δ := by
    have hId : weightedContactSum c γ r - weightedContactSum (symContactMat t) γ r =
        ∑ k : Fin 4, γ k * (c k r - symContactMat t k r) := by
      dsimp [weightedContactSum]; simp only [Fin.sum_univ_four]; ring
    rw [hId]
    calc |∑ k : Fin 4, γ k * (c k r - symContactMat t k r)|
        ≤ ∑ k : Fin 4, |γ k * (c k r - symContactMat t k r)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin 4, γ k * δ := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul, abs_of_nonneg (hγNonneg k)]
          exact mul_le_mul_of_nonneg_left (hCoordLe k r) (hγNonneg k)
      _ = (∑ k : Fin 4, γ k) * δ := (Finset.sum_mul _ _ _).symm
      _ = δ := by rw [hγSum, one_mul]
  have hDirLt : |contactQuarterDir c m r - contactQuarterDir (symContactMat t) m r| < δ := by
    rcases hm with rfl | rfl
    · dsimp [contactQuarterDir, adjFaceSourceZeroBoxIndex, symmetricQuarterBox, symContactMat]
      rw [fin88ToIndex_indexToFin88]
      fin_cases r
      · dsimp; simp only [Fin.sum_univ_four, Fin.isValue, QBox.width, QBox.center, quarterBox,
          cyclicOffset, halfSeg, endPtSeg, stdBasis, ↓reduceIte]; norm_num
        have hA := abs_lt.mp (hcTube 1 0 (by decide))
        have hB := abs_lt.mp (hcTube 2 0 (by decide))
        rw [abs_lt]; constructor <;> linarith
      · dsimp; simp only [Fin.sum_univ_four, Fin.isValue, QBox.width, QBox.center, quarterBox,
          cyclicOffset, halfSeg, endPtSeg, stdBasis, ↓reduceIte]; rw [hcTop 1]; norm_num
        have hB := abs_lt.mp (hcTube 2 1 (by decide))
        rw [abs_lt]; constructor <;> linarith
      · dsimp; simp only [Fin.sum_univ_four, Fin.isValue, QBox.width, QBox.center, quarterBox,
          cyclicOffset, halfSeg, endPtSeg, stdBasis, ↓reduceIte]; rw [hcTop 2]; norm_num
        have hA := abs_lt.mp (hcTube 1 2 (by decide))
        rw [abs_lt]; constructor <;> linarith
      · dsimp; simp only [Fin.sum_univ_four, Fin.isValue, QBox.width, QBox.center, quarterBox,
          cyclicOffset, halfSeg, endPtSeg, stdBasis, ↓reduceIte]; norm_num
        have hA := abs_lt.mp (hcTube 1 3 (by decide))
        have hB := abs_lt.mp (hcTube 2 3 (by decide))
        rw [abs_lt]; constructor <;> linarith
    · dsimp [contactQuarterDir, diagFaceSourceZeroBoxIndex, symmetricQuarterBox, symContactMat]
      rw [fin88ToIndex_indexToFin88]
      fin_cases r
      · dsimp; simp only [Fin.sum_univ_four, Fin.isValue, QBox.width, QBox.center, quarterBox,
          cyclicOffset, endPtSeg, stdBasis, ↓reduceIte]; norm_num
        have hA := abs_lt.mp (hcTube 1 0 (by decide))
        have hB := abs_lt.mp (hcTube 3 0 (by decide))
        rw [abs_lt]; constructor <;> linarith
      · dsimp; simp only [Fin.sum_univ_four, Fin.isValue, QBox.width, QBox.center, quarterBox,
          cyclicOffset, endPtSeg, stdBasis, ↓reduceIte]; rw [hcTop 1]; norm_num
        have hB := abs_lt.mp (hcTube 3 1 (by decide))
        rw [abs_lt]; constructor <;> linarith
      · dsimp; simp only [Fin.sum_univ_four, Fin.isValue, QBox.width, QBox.center, quarterBox,
          cyclicOffset, endPtSeg, stdBasis, ↓reduceIte]; norm_num
        have hA := abs_lt.mp (hcTube 1 2 (by decide))
        have hB := abs_lt.mp (hcTube 3 2 (by decide))
        rw [abs_lt]; constructor <;> linarith
      · dsimp; simp only [Fin.sum_univ_four, Fin.isValue, QBox.width, QBox.center, quarterBox,
          cyclicOffset, endPtSeg, stdBasis, ↓reduceIte]; rw [hcTop 3]; norm_num
        have hA := abs_lt.mp (hcTube 1 3 (by decide))
        rw [abs_lt]; constructor <;> linarith
  have hStepDirLt : |step * (contactQuarterDir c m r - contactQuarterDir (symContactMat t) m r)| < δ := by
    rw [abs_mul, abs_of_pos hStepPos]
    calc step * |contactQuarterDir c m r - contactQuarterDir (symContactMat t) m r|
        < step * δ := mul_lt_mul_of_pos_left hDirLt hStepPos
      _ ≤ 1 * δ := mul_le_mul_of_nonneg_right hStepHi (le_of_lt hδPos)
      _ = δ := one_mul _
  obtain ⟨bLo, bHi⟩ := abs_le.mp hBaseLe
  obtain ⟨wLo, wHi⟩ := abs_le.mp hWcsLe
  obtain ⟨dLo, dHi⟩ := abs_lt.mp hStepDirLt
  rw [abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **General `12`-Dimensional Open `ℓ_∞`-Tube on `(1 / 4, 1 / 3)`**:
For any `t ∈ (1 / 4, 1 / 3)` and any `12`D contact matrix `c` (`c j j = 1`) in the open `ℓ_∞`-tube
`|c j k - t| < (4 * t - 1) * (1 - 3 * t) / (192 * t * (1 - t))` (`k ≠ j`), `adjFaceSourceZeroBoxIndex`
enters the open chord-hull orthotope from `c 0`, refuting `HasSymmetricGroupPolarCertificate c`. -/
theorem not_hasSymmetricGroupPolarCertificate_of_general_quarter_to_third_tube
    {c : Fin 4 → (Fin 4 → ℝ)} {t : ℝ}
    (hcTop : ∀ j : Fin 4, c j j = 1)
    (htLo : (1 / 4 : ℝ) < t) (htHi : t < (1 / 3 : ℝ))
    (hcTube : ∀ j k : Fin 4, k ≠ j →
      |c j k - t| < (4 * t - 1) * (1 - 3 * t) / (192 * t * (1 - t))) :
    ¬ HasSymmetricGroupPolarCertificate c := by
  have htPos : 0 < t := by linarith only [htLo]
  have hOneSubPos : 0 < 1 - t := by linarith only [htHi]
  let gap : ℝ := (4 * t - 1) * (1 - 3 * t) / (4 * t * (1 - t))
  have hGapPos : 0 < gap :=
    div_pos (mul_pos (by linarith only [htLo]) (by linarith only [htHi]))
      (mul_pos (by linarith only [htPos]) hOneSubPos)
  have hGapLtOne : gap < 1 := by
    dsimp [gap]; rw [div_lt_one (mul_pos (by linarith only [htPos]) hOneSubPos)]
    nlinarith only [htLo, htHi]
  let γ : Fin 4 → ℝ :=
    ![gap / 4, (1 - 2 * t) / (4 * t) + gap / 4, t / (2 * (1 - t)) + gap / 4,
      t / (1 - t) + gap / 4]
  have hγNonneg : ∀ k : Fin 4, 0 ≤ γ k := by
    intro k; fin_cases k <;> dsimp [γ]
    · linarith only [hGapPos]
    · exact add_nonneg (div_nonneg (by linarith only [htHi]) (by linarith only [htPos]))
        (by linarith only [hGapPos])
    · exact add_nonneg (div_nonneg (le_of_lt htPos) (by linarith only [hOneSubPos]))
        (by linarith only [hGapPos])
    · exact add_nonneg (div_nonneg (le_of_lt htPos) (le_of_lt hOneSubPos))
        (by linarith only [hGapPos])
  have hγSum : (∑ k : Fin 4, γ k) = 1 := by
    rw [Fin.sum_univ_four]; dsimp [γ, gap]
    field_simp [ne_of_gt htPos, ne_of_gt hOneSubPos]; ring
  let η : ℝ := gap / 8
  have hStepPos : 0 < 1 - η := by dsimp [η]; linarith only [hGapLtOne]
  have hStepHi : 1 - η ≤ 1 := by dsimp [η]; linarith only [hGapPos]
  have hTubeGap : ∀ j k : Fin 4, k ≠ j → |c j k - t| < gap / 48 := by
    intro j k hkj
    have hEq : (4 * t - 1) * (1 - 3 * t) / (192 * t * (1 - t)) = gap / 48 := by
      dsimp [gap]; field_simp [ne_of_gt htPos, ne_of_gt hOneSubPos]; ring
    rw [← hEq]; exact hcTube j k hkj
  refine not_hasSymmetricGroupPolarCertificate_of_orthotope_entry (c := c)
    (σ := Equiv.refl (Fin 4)) (i := 0) (m := adjFaceSourceZeroBoxIndex)
    (γ := γ) (η := 1 - η) hγNonneg hγSum hStepPos ?_
  intro r
  simp only [Equiv.refl_apply, permutedQuarterDir_refl]
  have hPert := abs_lt.mp (sub_box_perturbation_lt_three_mul hcTop
    (show 0 < gap / 48 by linarith only [hGapPos]) hStepPos hStepHi hγNonneg hγSum
    (Or.inl rfl) hTubeGap r)
  have hWcsSym := sub_symContactMat_weightedContactSum (t := t) hγSum r
  obtain ⟨⟨dZ, dO, dTw, dTh⟩, _⟩ := sub_symContactMat_dir_adjFace_and_diagFace t
  fin_cases r <;> dsimp at hPert hWcsSym ⊢
  · rw [hWcsSym, dZ] at hPert; dsimp [symContactMat, γ, η] at hPert ⊢
    have hLo : gap / 16 < (1 + (1 - gap / 8) * (t - 1)) - (t + (1 - t) * (gap / 4) - gap / 4) := by
      nlinarith only [htLo, htHi, hGapPos]
    have hHi : gap / 16 < (t + (1 - t) * (gap / 4)) - (1 + (1 - gap / 8) * (t - 1)) := by
      nlinarith only [htLo, htHi, hGapPos]
    exact ⟨by linarith only [hPert.1, hLo], by linarith only [hPert.2, hHi]⟩
  · rw [hWcsSym, dO] at hPert; dsimp [symContactMat, γ, η] at hPert ⊢
    have hLoId : (t + (1 - gap / 8) * (t / 2 - 1 / 4)) -
        (t + (1 - t) * ((1 - 2 * t) / (4 * t) + gap / 4) - ((1 - 2 * t) / (4 * t) + gap / 4)) =
        (gap / 8) * (1 / 4 - t / 2) + t * (gap / 4) := by
      field_simp [ne_of_gt htPos]; ring
    have hLo : gap / 16 < (t + (1 - gap / 8) * (t / 2 - 1 / 4)) -
        (t + (1 - t) * ((1 - 2 * t) / (4 * t) + gap / 4) - ((1 - 2 * t) / (4 * t) + gap / 4)) := by
      rw [hLoId]; nlinarith only [htLo, htHi, hGapPos]
    have hHiPos : 0 < (1 - 2 * t) / (4 * t) :=
      div_pos (by linarith only [htHi]) (by linarith only [htPos])
    have hHi : gap / 16 < (t + (1 - t) * ((1 - 2 * t) / (4 * t) + gap / 4)) -
        (t + (1 - gap / 8) * (t / 2 - 1 / 4)) := by
      nlinarith only [htLo, htHi, hGapPos, hGapLtOne, hHiPos]
    exact ⟨by linarith only [hPert.1, hLo], by linarith only [hPert.2, hHi]⟩
  · rw [hWcsSym, dTw] at hPert; dsimp [symContactMat, γ, η] at hPert ⊢
    have hTwoPos : 0 < t / (2 * (1 - t)) := div_pos htPos (by linarith only [hOneSubPos])
    have hLo : gap / 16 < (t + (1 - gap / 8) * (t / 2)) -
        (t + (1 - t) * (t / (2 * (1 - t)) + gap / 4) - (t / (2 * (1 - t)) + gap / 4)) := by
      nlinarith only [htLo, htHi, hGapPos, hGapLtOne, hTwoPos]
    have hHiId : (t + (1 - t) * (t / (2 * (1 - t)) + gap / 4)) -
        (t + (1 - gap / 8) * (t / 2)) = (1 - t) * (gap / 4) + (gap / 8) * (t / 2) := by
      field_simp [ne_of_gt hOneSubPos]; ring
    have hHi : gap / 16 < (t + (1 - t) * (t / (2 * (1 - t)) + gap / 4)) -
        (t + (1 - gap / 8) * (t / 2)) := by
      rw [hHiId]; nlinarith only [htLo, htHi, hGapPos]
    exact ⟨by linarith only [hPert.1, hLo], by linarith only [hPert.2, hHi]⟩
  · rw [hWcsSym, dTh] at hPert; dsimp [symContactMat, γ, η] at hPert ⊢
    have hThreePos : 0 < t / (1 - t) := div_pos htPos hOneSubPos
    have hLo : gap / 16 < (t + (1 - gap / 8) * t) -
        (t + (1 - t) * (t / (1 - t) + gap / 4) - (t / (1 - t) + gap / 4)) := by
      nlinarith only [htLo, htHi, hGapPos, hGapLtOne, hThreePos]
    have hHiId : (t + (1 - t) * (t / (1 - t) + gap / 4)) - (t + (1 - gap / 8) * t) =
        (1 - t) * (gap / 4) + (gap / 8) * t := by
      field_simp [ne_of_gt hOneSubPos]; ring
    have hHi : gap / 16 < (t + (1 - t) * (t / (1 - t) + gap / 4)) - (t + (1 - gap / 8) * t) := by
      rw [hHiId]; nlinarith only [htLo, htHi, hGapPos]
    exact ⟨by linarith only [hPert.1, hLo], by linarith only [hPert.2, hHi]⟩

/-- Unconditional `H_4 ≤ 91` on the `12`-dimensional open `ℓ_∞`-tube around `(1 / 4, 1 / 3)`. -/
theorem coveredBySmallerHomothets_ninety_one_of_general_quarter_to_third_tube
    {K : Set (Fin 4 → ℝ)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hcube : ∀ x ∈ K, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    (hMaxDet : ∀ w : Fin 4 → (Fin 4 → ℝ), (∀ r, w r ∈ DiffPolar K) → |(Matrix.of w).det| ≤ 1)
    {a : Fin 4 → (Fin 4 → ℝ)} (ha : ∀ k : Fin 4, a k ∈ K ∧ a k + stdBasis k ∈ K)
    (hLower : ∀ k : Fin 4, ¬ IsExceptionalFacet K (fun _ => 1) k 0)
    {c : Fin 4 → (Fin 4 → ℝ)} {ε : Fin 4 → ℝ} {t : ℝ}
    (hcMem : ∀ j : Fin 4, c j ∈ K)
    (hcTop : ∀ j : Fin 4, c j j = 1)
    (hcRel : ∀ j : Fin 4, ∀ k : Fin 4, k ≠ j → 0 < c j k ∧ c j k < 1)
    (hcUniq : ∀ j : Fin 4, ∀ y ∈ K, y j = 1 → y = c j)
    (hεPos : ∀ j : Fin 4, 0 < ε j)
    (hεCone : ∀ j : Fin 4, ∀ y ∈ K, ε j * ‖y - c j‖ ≤ |y j - 1|)
    (htLo : (1 / 4 : ℝ) < t) (htHi : t < (1 / 3 : ℝ))
    (hcTube : ∀ j k : Fin 4, k ≠ j →
      |c j k - t| < (4 * t - 1) * (1 - 3 * t) / (192 * t * (1 - t))) :
    CoveredBySmallerHomothets K 91 :=
  coveredBySmallerHomothets_ninety_one_of_not_symmetricGroupPolarCertificate
    hcomp hconv hint hcube hMaxDet ha hLower hcMem hcTop hcRel hcUniq hεPos hεCone
    (not_hasSymmetricGroupPolarCertificate_of_general_quarter_to_third_tube hcTop htLo htHi hcTube)

/-- **General `12`-Dimensional Open `ℓ_∞`-Tube on `(1 / 3, 1 / 2)`**:
For any `t ∈ (1 / 3, 1 / 2)` and any `12`D contact matrix `c` (`c j j = 1`) in the open `ℓ_∞`-tube
`|c j k - t| < (3 * t - 1) * (1 - 2 * t) / (96 * t * (1 - t))` (`k ≠ j`), `diagFaceSourceZeroBoxIndex`
enters the open chord-hull orthotope from `c 0`, refuting `HasSymmetricGroupPolarCertificate c`. -/
theorem not_hasSymmetricGroupPolarCertificate_of_general_third_to_half_tube
    {c : Fin 4 → (Fin 4 → ℝ)} {t : ℝ}
    (hcTop : ∀ j : Fin 4, c j j = 1)
    (htLo : (1 / 3 : ℝ) < t) (htHi : t < (1 / 2 : ℝ))
    (hcTube : ∀ j k : Fin 4, k ≠ j →
      |c j k - t| < (3 * t - 1) * (1 - 2 * t) / (96 * t * (1 - t))) :
    ¬ HasSymmetricGroupPolarCertificate c := by
  have htPos : 0 < t := by linarith only [htLo]
  have hOneSubPos : 0 < 1 - t := by linarith only [htHi]
  let gap : ℝ := (3 * t - 1) * (1 - 2 * t) / (2 * t * (1 - t))
  have hGapPos : 0 < gap :=
    div_pos (mul_pos (by linarith only [htLo]) (by linarith only [htHi]))
      (mul_pos (by linarith only [htPos]) hOneSubPos)
  have hGapLtOne : gap < 1 := by
    dsimp [gap]; rw [div_lt_one (mul_pos (by linarith only [htPos]) hOneSubPos)]
    nlinarith only [htLo, htHi]
  let γ : Fin 4 → ℝ :=
    ![gap / 4, (1 - 2 * t) / (4 * t) + gap / 4, t / (1 - t) + gap / 4,
      (1 - 2 * t) / (4 * t) + gap / 4]
  have hγNonneg : ∀ k : Fin 4, 0 ≤ γ k := by
    intro k; fin_cases k <;> dsimp [γ]
    · linarith only [hGapPos]
    · exact add_nonneg (div_nonneg (by linarith only [htHi]) (by linarith only [htPos]))
        (by linarith only [hGapPos])
    · exact add_nonneg (div_nonneg (le_of_lt htPos) (le_of_lt hOneSubPos))
        (by linarith only [hGapPos])
    · exact add_nonneg (div_nonneg (by linarith only [htHi]) (by linarith only [htPos]))
        (by linarith only [hGapPos])
  have hγSum : (∑ k : Fin 4, γ k) = 1 := by
    rw [Fin.sum_univ_four]; dsimp [γ, gap]
    field_simp [ne_of_gt htPos, ne_of_gt hOneSubPos]; ring
  let η : ℝ := gap / 8
  have hStepPos : 0 < 1 - η := by dsimp [η]; linarith only [hGapLtOne]
  have hStepHi : 1 - η ≤ 1 := by dsimp [η]; linarith only [hGapPos]
  have hTubeGap : ∀ j k : Fin 4, k ≠ j → |c j k - t| < gap / 48 := by
    intro j k hkj
    have hEq : (3 * t - 1) * (1 - 2 * t) / (96 * t * (1 - t)) = gap / 48 := by
      dsimp [gap]; field_simp [ne_of_gt htPos, ne_of_gt hOneSubPos]; ring
    rw [← hEq]; exact hcTube j k hkj
  refine not_hasSymmetricGroupPolarCertificate_of_orthotope_entry (c := c)
    (σ := Equiv.refl (Fin 4)) (i := 0) (m := diagFaceSourceZeroBoxIndex)
    (γ := γ) (η := 1 - η) hγNonneg hγSum hStepPos ?_
  intro r
  simp only [Equiv.refl_apply, permutedQuarterDir_refl]
  have hPert := abs_lt.mp (sub_box_perturbation_lt_three_mul hcTop
    (show 0 < gap / 48 by linarith only [hGapPos]) hStepPos hStepHi hγNonneg hγSum
    (Or.inr rfl) hTubeGap r)
  have hWcsSym := sub_symContactMat_weightedContactSum (t := t) hγSum r
  obtain ⟨_, ⟨dZ, dO, dTw, dTh⟩⟩ := sub_symContactMat_dir_adjFace_and_diagFace t
  fin_cases r <;> dsimp at hPert hWcsSym ⊢
  · rw [hWcsSym, dZ] at hPert; dsimp [symContactMat, γ, η] at hPert ⊢
    have hLo : gap / 16 < (1 + (1 - gap / 8) * (t - 1)) - (t + (1 - t) * (gap / 4) - gap / 4) := by
      nlinarith only [htLo, htHi, hGapPos]
    have hHi : gap / 16 < (t + (1 - t) * (gap / 4)) - (1 + (1 - gap / 8) * (t - 1)) := by
      nlinarith only [htLo, htHi, hGapPos]
    exact ⟨by linarith only [hPert.1, hLo], by linarith only [hPert.2, hHi]⟩
  · rw [hWcsSym, dO] at hPert; dsimp [symContactMat, γ, η] at hPert ⊢
    have hLoId : (t + (1 - gap / 8) * (t / 2 - 1 / 4)) -
        (t + (1 - t) * ((1 - 2 * t) / (4 * t) + gap / 4) - ((1 - 2 * t) / (4 * t) + gap / 4)) =
        (gap / 8) * (1 / 4 - t / 2) + t * (gap / 4) := by
      field_simp [ne_of_gt htPos]; ring
    have hLo : gap / 16 < (t + (1 - gap / 8) * (t / 2 - 1 / 4)) -
        (t + (1 - t) * ((1 - 2 * t) / (4 * t) + gap / 4) - ((1 - 2 * t) / (4 * t) + gap / 4)) := by
      rw [hLoId]; nlinarith only [htLo, htHi, hGapPos]
    have hHiPos : 0 < (1 - 2 * t) / (4 * t) :=
      div_pos (by linarith only [htHi]) (by linarith only [htPos])
    have hHi : gap / 16 < (t + (1 - t) * ((1 - 2 * t) / (4 * t) + gap / 4)) -
        (t + (1 - gap / 8) * (t / 2 - 1 / 4)) := by
      nlinarith only [htLo, htHi, hGapPos, hGapLtOne, hHiPos]
    exact ⟨by linarith only [hPert.1, hLo], by linarith only [hPert.2, hHi]⟩
  · rw [hWcsSym, dTw] at hPert; dsimp [symContactMat, γ, η] at hPert ⊢
    have hTwoPos : 0 < t / (1 - t) := div_pos htPos hOneSubPos
    have hLo : gap / 16 < (t + (1 - gap / 8) * t) -
        (t + (1 - t) * (t / (1 - t) + gap / 4) - (t / (1 - t) + gap / 4)) := by
      nlinarith only [htLo, htHi, hGapPos, hGapLtOne, hTwoPos]
    have hHiId : (t + (1 - t) * (t / (1 - t) + gap / 4)) - (t + (1 - gap / 8) * t) =
        (1 - t) * (gap / 4) + (gap / 8) * t := by
      field_simp [ne_of_gt hOneSubPos]; ring
    have hHi : gap / 16 < (t + (1 - t) * (t / (1 - t) + gap / 4)) - (t + (1 - gap / 8) * t) := by
      rw [hHiId]; nlinarith only [htLo, htHi, hGapPos]
    exact ⟨by linarith only [hPert.1, hLo], by linarith only [hPert.2, hHi]⟩
  · rw [hWcsSym, dTh] at hPert; dsimp [symContactMat, γ, η] at hPert ⊢
    have hLoId : (t + (1 - gap / 8) * (t / 2 - 1 / 4)) -
        (t + (1 - t) * ((1 - 2 * t) / (4 * t) + gap / 4) - ((1 - 2 * t) / (4 * t) + gap / 4)) =
        (gap / 8) * (1 / 4 - t / 2) + t * (gap / 4) := by
      field_simp [ne_of_gt htPos]; ring
    have hLo : gap / 16 < (t + (1 - gap / 8) * (t / 2 - 1 / 4)) -
        (t + (1 - t) * ((1 - 2 * t) / (4 * t) + gap / 4) - ((1 - 2 * t) / (4 * t) + gap / 4)) := by
      rw [hLoId]; nlinarith only [htLo, htHi, hGapPos]
    have hHiPos : 0 < (1 - 2 * t) / (4 * t) :=
      div_pos (by linarith only [htHi]) (by linarith only [htPos])
    have hHi : gap / 16 < (t + (1 - t) * ((1 - 2 * t) / (4 * t) + gap / 4)) -
        (t + (1 - gap / 8) * (t / 2 - 1 / 4)) := by
      nlinarith only [htLo, htHi, hGapPos, hGapLtOne, hHiPos]
    exact ⟨by linarith only [hPert.1, hLo], by linarith only [hPert.2, hHi]⟩

/-- Unconditional `H_4 ≤ 91` on the `12`-dimensional open `ℓ_∞`-tube around `(1 / 3, 1 / 2)`. -/
theorem coveredBySmallerHomothets_ninety_one_of_general_third_to_half_tube
    {K : Set (Fin 4 → ℝ)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hcube : ∀ x ∈ K, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    (hMaxDet : ∀ w : Fin 4 → (Fin 4 → ℝ), (∀ r, w r ∈ DiffPolar K) → |(Matrix.of w).det| ≤ 1)
    {a : Fin 4 → (Fin 4 → ℝ)} (ha : ∀ k : Fin 4, a k ∈ K ∧ a k + stdBasis k ∈ K)
    (hLower : ∀ k : Fin 4, ¬ IsExceptionalFacet K (fun _ => 1) k 0)
    {c : Fin 4 → (Fin 4 → ℝ)} {ε : Fin 4 → ℝ} {t : ℝ}
    (hcMem : ∀ j : Fin 4, c j ∈ K)
    (hcTop : ∀ j : Fin 4, c j j = 1)
    (hcRel : ∀ j : Fin 4, ∀ k : Fin 4, k ≠ j → 0 < c j k ∧ c j k < 1)
    (hcUniq : ∀ j : Fin 4, ∀ y ∈ K, y j = 1 → y = c j)
    (hεPos : ∀ j : Fin 4, 0 < ε j)
    (hεCone : ∀ j : Fin 4, ∀ y ∈ K, ε j * ‖y - c j‖ ≤ |y j - 1|)
    (htLo : (1 / 3 : ℝ) < t) (htHi : t < (1 / 2 : ℝ))
    (hcTube : ∀ j k : Fin 4, k ≠ j →
      |c j k - t| < (3 * t - 1) * (1 - 2 * t) / (96 * t * (1 - t))) :
    CoveredBySmallerHomothets K 91 :=
  coveredBySmallerHomothets_ninety_one_of_not_symmetricGroupPolarCertificate
    hcomp hconv hint hcube hMaxDet ha hLower hcMem hcTop hcRel hcUniq hεPos hεCone
    (not_hasSymmetricGroupPolarCertificate_of_general_third_to_half_tube hcTop htLo htHi hcTube)

/-- **General `12`-Dimensional Open `ℓ_∞`-Tube on `(1 / 2, 1)`**:
For any `t ∈ (1 / 2, 1)` and any `12`D contact matrix `c` (`c j j = 1`) in the open `ℓ_∞`-tube
`|c j k - t| < (2 * t - 1) / 6` (`k ≠ j`), `∑ k, |c 0 k - c 1 k| < 1`, refuting
`HasSubcaseTwoBPolarCertificate c` in one step. -/
theorem not_hasSubcaseTwoBPolarCertificate_of_general_half_to_one_tube
    {c : Fin 4 → (Fin 4 → ℝ)} {t : ℝ}
    (hcTop : ∀ j : Fin 4, c j j = 1)
    (_htLo : (1 / 2 : ℝ) < t) (htHi : t < 1)
    (hcTube : ∀ j k : Fin 4, k ≠ j → |c j k - t| < (2 * t - 1) / 6) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  rintro ⟨_, _, hSep, _⟩
  have hPairSep := hSep 0 1 (by decide)
  rw [Fin.sum_univ_four, hcTop 0, hcTop 1] at hPairSep
  have hOZ := hcTube 1 0 (by decide)
  have hZO := hcTube 0 1 (by decide)
  have hZTw := hcTube 0 2 (by decide)
  have hOTw := hcTube 1 2 (by decide)
  have hZTh := hcTube 0 3 (by decide)
  have hOTh := hcTube 1 3 (by decide)
  have hOneSubAbs : |1 - t| = 1 - t := abs_of_pos (by linarith only [htHi])
  have hTermZ : |1 - c 1 0| < 1 - t + (2 * t - 1) / 6 := by
    calc |1 - c 1 0| = |(1 - t) - (c 1 0 - t)| := by ring_nf
      _ ≤ |1 - t| + |c 1 0 - t| := abs_sub _ _
      _ = 1 - t + |c 1 0 - t| := by rw [hOneSubAbs]
      _ < 1 - t + (2 * t - 1) / 6 := by linarith only [hOZ]
  have hTermO : |c 0 1 - 1| < 1 - t + (2 * t - 1) / 6 := by
    calc |c 0 1 - 1| = |(c 0 1 - t) - (1 - t)| := by ring_nf
      _ ≤ |c 0 1 - t| + |1 - t| := abs_sub _ _
      _ = |c 0 1 - t| + (1 - t) := by rw [hOneSubAbs]
      _ < 1 - t + (2 * t - 1) / 6 := by linarith only [hZO]
  have hTermTw : |c 0 2 - c 1 2| < 2 * ((2 * t - 1) / 6) := by
    calc |c 0 2 - c 1 2| = |(c 0 2 - t) - (c 1 2 - t)| := by ring_nf
      _ ≤ |c 0 2 - t| + |c 1 2 - t| := abs_sub _ _
      _ < 2 * ((2 * t - 1) / 6) := by linarith only [hZTw, hOTw]
  have hTermTh : |c 0 3 - c 1 3| < 2 * ((2 * t - 1) / 6) := by
    calc |c 0 3 - c 1 3| = |(c 0 3 - t) - (c 1 3 - t)| := by ring_nf
      _ ≤ |c 0 3 - t| + |c 1 3 - t| := abs_sub _ _
      _ < 2 * ((2 * t - 1) / 6) := by linarith only [hZTh, hOTh]
  linarith only [hPairSep, hTermZ, hTermO, hTermTw, hTermTh]

/-- Unconditional `H_4 ≤ 91` on the `12`-dimensional open `ℓ_∞`-tube around `(1 / 2, 1)`. -/
theorem coveredBySmallerHomothets_ninety_one_of_general_half_to_one_tube
    {K : Set (Fin 4 → ℝ)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hcube : ∀ x ∈ K, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    (hMaxDet : ∀ w : Fin 4 → (Fin 4 → ℝ), (∀ r, w r ∈ DiffPolar K) → |(Matrix.of w).det| ≤ 1)
    {a : Fin 4 → (Fin 4 → ℝ)} (ha : ∀ k : Fin 4, a k ∈ K ∧ a k + stdBasis k ∈ K)
    (hLower : ∀ k : Fin 4, ¬ IsExceptionalFacet K (fun _ => 1) k 0)
    {c : Fin 4 → (Fin 4 → ℝ)} {ε : Fin 4 → ℝ} {t : ℝ}
    (hcMem : ∀ j : Fin 4, c j ∈ K)
    (hcTop : ∀ j : Fin 4, c j j = 1)
    (hcRel : ∀ j : Fin 4, ∀ k : Fin 4, k ≠ j → 0 < c j k ∧ c j k < 1)
    (hcUniq : ∀ j : Fin 4, ∀ y ∈ K, y j = 1 → y = c j)
    (hεPos : ∀ j : Fin 4, 0 < ε j)
    (hεCone : ∀ j : Fin 4, ∀ y ∈ K, ε j * ‖y - c j‖ ≤ |y j - 1|)
    (htLo : (1 / 2 : ℝ) < t) (htHi : t < 1)
    (hcTube : ∀ j k : Fin 4, k ≠ j → |c j k - t| < (2 * t - 1) / 6) :
    CoveredBySmallerHomothets K 91 :=
  coveredBySmallerHomothets_ninety_one_of_not_symmetricGroupPolarCertificate
    hcomp hconv hint hcube hMaxDet ha hLower hcMem hcTop hcRel hcUniq hεPos hεCone
    (fun hSym => not_hasSubcaseTwoBPolarCertificate_of_general_half_to_one_tube hcTop htLo htHi
      hcTube (hasSubcaseTwoBPolarCertificate_of_symmetricGroup hSym))

/-- Explicit positive `12`-dimensional `ℓ_∞`-radius around any diagonal point `t ∈ (0, 1) \ {1 / 4, 1 / 3}`
within which `CoveredBySmallerHomothets K 91` holds unconditionally without symmetry assumptions. -/
def diagonalOpenTubeRadius (t : ℝ) : ℝ :=
  if t < 1 / 4 then 1 / 4 - t
  else if t < 1 / 3 then (4 * t - 1) * (1 - 3 * t) / (192 * t * (1 - t))
  else if t < 1 / 2 then (3 * t - 1) * (1 - 2 * t) / (96 * t * (1 - t))
  else if t = 1 / 2 then 1 / 256
  else (2 * t - 1) / 6

/-- Every diagonal parameter `t ∈ (0, 1) \ {1 / 4, 1 / 3}` has a strictly positive `12`-dimensional
open `ℓ_∞`-tube radius `diagonalOpenTubeRadius t > 0`. -/
theorem diagonalOpenTubeRadius_pos {t : ℝ}
    (htPos : 0 < t) (htLtOne : t < 1) (htNeQuarter : t ≠ (1 / 4 : ℝ)) (htNeThird : t ≠ (1 / 3 : ℝ)) :
    0 < diagonalOpenTubeRadius t := by
  dsimp [diagonalOpenTubeRadius]
  by_cases hQ : t < (1 / 4 : ℝ)
  · simp only [hQ, ↓reduceIte]; linarith only [hQ]
  · simp only [hQ, ↓reduceIte]
    have hGtQ : (1 / 4 : ℝ) < t := lt_of_le_of_ne (not_lt.mp hQ) htNeQuarter.symm
    by_cases hTh : t < (1 / 3 : ℝ)
    · simp only [hTh, ↓reduceIte]
      exact div_pos (mul_pos (by linarith only [hGtQ]) (by linarith only [hTh]))
        (mul_pos (by linarith only [htPos]) (by linarith only [htLtOne]))
    · simp only [hTh, ↓reduceIte]
      have hGtTh : (1 / 3 : ℝ) < t := lt_of_le_of_ne (not_lt.mp hTh) htNeThird.symm
      by_cases hHalf : t < (1 / 2 : ℝ)
      · simp only [hHalf, ↓reduceIte]
        exact div_pos (mul_pos (by linarith only [hGtTh]) (by linarith only [hHalf]))
          (mul_pos (by linarith only [htPos]) (by linarith only [htLtOne]))
      · simp only [hHalf, ↓reduceIte]
        by_cases hEqHalf : t = (1 / 2 : ℝ)
        · simp only [hEqHalf, ↓reduceIte]; norm_num
        · simp only [hEqHalf, ↓reduceIte]
          have hGtHalf : (1 / 2 : ℝ) < t := lt_of_le_of_ne (not_lt.mp hHalf) (Ne.symm hEqHalf)
          linarith only [hGtHalf]

/-- **Master `12`-Dimensional Diagonal Open Tube Theorem (`(0, 1) \ {1 / 4, 1 / 3}`)**:
Every Case-2 normalized maximum-determinant body `K ⊆ [0, 1]^4` whose `12` off-diagonal contact
coordinates lie within `diagonalOpenTubeRadius t` of any `t ∈ (0, 1) \ {1 / 4, 1 / 3}` is
unconditionally covered by `91` smaller positive homothets. -/
theorem coveredBySmallerHomothets_ninety_one_of_general_diagonal_open_tube
    {K : Set (Fin 4 → ℝ)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hcube : ∀ x ∈ K, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    (hMaxDet : ∀ w : Fin 4 → (Fin 4 → ℝ), (∀ r, w r ∈ DiffPolar K) → |(Matrix.of w).det| ≤ 1)
    {a : Fin 4 → (Fin 4 → ℝ)} (ha : ∀ k : Fin 4, a k ∈ K ∧ a k + stdBasis k ∈ K)
    (hLower : ∀ k : Fin 4, ¬ IsExceptionalFacet K (fun _ => 1) k 0)
    {c : Fin 4 → (Fin 4 → ℝ)} {ε : Fin 4 → ℝ} {t : ℝ}
    (hcMem : ∀ j : Fin 4, c j ∈ K)
    (hcTop : ∀ j : Fin 4, c j j = 1)
    (hcRel : ∀ j : Fin 4, ∀ k : Fin 4, k ≠ j → 0 < c j k ∧ c j k < 1)
    (hcUniq : ∀ j : Fin 4, ∀ y ∈ K, y j = 1 → y = c j)
    (hεPos : ∀ j : Fin 4, 0 < ε j)
    (hεCone : ∀ j : Fin 4, ∀ y ∈ K, ε j * ‖y - c j‖ ≤ |y j - 1|)
    (_htPos : 0 < t) (htLtOne : t < 1)
    (htNeQuarter : t ≠ (1 / 4 : ℝ)) (htNeThird : t ≠ (1 / 3 : ℝ))
    (hcTube : ∀ j k : Fin 4, k ≠ j → |c j k - t| < diagonalOpenTubeRadius t) :
    CoveredBySmallerHomothets K 91 := by
  dsimp [diagonalOpenTubeRadius] at hcTube
  by_cases hQ : t < (1 / 4 : ℝ)
  · simp only [hQ, ↓reduceIte] at hcTube
    refine coveredBySmallerHomothets_ninety_one_of_outer_corner_contact
      hcomp hconv hint hcube ha hLower hcMem hcTop hcRel hcUniq hεPos hεCone (i := 0) ?_
    intro k hkZ
    exact Or.inl (by linarith only [(abs_lt.mp (hcTube 0 k hkZ)).2])
  · simp only [hQ, ↓reduceIte] at hcTube
    have hGtQ : (1 / 4 : ℝ) < t := lt_of_le_of_ne (not_lt.mp hQ) htNeQuarter.symm
    by_cases hTh : t < (1 / 3 : ℝ)
    · simp only [hTh, ↓reduceIte] at hcTube
      exact coveredBySmallerHomothets_ninety_one_of_general_quarter_to_third_tube
        hcomp hconv hint hcube hMaxDet ha hLower hcMem hcTop hcRel hcUniq hεPos hεCone
        hGtQ hTh hcTube
    · simp only [hTh, ↓reduceIte] at hcTube
      have hGtTh : (1 / 3 : ℝ) < t := lt_of_le_of_ne (not_lt.mp hTh) htNeThird.symm
      by_cases hHalf : t < (1 / 2 : ℝ)
      · simp only [hHalf, ↓reduceIte] at hcTube
        exact coveredBySmallerHomothets_ninety_one_of_general_third_to_half_tube
          hcomp hconv hint hcube hMaxDet ha hLower hcMem hcTop hcRel hcUniq hεPos hεCone
          hGtTh hHalf hcTube
      · simp only [hHalf, ↓reduceIte] at hcTube
        by_cases hEqHalf : t = (1 / 2 : ℝ)
        · simp only [hEqHalf, ↓reduceIte] at hcTube
          subst hEqHalf
          exact coveredBySmallerHomothets_ninety_one_near_midpoint_wide
            hcomp hconv hint hcube hMaxDet ha hLower hcMem hcTop hcRel hcUniq hεPos hεCone hcTube
        · simp only [hEqHalf, ↓reduceIte] at hcTube
          have hGtHalf : (1 / 2 : ℝ) < t := lt_of_le_of_ne (not_lt.mp hHalf) (Ne.symm hEqHalf)
          exact coveredBySmallerHomothets_ninety_one_of_general_half_to_one_tube
            hcomp hconv hint hcube hMaxDet ha hLower hcMem hcTop hcRel hcUniq hεPos hεCone
            hGtHalf htLtOne hcTube

/-- **General `12`-Dimensional Asymmetric Open `adjFace` Hypercube (`S_4`-Hub-Indexed)**:
For any hub facet `h : Fin 4` and any asymmetric `12`D contact matrix `c` (`c k k = 1`) satisfying
`|c i j - 3 / 10| < 1 / 1280` (`i ≠ j`, `i ≠ h`) and `|c h j - 7 / 10| < 1 / 1280` (`j ≠ h`),
`(Equiv.swap 2 3)`-permuted `adjFaceSourceZeroBoxIndex` enters the open chord-hull orthotope,
refuting `HasSymmetricGroupPolarCertificate c` across four interior `12`D open hypercubes extending
strictly beyond the `3 / 10` boundary of `coveredBySmallerHomothets_ninety_one_of_general_corner_cone`. -/
theorem not_hasSymmetricGroupPolarCertificate_of_general_adjFace_cone
    {c : Fin 4 → (Fin 4 → ℝ)} (h : Fin 4)
    (hcTop : ∀ k : Fin 4, c k k = 1)
    (hcInner : ∀ i j : Fin 4, i ≠ j → i ≠ h → |c i j - 3 / 10| < (1 / 1280 : ℝ))
    (hcHub : ∀ j : Fin 4, j ≠ h → |c h j - 7 / 10| < (1 / 1280 : ℝ)) :
    ¬ HasSymmetricGroupPolarCertificate c := by
  intro hCert
  let τ : Equiv.Perm (Fin 4) := Equiv.swap h 3
  have hCertPerm : HasSymmetricGroupPolarCertificate (permutedContactMatrix τ c) :=
    hasSymmetricGroupPolarCertificate_permuted τ hCert
  let cP : Fin 4 → (Fin 4 → ℝ) := permutedContactMatrix τ c
  have hcPTop : ∀ k : Fin 4, cP k k = 1 := fun k => by
    dsimp [cP, permutedContactMatrix]; exact hcTop (τ k)
  have hTauThree : τ 3 = h := Equiv.swap_apply_right h 3
  have hcPInner : ∀ i j : Fin 4, i ≠ j → i ≠ 3 → |cP i j - 3 / 10| < (1 / 1280 : ℝ) := by
    intro i j hij hiThree
    dsimp [cP, permutedContactMatrix]
    refine hcInner (τ i) (τ j) (fun hEq => hij (τ.injective hEq)) ?_
    intro hEqH; apply hiThree; apply τ.injective; rw [hEqH, hTauThree]
  have hcPHub : ∀ j : Fin 4, j ≠ 3 → |cP 3 j - 7 / 10| < (1 / 1280 : ℝ) := by
    intro j hjThree
    dsimp [cP, permutedContactMatrix]; rw [hTauThree]
    refine hcHub (τ j) fun hEqH => hjThree ?_
    apply τ.injective; rw [hEqH, hTauThree]
  let γ : Fin 4 → ℝ := ![(1 / 40 : ℝ), 1 / 40, 27 / 40, 11 / 40]
  let σ : Equiv.Perm (Fin 4) := Equiv.swap (2 : Fin 4) 3
  refine not_hasSymmetricGroupPolarCertificate_of_orthotope_entry (c := cP)
    (σ := σ) (i := 0) (m := adjFaceSourceZeroBoxIndex) (γ := γ) (η := 23 / 20)
    (fun k => by fin_cases k <;> norm_num [γ])
    (by simp [Fin.sum_univ_four, γ]; norm_num)
    (by norm_num) ?_ hCertPerm
  have hσZ : σ 0 = 0 := by decide
  rw [hσZ]
  intro r
  have hZO := abs_lt.mp (hcPInner 0 1 (by decide) (by decide))
  have hZTw := abs_lt.mp (hcPInner 0 2 (by decide) (by decide))
  have hZTh := abs_lt.mp (hcPInner 0 3 (by decide) (by decide))
  have hOZ := abs_lt.mp (hcPInner 1 0 (by decide) (by decide))
  have hOTw := abs_lt.mp (hcPInner 1 2 (by decide) (by decide))
  have hOTh := abs_lt.mp (hcPInner 1 3 (by decide) (by decide))
  have hTwZ := abs_lt.mp (hcPInner 2 0 (by decide) (by decide))
  have hTwO := abs_lt.mp (hcPInner 2 1 (by decide) (by decide))
  have hTwTh := abs_lt.mp (hcPInner 2 3 (by decide) (by decide))
  have hThZ := abs_lt.mp (hcPHub 0 (by decide))
  have hThO := abs_lt.mp (hcPHub 1 (by decide))
  have hThTw := abs_lt.mp (hcPHub 2 (by decide))
  have hZZ := hcPTop 0
  have hOO := hcPTop 1
  have hTwTw := hcPTop 2
  have hThTh := hcPTop 3
  dsimp [weightedContactSum, permutedQuarterDir, γ, σ]
  simp only [coordPermLinearEquiv_symm_apply, Equiv.symm_swap]
  dsimp [contactQuarterDir, permutedContactMatrix, adjFaceSourceZeroBoxIndex, symmetricQuarterBox]
  rw [fin88ToIndex_indexToFin88]
  have hSwapVals : Equiv.swap (2 : Fin 4) 3 0 = 0 ∧ Equiv.swap (2 : Fin 4) 3 1 = 1 ∧
      Equiv.swap (2 : Fin 4) 3 2 = 3 ∧ Equiv.swap (2 : Fin 4) 3 3 = 2 := by decide
  have hrIdx : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by fin_cases r <;> simp
  rcases hrIdx with rfl | rfl | rfl | rfl
  · simp only [Fin.sum_univ_four, Fin.isValue, QBox.width, QBox.center, quarterBox,
      cyclicOffset, halfSeg, endPtSeg, stdBasis, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, hSwapVals.1, hSwapVals.2.1, hSwapVals.2.2.1, hSwapVals.2.2.2, hZZ]
    norm_num; constructor <;> linarith
  · simp only [Fin.sum_univ_four, Fin.isValue, QBox.width, QBox.center, quarterBox,
      cyclicOffset, halfSeg, endPtSeg, stdBasis, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, hSwapVals.1, hSwapVals.2.1, hSwapVals.2.2.1, hSwapVals.2.2.2, hOO]
    norm_num; constructor <;> linarith
  · simp only [Fin.sum_univ_four, Fin.isValue, QBox.width, QBox.center, quarterBox,
      cyclicOffset, halfSeg, endPtSeg, stdBasis, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, hSwapVals.1, hSwapVals.2.1, hSwapVals.2.2.1, hSwapVals.2.2.2, hTwTw]
    norm_num; constructor <;> linarith
  · simp only [Fin.sum_univ_four, Fin.isValue, QBox.width, QBox.center, quarterBox,
      cyclicOffset, halfSeg, endPtSeg, stdBasis, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, hSwapVals.1, hSwapVals.2.1, hSwapVals.2.2.1, hSwapVals.2.2.2, hThTh]
    norm_num; constructor <;> linarith

/-- Unconditional `H_4 ≤ 91` on four `S_4`-hub-indexed `12`-dimensional asymmetric open `adjFace`
hypercubes around `(3 / 10, 7 / 10)`. -/
theorem coveredBySmallerHomothets_ninety_one_of_general_adjFace_cone
    {K : Set (Fin 4 → ℝ)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hcube : ∀ x ∈ K, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    (hMaxDet : ∀ w : Fin 4 → (Fin 4 → ℝ), (∀ r, w r ∈ DiffPolar K) → |(Matrix.of w).det| ≤ 1)
    {a : Fin 4 → (Fin 4 → ℝ)} (ha : ∀ k : Fin 4, a k ∈ K ∧ a k + stdBasis k ∈ K)
    (hLower : ∀ k : Fin 4, ¬ IsExceptionalFacet K (fun _ => 1) k 0)
    {c : Fin 4 → (Fin 4 → ℝ)} {ε : Fin 4 → ℝ} (h : Fin 4)
    (hcMem : ∀ j : Fin 4, c j ∈ K)
    (hcTop : ∀ j : Fin 4, c j j = 1)
    (hcRel : ∀ j : Fin 4, ∀ k : Fin 4, k ≠ j → 0 < c j k ∧ c j k < 1)
    (hcUniq : ∀ j : Fin 4, ∀ y ∈ K, y j = 1 → y = c j)
    (hεPos : ∀ j : Fin 4, 0 < ε j)
    (hεCone : ∀ j : Fin 4, ∀ y ∈ K, ε j * ‖y - c j‖ ≤ |y j - 1|)
    (hcInner : ∀ i j : Fin 4, i ≠ j → i ≠ h → |c i j - 3 / 10| < (1 / 1280 : ℝ))
    (hcHub : ∀ j : Fin 4, j ≠ h → |c h j - 7 / 10| < (1 / 1280 : ℝ)) :
    CoveredBySmallerHomothets K 91 :=
  coveredBySmallerHomothets_ninety_one_of_not_symmetricGroupPolarCertificate
    hcomp hconv hint hcube hMaxDet ha hLower hcMem hcTop hcRel hcUniq hεPos hεCone
    (not_hasSymmetricGroupPolarCertificate_of_general_adjFace_cone h hcTop hcInner hcHub)

end

end TruthMines.HadwigerCoveringFourDim
