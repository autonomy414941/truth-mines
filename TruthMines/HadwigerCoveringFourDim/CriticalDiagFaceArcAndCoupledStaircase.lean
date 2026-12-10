import TruthMines.HadwigerCoveringFourDim.DoubleCriticalApexBallsAndNearEighthBand

/-!
# Critical `diagFace` Boundary Arc and Two-Variable Coupled-Cofactor Staircase Closures

This module advances the `3`-vs-`1` and general `12`-dimensional unconditional `H_4 ≤ 91` frontier
across two complementary analytic regimes:

1. **Analytic Critical `diagFace` Boundary Arc Closure (`255 / 2048 ≤ eps ≤ 1 / 8`)**:
   Proves `¬ HasSubcaseTwoBPolarCertificate c` and `CoveredBySmallerHomothets K 91` along the
   continuous critical lower curve `alpha = 1 / (3 - 12 * eps)` for all `255 / 2048 ≤ eps ≤ 1 / 8`
   by establishing ray rigidity `u 1 = u 0`, `u 2 = u 0`, `u 3 = (3 * alpha - 2) * u 0` of
   `diagFaceSourceZeroBoxIndex` and combining the `4 × 4` and three `3 × 3` determinant bounds on
   `(wZero, wOne, wTwo, uDF)`.
2. **Two-Variable `(dP, dQ)` Pinching + Coupled Hub-Sum Cofactor + `(wOne, u)` Minor Staircase**:
   Upgrades single-deficit hub pinching to separate hub/diagonal deficits `(dP, dQ)` using the
   sharper `(1 / 2 + epsLo)` weight on `1 - w_i 3`, adds the coupled hub-sum lower bound
   `(1 - w_k 3) - (1 - aLo) / (1 + aLo) ≤ w_{k, j} + w_{k, m}` inside the `4 × 4` cofactor, and
   pairs `wOne` with `u` on columns `(1, 3)` (`(1 - dP) * u 1 + (1 - dQ) * u 3 ≤ 1`) to close:
   - `0 < eps ≤ 1 / 45` across **all** `0 ≤ alpha ≤ 1`;
   - `0 < eps ≤ 1 / 36` across `2 / 3 ≤ alpha ≤ 1`;
   - `0 < eps ≤ 1 / 32` across `7 / 8 ≤ alpha ≤ 1`;
   - `0 < eps ≤ 1 / 29` across `15 / 16 ≤ alpha ≤ 1`.
-/

set_option autoImplicit false

namespace TruthMines.HadwigerCoveringFourDim

open scoped BigOperators Matrix

noncomputable section

/-! ## Section 1: Analytic Critical `diagFace` Boundary Arc Closure (`255 / 2048 ≤ eps ≤ 1 / 8`) -/

private lemma critical_diagFace_curve_rigid_ray
    {PointPool : Set (Fin 4 → ℝ)} {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsLo : (255 / 2048 : ℝ) ≤ eps) (hepsHi : eps ≤ (1 / 8 : ℝ))
    (hCurve : alpha = 1 / (3 - 12 * eps))
    (hCube : ∀ x ∈ PointPool, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    (hChords : ∀ k : Fin 4, c k ∈ PointPool ∧ c k - stdBasis k ∈ PointPool)
    {u yMin : Fin 4 → ℝ} (huAbs : ∀ r : Fin 4, |u r| ≤ 1)
    (hyMinMem : yMin ∈ PointPool)
    (hSup : ∀ y ∈ PointPool, (∑ k : Fin 4, u k * y k) ≤ ∑ k : Fin 4, u k * c 0 k)
    (hDir : 0 ≤ ∑ k : Fin 4, u k * contactQuarterDir c diagFaceSourceZeroBoxIndex k)
    (hWid : (∑ k : Fin 4, u k * (c 0 k - yMin k)) = 1) :
    (569 / 1000 : ℝ) ≤ u 0 ∧ u 1 = u 0 ∧ u 2 = u 0 ∧ |u 3| ≤ (8 / 1000 : ℝ) := by
  obtain ⟨dZ, dO, dTw, dTh⟩ := threeVsOne_contactQuarterDir_diagFaceSourceZero hc
  have hBZero := hSup (c 0 - stdBasis 0) (hChords 0).2
  have hCOne := hSup (c 1) (hChords 1).1
  have hCTwo := hSup (c 2) (hChords 2).1
  have hBThree := hSup (c 3 - stdBasis 3) (hChords 3).2
  simp only [Fin.sum_univ_four, Pi.sub_apply, stdBasis, Fin.isValue, ↓reduceIte,
    hc.1 0, hc.1 1, hc.1 2, hc.1 3,
    hc.2.1 0 1 (by decide) (by decide), hc.2.1 0 2 (by decide) (by decide),
    hc.2.1 0 3 (by decide) (by decide), hc.2.1 1 0 (by decide) (by decide),
    hc.2.1 1 2 (by decide) (by decide), hc.2.1 1 3 (by decide) (by decide),
    hc.2.1 2 0 (by decide) (by decide), hc.2.1 2 1 (by decide) (by decide),
    hc.2.1 2 3 (by decide) (by decide), hc.2.2 0 (by decide), hc.2.2 1 (by decide),
    hc.2.2 2 (by decide)] at hBZero hCOne hCTwo hBThree
  norm_num at hBZero hCOne hCTwo hBThree
  rw [Fin.sum_univ_four, dZ, dO, dTw, dTh] at hDir
  have huZeroNonneg : 0 ≤ u 0 := by linarith only [hBZero]
  have hDenPos : 0 < 3 - 12 * eps := by linarith only [hepsHi]
  have hCurveMul : alpha * (3 - 12 * eps) = 1 := by
    rw [hCurve]; exact div_mul_cancel₀ 1 (ne_of_gt hDenPos)
  have hUOneLe : u 1 ≤ u 0 := by nlinarith only [hCOne, hepsLo]
  have hUTwoLe : u 2 ≤ u 0 := by nlinarith only [hCTwo, hepsLo]
  have hAlphaVal : alpha * (1 - 4 * eps) = (1 / 3 : ℝ) := by linarith only [hCurveMul]
  have hAlphaLe : alpha ≤ (2 / 3 : ℝ) := by
    rw [hCurve]
    rw [div_le_iff₀ hDenPos]
    linarith only [hepsHi]
  have hSubThree :
      0 ≤ (u 0 * 1 + u 1 * (1 / 2 - eps) + u 2 * (1 / 2 - eps) + u 3 * (1 / 2 - eps)) -
        (u 0 * (1 / 2 + alpha * eps) + u 1 * (1 / 2 + alpha * eps) +
          u 2 * (1 / 2 + alpha * eps) + u 3 * (1 - 1)) := by
    linarith only [hBThree]
  have hPolyLe :
      (alpha * eps * (1 - 4 * eps) - 2 * eps ^ 2) * (u 0 - u 1) +
      (1 - 3 * eps + alpha * eps * (1 - 4 * eps)) * (u 0 - u 2) ≤ 0 := by
    have hComb :
        (alpha * eps * (1 - 4 * eps) - 2 * eps ^ 2) * (u 0 - u 1) +
        (1 - 3 * eps + alpha * eps * (1 - 4 * eps)) * (u 0 - u 2) =
        eps * (alpha * (3 - 12 * eps) - 1) * u 0 -
        2 * eps * ((u 0 * 1 + u 1 * (1 / 2 - eps) + u 2 * (1 / 2 - eps) + u 3 * (1 / 2 - eps)) -
          (u 0 * (1 / 2 + alpha * eps) + u 1 * (1 / 2 + alpha * eps) +
            u 2 * (1 / 2 + alpha * eps) + u 3 * (1 - 1))) -
        4 * (1 / 2 - eps) * (u 0 * (-(1 + (1 - alpha) * eps) / 2) +
          u 1 * (alpha * eps / 2) + u 2 * ((1 - (1 - alpha) * eps) / 2) +
          u 3 * (-eps / 2)) := by ring
    rw [hCurveMul, sub_self, mul_zero, zero_mul] at hComb
    nlinarith only [hComb, hSubThree, hDir, hepsLo, hepsHi]
  have hCoeffOnePos : 0 < alpha * eps * (1 - 4 * eps) - 2 * eps ^ 2 := by
    have hId : alpha * eps * (1 - 4 * eps) = (1 / 3 : ℝ) * eps := by
      calc alpha * eps * (1 - 4 * eps) = (alpha * (1 - 4 * eps)) * eps := by ring
        _ = (1 / 3 : ℝ) * eps := by rw [hAlphaVal]
    nlinarith only [hId, hepsLo, hepsHi]
  have hCoeffTwoPos : 0 < 1 - 3 * eps + alpha * eps * (1 - 4 * eps) := by
    nlinarith only [hCoeffOnePos, hepsLo, hepsHi]
  have hOEq : u 1 = u 0 := by
    nlinarith only [hPolyLe, hCoeffOnePos, hCoeffTwoPos, hUOneLe, hUTwoLe]
  have hTwEq : u 2 = u 0 := by
    nlinarith only [hPolyLe, hCoeffOnePos, hCoeffTwoPos, hUOneLe, hUTwoLe]
  have hThreeUpper : u 3 ≤ (3 * alpha - 2) * u 0 := by
    rw [hOEq, hTwEq] at hDir
    have hDirSimp : eps * ((3 * alpha - 2) * u 0 - u 3) ≥ 0 := by linarith only [hDir]
    nlinarith only [hDirSimp, hepsLo]
  have hThreeLower : (3 * alpha - 2) * u 0 ≤ u 3 := by
    rw [hOEq, hTwEq] at hSubThree
    have hId : (u 0 * 1 + u 0 * (1 / 2 - eps) + u 0 * (1 / 2 - eps) + u 3 * (1 / 2 - eps)) -
        (u 0 * (1 / 2 + alpha * eps) + u 0 * (1 / 2 + alpha * eps) +
          u 0 * (1 / 2 + alpha * eps) + u 3 * 0) =
        (1 / 2 - eps) * (u 3 - (3 * alpha - 2) * u 0) +
        (1 / 2 : ℝ) * (alpha * (3 - 12 * eps) - 1) * u 0 := by ring
    simp only [hCurveMul, sub_self, mul_zero, zero_mul, add_zero] at hId hSubThree
    nlinarith only [hSubThree, hId, hepsHi]
  have hThreeEq : u 3 = (3 * alpha - 2) * u 0 := le_antisymm hThreeUpper hThreeLower
  have hSlopeBounds : -(2 / 257 : ℝ) ≤ 3 * alpha - 2 ∧ 3 * alpha - 2 ≤ 0 := by
    refine ⟨?_, by linarith only [hAlphaLe]⟩
    have hLowerAlpha : (512 / 771 : ℝ) ≤ alpha := by
      rw [hCurve, le_div_iff₀ hDenPos]; linarith only [hepsLo]
    linarith only [hLowerAlpha]
  have hAbsThree : |u 3| ≤ (8 / 1000 : ℝ) := by
    rw [hThreeEq, abs_mul, abs_of_nonneg huZeroNonneg]
    have hSlopeAbs : |3 * alpha - 2| ≤ (2 / 257 : ℝ) :=
      abs_le.mpr ⟨hSlopeBounds.1, by linarith only [hSlopeBounds.2]⟩
    have hUZeroLeOne : u 0 ≤ 1 := (abs_le.mp (huAbs 0)).2
    have hProd : |3 * alpha - 2| * u 0 ≤ (2 / 257 : ℝ) * 1 :=
      mul_le_mul hSlopeAbs hUZeroLeOne huZeroNonneg (by norm_num)
    linarith only [hProd]
  have hyZ := (hCube yMin hyMinMem 0).1
  have hyO := (hCube yMin hyMinMem 1).1
  have hyTw := (hCube yMin hyMinMem 2).1
  have hyThHi := (hCube yMin hyMinMem 3).2
  simp only [Fin.sum_univ_four, Fin.isValue, hc.1 0,
    hc.2.1 0 1 (by decide) (by decide), hc.2.1 0 2 (by decide) (by decide),
    hc.2.1 0 3 (by decide) (by decide), hOEq, hTwEq, hThreeEq] at hWid
  have hThreeTermLe : ((3 * alpha - 2) * u 0) * (1 / 2 - eps - yMin 3) ≤
      (2 / 257 : ℝ) * (5 / 8 : ℝ) * u 0 := by
    have hInnerLe : (3 * alpha - 2) * (1 / 2 - eps - yMin 3) ≤ (2 / 257 : ℝ) * (5 / 8 : ℝ) := by
      nlinarith only [hSlopeBounds.1, hSlopeBounds.2, hyThHi, hepsLo, hepsHi]
    have hScaled := mul_le_mul_of_nonneg_right hInnerLe huZeroNonneg
    linarith only [hScaled]
  have huZeroGe : (569 / 1000 : ℝ) ≤ u 0 := by
    nlinarith only [hWid, hThreeTermLe, hyZ, hyO, hyTw, huZeroNonneg, hepsLo, hepsHi]
  exact ⟨huZeroGe, hOEq, hTwEq, hAbsThree⟩

private lemma critical_diagFace_curve_hub_bounds
    {PointPool PolarPool : Set (Fin 4 → ℝ)} {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsLo : (255 / 2048 : ℝ) ≤ eps) (hepsHi : eps ≤ (1 / 8 : ℝ))
    (hCurve : alpha = 1 / (3 - 12 * eps))
    (hChords : ∀ k : Fin 4, c k ∈ PointPool ∧ c k - stdBasis k ∈ PointPool)
    (hPolar : ∀ w ∈ PolarPool, ∀ x ∈ PointPool, ∀ y ∈ PointPool,
      |∑ k : Fin 4, w k * (x k - y k)| ≤ 1)
    {i pIdx qIdx : Fin 4}
    (hTriple : (i = 0 ∧ pIdx = 1 ∧ qIdx = 2) ∨
      (i = 1 ∧ pIdx = 2 ∧ qIdx = 0) ∨
      (i = 2 ∧ pIdx = 0 ∧ qIdx = 1))
    {w : Fin 4 → ℝ} (hwMem : w ∈ PolarPool)
    (hwEq : (∑ k : Fin 4, w k * (c 3 k - c i k)) = 1) :
    (8 / 15 : ℝ) ≤ w 3 ∧ w 3 ≤ 1 ∧
    (1 / 10 : ℝ) ≤ w pIdx - w i ∧ w pIdx - w i ≤ (2048 / 1279 : ℝ) ∧
    (1 / 10 : ℝ) ≤ w qIdx - w i ∧ w qIdx - w i ≤ (2048 / 1279 : ℝ) ∧
    (24 / 5 : ℝ) - (1501 / 500 : ℝ) * w 3 ≤ (w pIdx - w i) + (w qIdx - w i) := by
  have hwAbs : ∀ r : Fin 4, |w r| ≤ 1 := polar_coord_abs_le_one hChords hPolar hwMem
  have hP := (abs_le.mp (hwAbs 3)).2
  have hQLo := (abs_le.mp (hwAbs i)).1
  have hDenPos : 0 < 3 - 12 * eps := by linarith only [hepsHi]
  have hCurveMul : alpha * (3 - 12 * eps) = 1 := by
    rw [hCurve]; exact div_mul_cancel₀ 1 (ne_of_gt hDenPos)
  have hXBound := (abs_le.mp (hPolar w hwMem (c pIdx) (hChords pIdx).1 (c i) (hChords i).1)).2
  have hYBound := (abs_le.mp (hPolar w hwMem (c qIdx) (hChords qIdx).1 (c i) (hChords i).1)).2
  have hXId : (∑ k : Fin 4, w k * (c pIdx k - c i k)) = (1 / 2 + eps) * (w pIdx - w i) := by
    rcases hTriple with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      { simp only [Fin.sum_univ_four, Fin.isValue,
          hc.1 0, hc.1 1, hc.1 2,
          hc.2.1 0 1 (by decide) (by decide), hc.2.1 0 2 (by decide) (by decide),
          hc.2.1 0 3 (by decide) (by decide), hc.2.1 1 0 (by decide) (by decide),
          hc.2.1 1 2 (by decide) (by decide), hc.2.1 1 3 (by decide) (by decide),
          hc.2.1 2 0 (by decide) (by decide), hc.2.1 2 1 (by decide) (by decide),
          hc.2.1 2 3 (by decide) (by decide)]
        ring }
  have hYId : (∑ k : Fin 4, w k * (c qIdx k - c i k)) = (1 / 2 + eps) * (w qIdx - w i) := by
    rcases hTriple with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      { simp only [Fin.sum_univ_four, Fin.isValue,
          hc.1 0, hc.1 1, hc.1 2,
          hc.2.1 0 1 (by decide) (by decide), hc.2.1 0 2 (by decide) (by decide),
          hc.2.1 0 3 (by decide) (by decide), hc.2.1 1 0 (by decide) (by decide),
          hc.2.1 1 2 (by decide) (by decide), hc.2.1 1 3 (by decide) (by decide),
          hc.2.1 2 0 (by decide) (by decide), hc.2.1 2 1 (by decide) (by decide),
          hc.2.1 2 3 (by decide) (by decide)]
        ring }
  rw [hXId] at hXBound
  rw [hYId] at hYBound
  have hXLe : w pIdx - w i ≤ 1 / (1 / 2 + eps) :=
    (le_div_iff₀ (by linarith only [hepsLo])).mpr (by linarith only [hXBound])
  have hYLe : w qIdx - w i ≤ 1 / (1 / 2 + eps) :=
    (le_div_iff₀ (by linarith only [hepsLo])).mpr (by linarith only [hYBound])
  have hXNumLe : w pIdx - w i ≤ (2048 / 1279 : ℝ) := by
    refine le_trans hXLe ?_
    rw [div_le_iff₀ (by linarith only [hepsLo])]
    linarith only [hepsLo]
  have hYNumLe : w qIdx - w i ≤ (2048 / 1279 : ℝ) := by
    refine le_trans hYLe ?_
    rw [div_le_iff₀ (by linarith only [hepsLo])]
    linarith only [hepsLo]
  have hPairId :
      (1 + alpha) * eps * ((w pIdx - w i) + (w qIdx - w i)) +
      (1 / 2 + eps) * w 3 - w i * (1 / 2 - (2 + 3 * alpha) * eps) = 1 := by
    have hLhsEq :
        (1 + alpha) * eps * ((w pIdx - w i) + (w qIdx - w i)) +
        (1 / 2 + eps) * w 3 - w i * (1 / 2 - (2 + 3 * alpha) * eps) =
        ∑ k : Fin 4, w k * (c 3 k - c i k) := by
      rcases hTriple with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        { simp only [Fin.sum_univ_four, Fin.isValue,
            hc.1 0, hc.1 1, hc.1 2, hc.1 3,
            hc.2.1 0 1 (by decide) (by decide), hc.2.1 0 2 (by decide) (by decide),
            hc.2.1 0 3 (by decide) (by decide), hc.2.1 1 0 (by decide) (by decide),
            hc.2.1 1 2 (by decide) (by decide), hc.2.1 1 3 (by decide) (by decide),
            hc.2.1 2 0 (by decide) (by decide), hc.2.1 2 1 (by decide) (by decide),
            hc.2.1 2 3 (by decide) (by decide), hc.2.2 0 (by decide), hc.2.2 1 (by decide),
            hc.2.2 2 (by decide)]
          ring }
    rw [hLhsEq, hwEq]
  have hCoeffQNonneg : 0 ≤ 1 / 2 - (2 + 3 * alpha) * eps := by
    have hId : (3 - 12 * eps) * (1 / 2 - (2 + 3 * alpha) * eps) =
        (3 / 2 : ℝ) * (1 - 2 * eps) * (1 - 8 * eps) -
        3 * eps * (alpha * (3 - 12 * eps) - 1) := by ring
    rw [hCurveMul, sub_self, mul_zero, sub_zero] at hId
    nlinarith only [hId, hDenPos, hepsLo, hepsHi]
  have hSumRaw :
      1 / 2 + (2 + 3 * alpha) * eps - (1 / 2 + eps) * w 3 ≤
      (1 + alpha) * eps * ((w pIdx - w i) + (w qIdx - w i)) := by
    nlinarith only [hPairId, hQLo, hCoeffQNonneg]
  have hOnePlusId : (3 - 12 * eps) * ((1 + alpha) * eps) = 4 * eps * (1 - 3 * eps) := by
    calc (3 - 12 * eps) * ((1 + alpha) * eps)
        = (3 - 12 * eps + alpha * (3 - 12 * eps)) * eps := by ring
      _ = (3 - 12 * eps + 1) * eps := by rw [hCurveMul]
      _ = 4 * eps * (1 - 3 * eps) := by ring
  have hRhsId : (3 - 12 * eps) * (1 / 2 + (2 + 3 * alpha) * eps - (1 / 2 + eps) * w 3) =
      (3 / 2 : ℝ) * (1 + 2 * eps - 16 * eps ^ 2) * (1 - w 3) +
      6 * eps * (1 - 2 * eps) * w 3 +
      3 * eps * (alpha * (3 - 12 * eps) - 1) := by ring
  rw [hCurveMul, sub_self, mul_zero, add_zero] at hRhsId
  have hScaledSum :
      (3 / 2 : ℝ) * (1 + 2 * eps - 16 * eps ^ 2) * (1 - w 3) +
      6 * eps * (1 - 2 * eps) * w 3 ≤
      4 * eps * (1 - 3 * eps) * ((w pIdx - w i) + (w qIdx - w i)) := by
    have hMul := mul_le_mul_of_nonneg_left hSumRaw (le_of_lt hDenPos)
    have hAssoc : (3 - 12 * eps) * ((1 + alpha) * eps * ((w pIdx - w i) + (w qIdx - w i))) =
        ((3 - 12 * eps) * ((1 + alpha) * eps)) * ((w pIdx - w i) + (w qIdx - w i)) := by ring
    rw [hAssoc, hOnePlusId] at hMul
    linarith only [hMul, hRhsId]
  have hOneMinusTerm :
      4 * eps * (1 - 3 * eps) * ((24 / 5 : ℝ) * (1 - w 3)) ≤
      (3 / 2 : ℝ) * (1 + 2 * eps - 16 * eps ^ 2) * (1 - w 3) := by
    have hFac : 0 ≤ ((3 / 2 : ℝ) * (1 + 2 * eps - 16 * eps ^ 2) -
        4 * eps * (1 - 3 * eps) * (24 / 5 : ℝ)) := by
      have hFact : (3 / 2 : ℝ) * (1 + 2 * eps - 16 * eps ^ 2) -
          4 * eps * (1 - 3 * eps) * (24 / 5 : ℝ) =
          (3 / 10 : ℝ) * (1 - 8 * eps) * (5 - 14 * eps) := by ring
      nlinarith only [hFact, hepsLo, hepsHi]
    exact le_of_sub_nonneg (by
      calc (3 / 2 : ℝ) * (1 + 2 * eps - 16 * eps ^ 2) * (1 - w 3) -
          4 * eps * (1 - 3 * eps) * ((24 / 5 : ℝ) * (1 - w 3))
          = ((3 / 2 : ℝ) * (1 + 2 * eps - 16 * eps ^ 2) -
              4 * eps * (1 - 3 * eps) * (24 / 5 : ℝ)) * (1 - w 3) := by ring
        _ ≥ 0 := mul_nonneg hFac (by linarith only [hP]))
  have hPGe : (8 / 15 : ℝ) ≤ w 3 := by
    have hSumUpper : (w pIdx - w i) + (w qIdx - w i) ≤ 2 / (1 / 2 + eps) := by
      have hTwoDiv : 1 / (1 / 2 + eps) + 1 / (1 / 2 + eps) = 2 / (1 / 2 + eps) := by ring
      linarith only [hXLe, hYLe, hTwoDiv]
    have hCombUpper :
        4 * eps * (1 - 3 * eps) * ((w pIdx - w i) + (w qIdx - w i)) * (1 / 2 + eps) ≤
        8 * eps * (1 - 3 * eps) := by
      have hFacPos : 0 ≤ 4 * eps * (1 - 3 * eps) := by nlinarith only [hepsLo, hepsHi]
      have hStep := mul_le_mul_of_nonneg_left hSumUpper hFacPos
      have hStepTwo := mul_le_mul_of_nonneg_right hStep (show 0 ≤ 1 / 2 + eps by linarith only [hepsLo])
      have hSimp : 4 * eps * (1 - 3 * eps) * (2 / (1 / 2 + eps)) * (1 / 2 + eps) =
          8 * eps * (1 - 3 * eps) := by
        have hNe : (1 / 2 + eps : ℝ) ≠ 0 := by linarith only [hepsLo]
        field_simp [hNe]; ring
      linarith only [hStepTwo, hSimp]
    have hCombLower := mul_le_mul_of_nonneg_right hScaledSum
      (show 0 ≤ 1 / 2 + eps by linarith only [hepsLo])
    have hDiffP :
        0 ≤ ((3 / 4 : ℝ) * (1 + 2 * eps) ^ 2 * (1 - 4 * eps)) * (w 3 - (8 / 15 : ℝ)) := by
      have hId :
          8 * eps * (1 - 3 * eps) -
          (((3 / 2 : ℝ) * (1 + 2 * eps - 16 * eps ^ 2) * (1 - w 3) +
            6 * eps * (1 - 2 * eps) * w 3) * (1 / 2 + eps)) =
          ((3 / 4 : ℝ) * (1 + 2 * eps) ^ 2 * (1 - 4 * eps)) * (w 3 - (8 / 15 : ℝ)) -
          (1 / 20 : ℝ) * (1 - 8 * eps) * (7 - 44 * eps + 44 * eps ^ 2) := by ring
      have hQuadPos : 0 ≤ (1 / 20 : ℝ) * (1 - 8 * eps) * (7 - 44 * eps + 44 * eps ^ 2) := by
        nlinarith only [hepsLo, hepsHi]
      linarith only [hCombLower, hCombUpper, hId, hQuadPos]
    have hLeadPos : 0 < (3 / 4 : ℝ) * (1 + 2 * eps) ^ 2 * (1 - 4 * eps) := by
      have hSqPos : 0 < (1 + 2 * eps) ^ 2 := sq_pos_of_pos (by linarith only [hepsLo])
      nlinarith only [hSqPos, hepsHi]
    nlinarith only [hDiffP, hLeadPos]
  have hPTerm :
      4 * eps * (1 - 3 * eps) * ((1798 / 1000 : ℝ) * w 3) ≤
      6 * eps * (1 - 2 * eps) * w 3 := by
    have hFac : 0 ≤ 6 * eps * (1 - 2 * eps) - 4 * eps * (1 - 3 * eps) * (1798 / 1000 : ℝ) := by
      nlinarith only [hepsLo, hepsHi]
    have hWPos : 0 ≤ w 3 := by linarith only [hPGe]
    nlinarith only [hFac, hWPos]
  have hSumClean :
      (24 / 5 : ℝ) - (1501 / 500 : ℝ) * w 3 ≤ (w pIdx - w i) + (w qIdx - w i) := by
    have hFacPos : 0 < 4 * eps * (1 - 3 * eps) := by nlinarith only [hepsLo, hepsHi]
    have hCombined :
        4 * eps * (1 - 3 * eps) * ((24 / 5 : ℝ) - (1501 / 500 : ℝ) * w 3) ≤
        4 * eps * (1 - 3 * eps) * ((w pIdx - w i) + (w qIdx - w i)) := by
      have hLin : (24 / 5 : ℝ) * (1 - w 3) + (1798 / 1000 : ℝ) * w 3 =
          (24 / 5 : ℝ) - (1501 / 500 : ℝ) * w 3 := by ring
      nlinarith only [hScaledSum, hOneMinusTerm, hPTerm, hLin]
    exact le_of_mul_le_mul_left hCombined hFacPos
  exact ⟨hPGe, hP,
    by linarith only [hSumClean, hP, hYNumLe], hXNumLe,
    by linarith only [hSumClean, hP, hXNumLe], hYNumLe,
    hSumClean⟩

private lemma critical_diagFace_det_decomp {wZero wOne wTwo uDF : Fin 4 → ℝ}
    (hRay : uDF 1 = uDF 0 ∧ uDF 2 = uDF 0) :
    (let idDF : Fin 4 → ℝ := fun k => (![(1 : ℝ), 1, 1, 0] : Fin 4 → ℝ) k * uDF 0;
    (Matrix.of ![wZero, wOne, uDF, stdBasis 2]).det =
      (Matrix.of ![wZero, wOne, idDF, stdBasis 2]).det +
      uDF 3 * (Matrix.of ![wZero, wOne, stdBasis 3, stdBasis 2]).det ∧
    (Matrix.of ![wOne, wTwo, uDF, stdBasis 0]).det =
      (Matrix.of ![wOne, wTwo, idDF, stdBasis 0]).det +
      uDF 3 * (Matrix.of ![wOne, wTwo, stdBasis 3, stdBasis 0]).det ∧
    (Matrix.of ![wTwo, wZero, uDF, stdBasis 1]).det =
      (Matrix.of ![wTwo, wZero, idDF, stdBasis 1]).det +
      uDF 3 * (Matrix.of ![wTwo, wZero, stdBasis 3, stdBasis 1]).det ∧
    (Matrix.of ![wZero, wOne, wTwo, uDF]).det =
      (Matrix.of ![wZero, wOne, wTwo, idDF]).det +
      uDF 3 * (Matrix.of ![wZero, wOne, wTwo, stdBasis 3]).det) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    { simp only [apex_det_four_rows_eq, apexDetThreeCols, stdBasis, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hRay.1, hRay.2]
      norm_num
      try ring }

private lemma multilinear_critical_arc_pos {pA pB pC : ℝ}
    (hALo : (17 / 25 : ℝ) ≤ pA) (hAHi : pA ≤ 1)
    (hBLo : (8 / 15 : ℝ) ≤ pB) (hBHi : pB ≤ 1)
    (hCLo : (8 / 15 : ℝ) ≤ pC) (hCHi : pC ≤ 1) :
    (1008 / 1000 : ℝ) * (pA + pB + pC) <
      (569 / 1000 : ℝ) *
        (pB * pC * ((24 / 5 : ℝ) - (1501 / 500 : ℝ) * pA) +
         pC * pA * ((24 / 5 : ℝ) - (1501 / 500 : ℝ) * pB) +
         pA * pB * ((24 / 5 : ℝ) - (1501 / 500 : ℝ) * pC)) := by
  let lA : ℝ := (pA - 17 / 25) / (8 / 25)
  let rA : ℝ := (1 - pA) / (8 / 25)
  let lB : ℝ := (pB - 8 / 15) / (7 / 15)
  let rB : ℝ := (1 - pB) / (7 / 15)
  let lC : ℝ := (pC - 8 / 15) / (7 / 15)
  let rC : ℝ := (1 - pC) / (7 / 15)
  have hId : (569 / 1000 : ℝ) *
        (pB * pC * ((24 / 5 : ℝ) - (1501 / 500 : ℝ) * pA) +
         pC * pA * ((24 / 5 : ℝ) - (1501 / 500 : ℝ) * pB) +
         pA * pB * ((24 / 5 : ℝ) - (1501 / 500 : ℝ) * pC)) -
        (1008 / 1000 : ℝ) * (pA + pB + pC) =
      (59468 / 9765625 : ℝ) * (rA * rB * rC) +
      (1678727 / 7812500 : ℝ) * (rA * rB * lC) +
      (1678727 / 7812500 : ℝ) * (rA * lB * rC) +
      (3244881 / 12500000 : ℝ) * (rA * lB * lC) +
      (175012 / 1171875 : ℝ) * (lA * rB * rC) +
      (111831 / 312500 : ℝ) * (lA * rB * lC) +
      (111831 / 312500 : ℝ) * (lA * lB * rC) +
      (22593 / 500000 : ℝ) * (lA * lB * lC) := by
    dsimp [lA, rA, lB, rB, lC, rC]; ring
  have hSumOne : rA * rB * rC + rA * rB * lC + rA * lB * rC + rA * lB * lC +
      lA * rB * rC + lA * rB * lC + lA * lB * rC + lA * lB * lC = 1 := by
    dsimp [lA, rA, lB, rB, lC, rC]; ring
  have hlA : 0 ≤ lA := div_nonneg (by linarith only [hALo]) (by norm_num)
  have hrA : 0 ≤ rA := div_nonneg (by linarith only [hAHi]) (by norm_num)
  have hlB : 0 ≤ lB := div_nonneg (by linarith only [hBLo]) (by norm_num)
  have hrB : 0 ≤ rB := div_nonneg (by linarith only [hBHi]) (by norm_num)
  have hlC : 0 ≤ lC := div_nonneg (by linarith only [hCLo]) (by norm_num)
  have hrC : 0 ≤ rC := div_nonneg (by linarith only [hCHi]) (by norm_num)
  have hPRRR : 0 ≤ rA * rB * rC := mul_nonneg (mul_nonneg hrA hrB) hrC
  have hPRRL : 0 ≤ rA * rB * lC := mul_nonneg (mul_nonneg hrA hrB) hlC
  have hPRLR : 0 ≤ rA * lB * rC := mul_nonneg (mul_nonneg hrA hlB) hrC
  have hPRLL : 0 ≤ rA * lB * lC := mul_nonneg (mul_nonneg hrA hlB) hlC
  have hPLRR : 0 ≤ lA * rB * rC := mul_nonneg (mul_nonneg hlA hrB) hrC
  have hPLRL : 0 ≤ lA * rB * lC := mul_nonneg (mul_nonneg hlA hrB) hlC
  have hPLLR : 0 ≤ lA * lB * rC := mul_nonneg (mul_nonneg hlA hlB) hrC
  have hPLLL : 0 ≤ lA * lB * lC := mul_nonneg (mul_nonneg hlA hlB) hlC
  linarith only [hId, hSumOne, hPRRR, hPRRL, hPRLR, hPRLL, hPLRR, hPLRL, hPLLR, hPLLL]

/-- **Analytic Polar Refutation Along the Critical `diagFace` Boundary Arc (`255 / 2048 ≤ eps ≤ 1 / 8`)**:
Refutes `HasSubcaseTwoBPolarCertificate c` (without `S_4` permutations) along the entire continuous
critical lower curve `alpha = 1 / (3 - 12 * eps)` for `255 / 2048 ≤ eps ≤ 1 / 8`. -/
theorem not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_critical_diagFace_curve
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsLo : (255 / 2048 : ℝ) ≤ eps) (hepsHi : eps ≤ (1 / 8 : ℝ))
    (hCurve : alpha = 1 / (3 - 12 * eps)) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  rintro ⟨_, _, _, PointPool, PolarPool, hCube, hChords, hPolar, hMaxDet, hBasis,
    hPairs, hBlocks⟩
  obtain ⟨uDF, huDFMem, yMin, hyMinMem, hSupDF, hDirDF, hWidDF⟩ :=
    hBlocks 0 diagFaceSourceZeroBoxIndex
  have huDFAbs : ∀ r : Fin 4, |uDF r| ≤ 1 := polar_coord_abs_le_one hChords hPolar huDFMem
  obtain ⟨huDFLo, hOEq, hTwEq, hThreeAbs⟩ := critical_diagFace_curve_rigid_ray hc
    hepsLo hepsHi hCurve hCube hChords huDFAbs hyMinMem hSupDF hDirDF hWidDF
  obtain ⟨wZero, hwZeroMem, hwZeroEq⟩ := hPairs 3 0 (by decide)
  obtain ⟨wOne, hwOneMem, hwOneEq⟩ := hPairs 3 1 (by decide)
  obtain ⟨wTwo, hwTwoMem, hwTwoEq⟩ := hPairs 3 2 (by decide)
  obtain ⟨hpZLo, hpZHi, hXZLo, hXZHi, hYZLo, hYZHi, hSumZ⟩ :=
    critical_diagFace_curve_hub_bounds hc hepsLo hepsHi hCurve hChords hPolar
      (i := 0) (pIdx := 1) (qIdx := 2) (Or.inl ⟨rfl, rfl, rfl⟩) hwZeroMem hwZeroEq
  obtain ⟨hpOLo, hpOHi, hXOLo, hXOHi, hYOLo, hYOHi, hSumO⟩ :=
    critical_diagFace_curve_hub_bounds hc hepsLo hepsHi hCurve hChords hPolar
      (i := 1) (pIdx := 2) (qIdx := 0) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) hwOneMem hwOneEq
  obtain ⟨hpTwLo, hpTwHi, hXTwLo, hXTwHi, hYTwLo, hYTwHi, hSumTw⟩ :=
    critical_diagFace_curve_hub_bounds hc hepsLo hepsHi hCurve hChords hPolar
      (i := 2) (pIdx := 0) (qIdx := 1) (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) hwTwoMem hwTwoEq
  obtain ⟨hDecZO, hDecOTw, hDecTwZ, hDecFour⟩ :=
    critical_diagFace_det_decomp (wZero := wZero) (wOne := wOne) (wTwo := wTwo) ⟨hOEq, hTwEq⟩
  obtain ⟨hIdZO, hIdOTw, hIdTwZ, hIdFour⟩ :=
    apex_ideal_det_identities (wZero := wZero) (wOne := wOne) (wTwo := wTwo) (uLead := uDF 0)
  have hTailErr : ∀ {rA rB rC rD : Fin 4 → ℝ},
      rA ∈ PolarPool → rB ∈ PolarPool → rC ∈ PolarPool → rD ∈ PolarPool →
      |uDF 3 * (Matrix.of ![rA, rB, rC, rD]).det| ≤ (8 / 1000 : ℝ) := by
    intro rA rB rC rD hA hB hC hD
    have hDetLe := hMaxDet ![rA, rB, rC, rD] fun idx =>
      match idx with
      | ⟨0, _⟩ => hA | ⟨1, _⟩ => hB | ⟨2, _⟩ => hC | ⟨3, _⟩ => hD
    rw [abs_mul]
    calc |uDF 3| * |(Matrix.of ![rA, rB, rC, rD]).det|
        ≤ (8 / 1000 : ℝ) * 1 := mul_le_mul hThreeAbs hDetLe (abs_nonneg _) (by norm_num)
      _ = (8 / 1000 : ℝ) := mul_one _
  have hBasisZero := hBasis 0
  have hBasisOne := hBasis 1
  have hBasisTwo := hBasis 2
  have hBasisThree := hBasis 3
  have hDetZOBound :
      uDF 0 * (wOne 3 * (wZero 1 - wZero 0) + wZero 3 * (wOne 0 - wOne 1)) ≤ (1008 / 1000 : ℝ) := by
    have hRaw := (abs_le.mp (hMaxDet ![wZero, wOne, uDF, stdBasis 2] fun idx =>
      match idx with
      | ⟨0, _⟩ => hwZeroMem | ⟨1, _⟩ => hwOneMem | ⟨2, _⟩ => huDFMem | ⟨3, _⟩ => hBasisTwo)).1
    have hErr := (abs_le.mp (hTailErr hwZeroMem hwOneMem hBasisThree hBasisTwo)).2
    linarith only [hRaw, hDecZO, hIdZO, hErr]
  have hDetOTwBound :
      uDF 0 * (wTwo 3 * (wOne 2 - wOne 1) + wOne 3 * (wTwo 1 - wTwo 2)) ≤ (1008 / 1000 : ℝ) := by
    have hRaw := (abs_le.mp (hMaxDet ![wOne, wTwo, uDF, stdBasis 0] fun idx =>
      match idx with
      | ⟨0, _⟩ => hwOneMem | ⟨1, _⟩ => hwTwoMem | ⟨2, _⟩ => huDFMem | ⟨3, _⟩ => hBasisZero)).1
    have hErr := (abs_le.mp (hTailErr hwOneMem hwTwoMem hBasisThree hBasisZero)).2
    linarith only [hRaw, hDecOTw, hIdOTw, hErr]
  have hDetTwZBound :
      uDF 0 * (wZero 3 * (wTwo 0 - wTwo 2) + wTwo 3 * (wZero 2 - wZero 0)) ≤ (1008 / 1000 : ℝ) := by
    have hRaw := (abs_le.mp (hMaxDet ![wTwo, wZero, uDF, stdBasis 1] fun idx =>
      match idx with
      | ⟨0, _⟩ => hwTwoMem | ⟨1, _⟩ => hwZeroMem | ⟨2, _⟩ => huDFMem | ⟨3, _⟩ => hBasisOne)).1
    have hErr := (abs_le.mp (hTailErr hwTwoMem hwZeroMem hBasisThree hBasisOne)).2
    linarith only [hRaw, hDecTwZ, hIdTwZ, hErr]
  have hDetFourBound :
      uDF 0 * (wZero 3 * ((wOne 2 - wOne 1) * (wTwo 0 - wTwo 2) -
          (wOne 2 - wOne 1) * (wTwo 1 - wTwo 2) + (wOne 0 - wOne 1) * (wTwo 1 - wTwo 2)) +
        wOne 3 * ((wTwo 0 - wTwo 2) * (wZero 1 - wZero 0) -
          (wTwo 0 - wTwo 2) * (wZero 2 - wZero 0) + (wTwo 1 - wTwo 2) * (wZero 2 - wZero 0)) +
        wTwo 3 * ((wZero 1 - wZero 0) * (wOne 2 - wOne 1) -
          (wZero 1 - wZero 0) * (wOne 0 - wOne 1) + (wZero 2 - wZero 0) * (wOne 0 - wOne 1))) ≤
        (1008 / 1000 : ℝ) := by
    have hRaw := (abs_le.mp (hMaxDet ![wZero, wOne, wTwo, uDF] fun idx =>
      match idx with
      | ⟨0, _⟩ => hwZeroMem | ⟨1, _⟩ => hwOneMem | ⟨2, _⟩ => hwTwoMem | ⟨3, _⟩ => huDFMem)).1
    have hErr := (abs_le.mp (hTailErr hwZeroMem hwOneMem hwTwoMem hBasisThree)).2
    linarith only [hRaw, hDecFour, hIdFour, hErr]
  by_cases hAllSmall :
      wZero 3 ≤ (17 / 25 : ℝ) ∧ wOne 3 ≤ (17 / 25 : ℝ) ∧ wTwo 3 ≤ (17 / 25 : ℝ)
  · obtain ⟨hZS, hOS, hTwS⟩ := hAllSmall
    have hQZero := quad_factor_common_ge
      (a := wOne 2 - wOne 1) (b := wTwo 0 - wTwo 2)
      (c := wOne 0 - wOne 1) (d := wTwo 1 - wTwo 2)
      (by linarith only [hSumO, hOS, hYOHi]) (by linarith only [hXOHi])
      (by linarith only [hSumTw, hTwS, hYTwHi]) (by linarith only [hSumO, hOS, hXOHi])
      (by linarith only [hSumTw, hTwS, hXTwHi]) (by linarith only [hYTwHi])
    have hQOne := quad_factor_common_ge
      (a := wTwo 0 - wTwo 2) (b := wZero 1 - wZero 0)
      (c := wTwo 1 - wTwo 2) (d := wZero 2 - wZero 0)
      (by linarith only [hSumTw, hTwS, hYTwHi]) (by linarith only [hXTwHi])
      (by linarith only [hSumZ, hZS, hYZHi]) (by linarith only [hSumTw, hTwS, hXTwHi])
      (by linarith only [hSumZ, hZS, hXZHi]) (by linarith only [hYZHi])
    have hQTwo := quad_factor_common_ge
      (a := wZero 1 - wZero 0) (b := wOne 2 - wOne 1)
      (c := wZero 2 - wZero 0) (d := wOne 0 - wOne 1)
      (by linarith only [hSumZ, hZS, hYZHi]) (by linarith only [hXZHi])
      (by linarith only [hSumO, hOS, hYOHi]) (by linarith only [hSumZ, hZS, hXZHi])
      (by linarith only [hSumO, hOS, hXOHi]) (by linarith only [hYOHi])
    have hMZero := mul_le_mul_of_nonneg_left hQZero (by linarith only [hpZLo])
    have hMOne := mul_le_mul_of_nonneg_left hQOne (by linarith only [hpOLo])
    have hMTwo := mul_le_mul_of_nonneg_left hQTwo (by linarith only [hpTwLo])
    nlinarith only [huDFLo, hpZLo, hpOLo, hpTwLo, hMZero, hMOne, hMTwo, hDetFourBound]
  · have hDZO : (569 / 1000 : ℝ) *
        (wOne 3 * (wZero 1 - wZero 0) + wZero 3 * (wOne 0 - wOne 1)) ≤ (1008 / 1000 : ℝ) := by
      have hNonneg : 0 ≤ wOne 3 * (wZero 1 - wZero 0) + wZero 3 * (wOne 0 - wOne 1) :=
        add_nonneg (mul_nonneg (by linarith only [hpOLo]) (by linarith only [hXZLo]))
          (mul_nonneg (by linarith only [hpZLo]) (by linarith only [hYOLo]))
      exact le_trans (mul_le_mul_of_nonneg_right huDFLo hNonneg) hDetZOBound
    have hDOTw : (569 / 1000 : ℝ) *
        (wTwo 3 * (wOne 2 - wOne 1) + wOne 3 * (wTwo 1 - wTwo 2)) ≤ (1008 / 1000 : ℝ) := by
      have hNonneg : 0 ≤ wTwo 3 * (wOne 2 - wOne 1) + wOne 3 * (wTwo 1 - wTwo 2) :=
        add_nonneg (mul_nonneg (by linarith only [hpTwLo]) (by linarith only [hXOLo]))
          (mul_nonneg (by linarith only [hpOLo]) (by linarith only [hYTwLo]))
      exact le_trans (mul_le_mul_of_nonneg_right huDFLo hNonneg) hDetOTwBound
    have hDTwZ : (569 / 1000 : ℝ) *
        (wZero 3 * (wTwo 0 - wTwo 2) + wTwo 3 * (wZero 2 - wZero 0)) ≤ (1008 / 1000 : ℝ) := by
      have hNonneg : 0 ≤ wZero 3 * (wTwo 0 - wTwo 2) + wTwo 3 * (wZero 2 - wZero 0) :=
        add_nonneg (mul_nonneg (by linarith only [hpZLo]) (by linarith only [hXTwLo]))
          (mul_nonneg (by linarith only [hpTwLo]) (by linarith only [hYZLo]))
      exact le_trans (mul_le_mul_of_nonneg_right huDFLo hNonneg) hDetTwZBound
    have hWeightedLe :
        (569 / 1000 : ℝ) *
          (wOne 3 * wTwo 3 * ((24 / 5 : ℝ) - (1501 / 500 : ℝ) * wZero 3) +
           wTwo 3 * wZero 3 * ((24 / 5 : ℝ) - (1501 / 500 : ℝ) * wOne 3) +
           wZero 3 * wOne 3 * ((24 / 5 : ℝ) - (1501 / 500 : ℝ) * wTwo 3)) ≤
          (1008 / 1000 : ℝ) * (wZero 3 + wOne 3 + wTwo 3) := by
      have hWFirst := mul_le_mul_of_nonneg_left hDZO (by linarith only [hpTwLo])
      have hWSecond := mul_le_mul_of_nonneg_left hDOTw (by linarith only [hpZLo])
      have hWThird := mul_le_mul_of_nonneg_left hDTwZ (by linarith only [hpOLo])
      have hProdZO : 0 ≤ wZero 3 * wOne 3 :=
        mul_nonneg (by linarith only [hpZLo]) (by linarith only [hpOLo])
      have hProdOTw : 0 ≤ wOne 3 * wTwo 3 :=
        mul_nonneg (by linarith only [hpOLo]) (by linarith only [hpTwLo])
      have hProdTwZ : 0 ≤ wTwo 3 * wZero 3 :=
        mul_nonneg (by linarith only [hpTwLo]) (by linarith only [hpZLo])
      have hSZ := mul_le_mul_of_nonneg_left hSumZ hProdOTw
      have hSO := mul_le_mul_of_nonneg_left hSumO hProdTwZ
      have hSTw := mul_le_mul_of_nonneg_left hSumTw hProdZO
      linarith only [hWFirst, hWSecond, hWThird, hSZ, hSO, hSTw]
    have hWeightedGt :
        (1008 / 1000 : ℝ) * (wZero 3 + wOne 3 + wTwo 3) <
          (569 / 1000 : ℝ) *
            (wOne 3 * wTwo 3 * ((24 / 5 : ℝ) - (1501 / 500 : ℝ) * wZero 3) +
             wTwo 3 * wZero 3 * ((24 / 5 : ℝ) - (1501 / 500 : ℝ) * wOne 3) +
             wZero 3 * wOne 3 * ((24 / 5 : ℝ) - (1501 / 500 : ℝ) * wTwo 3)) := by
      by_cases hZGe : (17 / 25 : ℝ) ≤ wZero 3
      · exact multilinear_critical_arc_pos hZGe hpZHi hpOLo hpOHi hpTwLo hpTwHi
      · by_cases hOGe : (17 / 25 : ℝ) ≤ wOne 3
        · have hCyc := multilinear_critical_arc_pos hOGe hpOHi hpTwLo hpTwHi hpZLo hpZHi
          linarith only [hCyc]
        · have hTwGe : (17 / 25 : ℝ) ≤ wTwo 3 := by
            by_contra hTwNot
            exact hAllSmall ⟨le_of_lt (not_le.mp hZGe), le_of_lt (not_le.mp hOGe),
              le_of_lt (not_le.mp hTwNot)⟩
          have hCyc := multilinear_critical_arc_pos hTwGe hpTwHi hpZLo hpZHi hpOLo hpOHi
          linarith only [hCyc]
    linarith only [hWeightedLe, hWeightedGt]

/-- Unconditional `H_4 ≤ 91` along the critical `diagFace` boundary arc
`255 / 2048 ≤ eps ≤ 1 / 8`, `alpha = 1 / (3 - 12 * eps)`. -/
theorem coveredBySmallerHomothets_ninety_one_of_threeVsOne_critical_diagFace_curve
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
    (hepsLo : (255 / 2048 : ℝ) ≤ eps) (hepsHi : eps ≤ (1 / 8 : ℝ))
    (hCurve : alpha = 1 / (3 - 12 * eps)) :
    CoveredBySmallerHomothets K 91 :=
  coveredBySmallerHomothets_ninety_one_of_not_symmetricGroupPolarCertificate
    hcomp hconv hint hcube hMaxDet ha hLower hcMem hc.1 hcRel hcUniq hεPos hεCone
    (fun hSym => not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_critical_diagFace_curve
      hc hepsLo hepsHi hCurve
      (hasSubcaseTwoBPolarCertificate_of_symmetricGroup hSym))

/-! ## Section 2: Two-Variable `(dP, dQ)` Pinching, Coupled Hub-Sum Cofactor, and Staircase Closures -/

private lemma coupled_val_eq_posPart_sub_negPart (x : ℝ) : x = max x 0 - max (-x) 0 := by
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx, max_eq_right (by linarith only [hx])]; ring
  · rw [max_eq_right hx, max_eq_left (by linarith only [hx])]; ring

private lemma coupled_twoByTwo_minor_abs_le_one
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
  · have h := hDet 2 3; rw [apex_det_four_rows_eq] at h
    dsimp [apexDetThreeCols, stdBasis] at h; norm_num at h; exact h
  · have h := hDet 1 3; rw [apex_det_four_rows_eq] at h
    dsimp [apexDetThreeCols, stdBasis] at h; norm_num at h
    rw [show u 0 * v 2 - u 2 * v 0 = -(u 2 * v 0 - u 0 * v 2) by ring, abs_neg]; exact h
  · have h := hDet 1 2; rw [apex_det_four_rows_eq] at h
    dsimp [apexDetThreeCols, stdBasis] at h; norm_num at h; exact h
  · have h := hDet 2 3; rw [apex_det_four_rows_eq] at h
    dsimp [apexDetThreeCols, stdBasis] at h; norm_num at h
    rw [show u 1 * v 0 - u 0 * v 1 = -(u 0 * v 1 - u 1 * v 0) by ring, abs_neg]; exact h
  · exact False.elim (hpq rfl)
  · have h := hDet 0 3; rw [apex_det_four_rows_eq] at h
    dsimp [apexDetThreeCols, stdBasis] at h; norm_num at h; exact h
  · have h := hDet 0 2; rw [apex_det_four_rows_eq] at h
    dsimp [apexDetThreeCols, stdBasis] at h; norm_num at h
    rw [show u 1 * v 3 - u 3 * v 1 = -(u 3 * v 1 - u 1 * v 3) by ring, abs_neg]; exact h
  · have h := hDet 1 3; rw [apex_det_four_rows_eq] at h
    dsimp [apexDetThreeCols, stdBasis] at h; norm_num at h; exact h
  · have h := hDet 0 3; rw [apex_det_four_rows_eq] at h
    dsimp [apexDetThreeCols, stdBasis] at h; norm_num at h
    rw [show u 2 * v 1 - u 1 * v 2 = -(u 1 * v 2 - u 2 * v 1) by ring, abs_neg]; exact h
  · exact False.elim (hpq rfl)
  · have h := hDet 0 1; rw [apex_det_four_rows_eq] at h
    dsimp [apexDetThreeCols, stdBasis] at h; norm_num at h; exact h
  · have h := hDet 1 2; rw [apex_det_four_rows_eq] at h
    dsimp [apexDetThreeCols, stdBasis] at h; norm_num at h
    rw [show u 3 * v 0 - u 0 * v 3 = -(u 0 * v 3 - u 3 * v 0) by ring, abs_neg]; exact h
  · have h := hDet 0 2; rw [apex_det_four_rows_eq] at h
    dsimp [apexDetThreeCols, stdBasis] at h; norm_num at h; exact h
  · have h := hDet 0 1; rw [apex_det_four_rows_eq] at h
    dsimp [apexDetThreeCols, stdBasis] at h; norm_num at h
    rw [show u 3 * v 2 - u 2 * v 3 = -(u 2 * v 3 - u 3 * v 2) by ring, abs_neg]; exact h
  · exact False.elim (hpq rfl)

private lemma coupled_hub_offDiag_sum_le_two_mul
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

/-- Coupled lower bound on the off-diagonal hub sum `∑_{k ∈ {0, 1, 2} \ {i}} w k` in terms of `1 - w 3`:
for `0 < eps ≤ 1 / 4` and `0 ≤ aLo ≤ alpha ≤ 1`,
`(1 - w 3) - (1 - aLo) / (1 + aLo) ≤ ∑_{k ∈ {0, 1, 2} \ {i}} w k`. -/
private lemma threeVsOne_hub_coupled_sum_lower
    {PointPool PolarPool : Set (Fin 4 → ℝ)} {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha aLo : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps) (hepsQuarter : eps ≤ (1 / 4 : ℝ))
    (haLoNonneg : 0 ≤ aLo) (halphaLo : aLo ≤ alpha) (halphaOne : alpha ≤ 1)
    (hChords : ∀ r : Fin 4, c r ∈ PointPool ∧ c r - stdBasis r ∈ PointPool)
    (hPolar : ∀ v ∈ PolarPool, ∀ x ∈ PointPool, ∀ y ∈ PointPool,
      |∑ r : Fin 4, v r * (x r - y r)| ≤ 1)
    {i : Fin 4} (hi : i ≠ 3) {w : Fin 4 → ℝ} (hwMem : w ∈ PolarPool)
    (hwEq : (∑ r : Fin 4, w r * (c 3 r - c i r)) = 1) :
    (1 - w 3) - (1 - aLo) / (1 + aLo) ≤
      ∑ k ∈ (Finset.univ.erase (3 : Fin 4)).erase i, w k := by
  have hwAbs : ∀ r : Fin 4, |w r| ≤ 1 := polar_coord_abs_le_one hChords hPolar hwMem
  have hwThreeHi : w 3 ≤ 1 := (abs_le.mp (hwAbs 3)).2
  have hwILo : -1 ≤ w i := (abs_le.mp (hwAbs i)).1
  have hDef := threeVsOne_hub_deficit_eq hc hi hwEq
  have hAlphaNonneg : 0 ≤ alpha := le_trans haLoNonneg halphaLo
  have hDiagNonneg : 0 ≤ (1 / 2 - alpha * eps) * (1 + w i) :=
    mul_nonneg (by nlinarith only [hepsPos, hepsQuarter, hAlphaNonneg, halphaOne])
      (by linarith only [hwILo])
  have hWeightGe : (1 + alpha) * eps * (1 - w 3) ≤ (1 / 2 + eps) * (1 - w 3) :=
    mul_le_mul_of_nonneg_right (by nlinarith only [hepsPos, hepsQuarter, hAlphaNonneg, halphaOne])
      (by linarith only [hwThreeHi])
  have hScaled : (1 + alpha) * eps * (1 - w 3) ≤
      (1 - alpha) * eps + (1 + alpha) * eps *
        ∑ k ∈ (Finset.univ.erase (3 : Fin 4)).erase i, w k := by
    linarith only [hDef, hDiagNonneg, hWeightGe]
  have hOnePlusPos : 0 < 1 + alpha := by linarith only [hAlphaNonneg]
  have hOnePlusLoPos : 0 < 1 + aLo := by linarith only [haLoNonneg]
  have hProdPos : 0 < (1 + alpha) * eps := mul_pos hOnePlusPos hepsPos
  have hRatioMono : (1 - alpha) / (1 + alpha) ≤ (1 - aLo) / (1 + aLo) := by
    rw [div_le_div_iff₀ hOnePlusPos hOnePlusLoPos]
    nlinarith only [halphaLo]
  have hSubScaled : (1 + alpha) * eps * ((1 - w 3) - (1 - alpha) / (1 + alpha)) ≤
      (1 + alpha) * eps * ∑ k ∈ (Finset.univ.erase (3 : Fin 4)).erase i, w k := by
    have hId : (1 + alpha) * eps * ((1 - w 3) - (1 - alpha) / (1 + alpha)) =
        (1 + alpha) * eps * (1 - w 3) - (1 - alpha) * eps := by
      field_simp [ne_of_gt hOnePlusPos]
    linarith only [hScaled, hId]
  have hRaw := le_of_mul_le_mul_left hSubScaled hProdPos
  linarith only [hRaw, hRatioMono]

private lemma coupled_cofactor_main_three_ge
    {pMin qMin oFin ratioLo pk pj pm qj qm x y : ℝ}
    (hpMinLo : 0 ≤ pMin) (hqMinLo : 0 ≤ qMin) (hqMinHi : qMin ≤ 1) (hoFinLo : 0 ≤ oFin)
    (hpkLo : pMin ≤ pk) (hpkHi : pk ≤ 1)
    (hpjLo : pMin ≤ pj) (hpjHi : pj ≤ 1)
    (hpmLo : pMin ≤ pm) (hpmHi : pm ≤ 1)
    (hqjLo : qMin ≤ qj) (hqjHi : qj ≤ 1)
    (hqmLo : qMin ≤ qm) (hqmHi : qm ≤ 1)
    (hxHi : x ≤ oFin) (hyHi : y ≤ oFin)
    (hSumLo : (1 - pk) - ratioLo ≤ x + y) :
    qMin ^ 2 - ratioLo - 2 * oFin * (1 - pMin * qMin) ≤
      pk * qj * qm + x * pj * qm + y * qj * pm := by
  have hId : (pk * qj * qm + x * pj * qm + y * qj * pm) -
      (qMin ^ 2 - ratioLo - 2 * oFin * (1 - pMin * qMin)) =
      (1 - pk) * (1 - qMin ^ 2) + pk * (qj * qm - qMin ^ 2) +
      ((x + y) - ((1 - pk) - ratioLo)) +
      oFin * ((pj * qm - pMin * qMin) + (qj * pm - pMin * qMin)) +
      (oFin - x) * (1 - pj * qm) + (oFin - y) * (1 - qj * pm) := by ring
  have hQMinSqLeOne : qMin ^ 2 ≤ 1 := by nlinarith only [hqMinLo, hqMinHi]
  have hQjQmLo : qMin ^ 2 ≤ qj * qm := by
    rw [sq]; exact mul_le_mul hqjLo hqmLo hqMinLo (le_trans hqMinLo hqjLo)
  have hPjQmLo : pMin * qMin ≤ pj * qm :=
    mul_le_mul hpjLo hqmLo hqMinLo (le_trans hpMinLo hpjLo)
  have hQjPmLo : pMin * qMin ≤ qj * pm := by
    rw [mul_comm pMin qMin]
    exact mul_le_mul hqjLo hpmLo hpMinLo (le_trans hqMinLo hqjLo)
  have hPjQmHi : pj * qm ≤ 1 := by nlinarith only [hpMinLo, hpjLo, hpjHi, hqMinLo, hqmLo, hqmHi]
  have hQjPmHi : qj * pm ≤ 1 := by nlinarith only [hqMinLo, hqjLo, hqjHi, hpMinLo, hpmLo, hpmHi]
  have hTFirst : 0 ≤ (1 - pk) * (1 - qMin ^ 2) :=
    mul_nonneg (by linarith only [hpkHi]) (by linarith only [hQMinSqLeOne])
  have hTSecond : 0 ≤ pk * (qj * qm - qMin ^ 2) :=
    mul_nonneg (le_trans hpMinLo hpkLo) (by linarith only [hQjQmLo])
  have hTThird : 0 ≤ (x + y) - ((1 - pk) - ratioLo) := by linarith only [hSumLo]
  have hTFourth : 0 ≤ oFin * ((pj * qm - pMin * qMin) + (qj * pm - pMin * qMin)) :=
    mul_nonneg hoFinLo (by linarith only [hPjQmLo, hQjPmLo])
  have hTFifth : 0 ≤ (oFin - x) * (1 - pj * qm) :=
    mul_nonneg (by linarith only [hxHi]) (by linarith only [hPjQmHi])
  have hTSixth : 0 ≤ (oFin - y) * (1 - qj * pm) :=
    mul_nonneg (by linarith only [hyHi]) (by linarith only [hQjPmHi])
  linarith only [hId, hTFirst, hTSecond, hTThird, hTFourth, hTFifth, hTSixth]

private lemma threeVsOne_twoVar_coupled_det_bounds
    {PolarPool : Set (Fin 4 → ℝ)}
    (hMaxDet : ∀ wTuple : Fin 4 → (Fin 4 → ℝ), (∀ r, wTuple r ∈ PolarPool) →
      |(Matrix.of wTuple).det| ≤ 1)
    (hBasis : ∀ k : Fin 4, stdBasis k ∈ PolarPool)
    {pMin qMin βNeg oFin ratioLo : ℝ}
    (hpMinLo : 0 ≤ pMin) (hqMinLo : 0 ≤ qMin) (hqMinHi : qMin ≤ 1)
    (hβNegLo : 0 ≤ βNeg) (hoFinLo : 0 ≤ oFin)
    {wZero wOne wTwo u : Fin 4 → ℝ}
    (hwZero : wZero ∈ PolarPool) (hwOne : wOne ∈ PolarPool)
    (hwTwo : wTwo ∈ PolarPool) (hu : u ∈ PolarPool)
    (huOne : 0 ≤ u 1) (huThree : 0 ≤ u 3)
    (hBZ : -1 ≤ wZero 0 ∧ wZero 0 ≤ -qMin ∧
      -βNeg ≤ wZero 1 ∧ wZero 1 ≤ oFin ∧
      -βNeg ≤ wZero 2 ∧ wZero 2 ≤ oFin ∧
      pMin ≤ wZero 3 ∧ wZero 3 ≤ 1)
    (hBO : -βNeg ≤ wOne 0 ∧ wOne 0 ≤ oFin ∧
      -1 ≤ wOne 1 ∧ wOne 1 ≤ -qMin ∧
      -βNeg ≤ wOne 2 ∧ wOne 2 ≤ oFin ∧
      pMin ≤ wOne 3 ∧ wOne 3 ≤ 1)
    (hBTw : -βNeg ≤ wTwo 0 ∧ wTwo 0 ≤ oFin ∧
      -βNeg ≤ wTwo 1 ∧ wTwo 1 ≤ oFin ∧
      -1 ≤ wTwo 2 ∧ wTwo 2 ≤ -qMin ∧
      pMin ≤ wTwo 3 ∧ wTwo 3 ≤ 1)
    (hSumZ : (1 - wZero 3) - ratioLo ≤ wZero 1 + wZero 2)
    (hSumO : (1 - wOne 3) - ratioLo ≤ wOne 0 + wOne 2)
    (hSumTw : (1 - wTwo 3) - ratioLo ≤ wTwo 0 + wTwo 1) :
    (0 ≤ u 0 → 0 ≤ u 2 →
      max (qMin ^ 2 - ratioLo - 2 * oFin * (1 - pMin * qMin) - 3 * (max βNeg oFin) ^ 2)
          (pMin * qMin ^ 2 - 2 * βNeg - 3 * (max βNeg oFin) ^ 2) * (u 0 + u 1 + u 2) +
        (qMin ^ 3 - 2 * (max βNeg oFin) ^ 3 - 3 * (max βNeg oFin) ^ 2) * u 3 ≤ 1) ∧
    (0 ≤ u 0 → u 2 ≤ 0 →
      (pMin * qMin - βNeg) * (u 0 + u 1) + (qMin ^ 2 - (max βNeg oFin) ^ 2) * u 3 ≤ 1) ∧
    (u 0 ≤ 0 → 0 ≤ u 2 →
      (pMin * qMin - βNeg) * (u 1 + u 2) + (qMin ^ 2 - (max βNeg oFin) ^ 2) * u 3 ≤ 1) := by
  let βMax : ℝ := max βNeg oFin
  have hβNegLe : βNeg ≤ βMax := le_max_left _ _
  have hβPosLe : oFin ≤ βMax := le_max_right _ _
  have hβMaxNonneg : 0 ≤ βMax := le_trans hβNegLo hβNegLe
  have hOffAbs : ∀ {x : ℝ}, -βNeg ≤ x → x ≤ oFin → |x| ≤ βMax := fun hxLo hxHi =>
    abs_le.mpr ⟨by linarith only [hxLo, hβNegLe], by linarith only [hxHi, hβPosLe]⟩
  have hDiagPAbs : ∀ {x : ℝ}, pMin ≤ x → x ≤ 1 → |x| ≤ 1 := fun hxLo hxHi =>
    abs_le.mpr ⟨by linarith only [hpMinLo, hxLo], hxHi⟩
  have hNegDiagQAbs : ∀ {x : ℝ}, -1 ≤ x → x ≤ -qMin → |x| ≤ 1 := fun hxLo hxHi =>
    abs_le.mpr ⟨hxLo, by linarith only [hqMinLo, hxHi]⟩
  have hProdSq : ∀ {x y : ℝ}, |x| ≤ βMax → |y| ≤ βMax → |x * y| ≤ βMax ^ 2 := by
    intro x y hx hy; rw [abs_mul, sq]; exact mul_le_mul hx hy (abs_nonneg _) hβMaxNonneg
  have hProdSqThree : ∀ {x y z : ℝ}, |x| ≤ βMax → |y| ≤ βMax → |z| ≤ 1 →
      |x * y * z| ≤ βMax ^ 2 := by
    intro x y z hx hy hz; rw [abs_mul]
    calc |x * y| * |z| ≤ βMax ^ 2 * 1 :=
          mul_le_mul (hProdSq hx hy) hz (abs_nonneg _) (sq_nonneg _)
      _ = βMax ^ 2 := mul_one _
  have hProdCube : ∀ {x y z : ℝ}, |x| ≤ βMax → |y| ≤ βMax → |z| ≤ βMax →
      |x * y * z| ≤ βMax ^ 3 := by
    intro x y z hx hy hz; rw [abs_mul]
    calc |x * y| * |z| ≤ βMax ^ 2 * βMax :=
          mul_le_mul (hProdSq hx hy) hz (abs_nonneg _) (sq_nonneg _)
      _ = βMax ^ 3 := by ring
  have hPQGe : ∀ (p qA qB : ℝ), pMin ≤ p → qMin ≤ qA → qMin ≤ qB →
      pMin * qMin ^ 2 ≤ p * qA * qB := by
    intro p qA qB hp hqA hqB
    have hqq : qMin ^ 2 ≤ qA * qB := by
      rw [sq]; exact mul_le_mul hqA hqB hqMinLo (le_trans hqMinLo hqA)
    calc pMin * qMin ^ 2 ≤ p * (qA * qB) :=
          mul_le_mul hp hqq (sq_nonneg _) (le_trans hpMinLo hp)
      _ = p * qA * qB := by ring
  have hQCubeGe : ∀ (x y z : ℝ), qMin ≤ x → qMin ≤ y → qMin ≤ z → qMin ^ 3 ≤ x * y * z := by
    intro x y z hx hy hz
    have hxy : qMin ^ 2 ≤ x * y := by rw [sq]; exact mul_le_mul hx hy hqMinLo (le_trans hqMinLo hx)
    calc qMin ^ 3 = qMin ^ 2 * qMin := by ring
      _ ≤ (x * y) * z := mul_le_mul hxy hz hqMinLo
          (mul_nonneg (le_trans hqMinLo hx) (le_trans hqMinLo hy))
      _ = x * y * z := by ring
  have hPQTwoGe : ∀ (p q : ℝ), pMin ≤ p → qMin ≤ q → pMin * qMin ≤ p * q :=
    fun p q hp hq => mul_le_mul hp hq hqMinLo (le_trans hpMinLo hp)
  have hQSqGe : ∀ (x y : ℝ), qMin ≤ x → qMin ≤ y → qMin ^ 2 ≤ x * y := by
    intro x y hx hy; rw [sq]; exact mul_le_mul hx hy hqMinLo (le_trans hqMinLo hx)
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
  have hAbsZZero := hNegDiagQAbs hBZ.1 hBZ.2.1
  have hAbsZOne := hOffAbs hBZ.2.2.1 hBZ.2.2.2.1
  have hAbsZTwo := hOffAbs hBZ.2.2.2.2.1 hBZ.2.2.2.2.2.1
  have hAbsZThree := hDiagPAbs hBZ.2.2.2.2.2.2.1 hBZ.2.2.2.2.2.2.2
  have hAbsOZero := hOffAbs hBO.1 hBO.2.1
  have hAbsOOne := hNegDiagQAbs hBO.2.2.1 hBO.2.2.2.1
  have hAbsOTwo := hOffAbs hBO.2.2.2.2.1 hBO.2.2.2.2.2.1
  have hAbsOThree := hDiagPAbs hBO.2.2.2.2.2.2.1 hBO.2.2.2.2.2.2.2
  have hAbsTwZero := hOffAbs hBTw.1 hBTw.2.1
  have hAbsTwOne := hOffAbs hBTw.2.2.1 hBTw.2.2.2.1
  have hAbsTwTwo := hNegDiagQAbs hBTw.2.2.2.2.1 hBTw.2.2.2.2.2.1
  have hAbsTwThree := hDiagPAbs hBTw.2.2.2.2.2.2.1 hBTw.2.2.2.2.2.2.2
  refine ⟨?_, ?_, ?_⟩
  · intro huZero huTwo
    have hDet := (abs_le.mp (hMaxDet ![wZero, wOne, wTwo, u] fun idx =>
      match idx with
      | ⟨0, _⟩ => hwZero | ⟨1, _⟩ => hwOne | ⟨2, _⟩ => hwTwo | ⟨3, _⟩ => hu)).1
    have hNegDet : -(Matrix.of ![wZero, wOne, wTwo, u]).det ≤ 1 := by linarith only [hDet]
    rw [apex_det_four_rows_eq] at hNegDet
    have hMainThreeZ :
        max (qMin ^ 2 - ratioLo - 2 * oFin * (1 - pMin * qMin))
            (pMin * qMin ^ 2 - 2 * βNeg) ≤
          wZero 3 * (-wOne 1) * (-wTwo 2) + wZero 1 * wOne 3 * (-wTwo 2) +
            wZero 2 * (-wOne 1) * wTwo 3 := by
      refine max_le ?_ ?_
      · exact coupled_cofactor_main_three_ge hpMinLo hqMinLo hqMinHi hoFinLo
          hBZ.2.2.2.2.2.2.1 hBZ.2.2.2.2.2.2.2
          hBO.2.2.2.2.2.2.1 hBO.2.2.2.2.2.2.2
          hBTw.2.2.2.2.2.2.1 hBTw.2.2.2.2.2.2.2
          (by linarith only [hBO.2.2.2.1]) (by linarith only [hBO.2.2.1])
          (by linarith only [hBTw.2.2.2.2.2.1]) (by linarith only [hBTw.2.2.2.2.1])
          hBZ.2.2.2.1 hBZ.2.2.2.2.2.1 hSumZ
      · have hM := hPQGe (wZero 3) (-wOne 1) (-wTwo 2) hBZ.2.2.2.2.2.2.1
          (by linarith only [hBO.2.2.2.1]) (by linarith only [hBTw.2.2.2.2.2.1])
        have hLA := hLinearAsym (wZero 1) (wOne 3) (-wTwo 2) hBZ.2.2.1
          (le_trans hpMinLo hBO.2.2.2.2.2.2.1) hBO.2.2.2.2.2.2.2
          (by linarith only [hqMinLo, hBTw.2.2.2.2.2.1]) (by linarith only [hBTw.2.2.2.2.1])
        have hLB := hLinearAsym (wZero 2) (-wOne 1) (wTwo 3) hBZ.2.2.2.2.1
          (by linarith only [hqMinLo, hBO.2.2.2.1]) (by linarith only [hBO.2.2.1])
          (le_trans hpMinLo hBTw.2.2.2.2.2.2.1) hBTw.2.2.2.2.2.2.2
        linarith only [hM, hLA, hLB]
    have hMainThreeO :
        max (qMin ^ 2 - ratioLo - 2 * oFin * (1 - pMin * qMin))
            (pMin * qMin ^ 2 - 2 * βNeg) ≤
          (-wZero 0) * wOne 3 * (-wTwo 2) + wOne 0 * wZero 3 * (-wTwo 2) +
            wOne 2 * (-wZero 0) * wTwo 3 := by
      refine max_le ?_ ?_
      · have hC := coupled_cofactor_main_three_ge
          (qj := -wZero 0) (qm := -wTwo 2)
          hpMinLo hqMinLo hqMinHi hoFinLo
          hBO.2.2.2.2.2.2.1 hBO.2.2.2.2.2.2.2
          hBZ.2.2.2.2.2.2.1 hBZ.2.2.2.2.2.2.2
          hBTw.2.2.2.2.2.2.1 hBTw.2.2.2.2.2.2.2
          (by linarith only [hBZ.2.1]) (by linarith only [hBZ.1])
          (by linarith only [hBTw.2.2.2.2.2.1]) (by linarith only [hBTw.2.2.2.2.1])
          hBO.2.1 hBO.2.2.2.2.2.1 hSumO
        linarith [show wOne 3 * (-wZero 0) * (-wTwo 2) = (-wZero 0) * wOne 3 * (-wTwo 2) by ring, hC]
      · have hM := hPQGe (wOne 3) (-wZero 0) (-wTwo 2) hBO.2.2.2.2.2.2.1
          (by linarith only [hBZ.2.1]) (by linarith only [hBTw.2.2.2.2.2.1])
        have hLA := hLinearAsym (wOne 0) (wZero 3) (-wTwo 2) hBO.1
          (le_trans hpMinLo hBZ.2.2.2.2.2.2.1) hBZ.2.2.2.2.2.2.2
          (by linarith only [hqMinLo, hBTw.2.2.2.2.2.1]) (by linarith only [hBTw.2.2.2.2.1])
        have hLB := hLinearAsym (wOne 2) (-wZero 0) (wTwo 3) hBO.2.2.2.2.1
          (by linarith only [hqMinLo, hBZ.2.1]) (by linarith only [hBZ.1])
          (le_trans hpMinLo hBTw.2.2.2.2.2.2.1) hBTw.2.2.2.2.2.2.2
        linarith [show wOne 3 * (-wZero 0) * (-wTwo 2) = (-wZero 0) * wOne 3 * (-wTwo 2) by ring,
          hM, hLA, hLB]
    have hMainThreeTw :
        max (qMin ^ 2 - ratioLo - 2 * oFin * (1 - pMin * qMin))
            (pMin * qMin ^ 2 - 2 * βNeg) ≤
          (-wZero 0) * (-wOne 1) * wTwo 3 + wTwo 0 * wZero 3 * (-wOne 1) +
            wTwo 1 * (-wZero 0) * wOne 3 := by
      refine max_le ?_ ?_
      · have hC := coupled_cofactor_main_three_ge
          (qj := -wZero 0) (qm := -wOne 1)
          hpMinLo hqMinLo hqMinHi hoFinLo
          hBTw.2.2.2.2.2.2.1 hBTw.2.2.2.2.2.2.2
          hBZ.2.2.2.2.2.2.1 hBZ.2.2.2.2.2.2.2
          hBO.2.2.2.2.2.2.1 hBO.2.2.2.2.2.2.2
          (by linarith only [hBZ.2.1]) (by linarith only [hBZ.1])
          (by linarith only [hBO.2.2.2.1]) (by linarith only [hBO.2.2.1])
          hBTw.2.1 hBTw.2.2.2.1 hSumTw
        linarith [show wTwo 3 * (-wZero 0) * (-wOne 1) = (-wZero 0) * (-wOne 1) * wTwo 3 by ring, hC]
      · have hM := hPQGe (wTwo 3) (-wZero 0) (-wOne 1) hBTw.2.2.2.2.2.2.1
          (by linarith only [hBZ.2.1]) (by linarith only [hBO.2.2.2.1])
        have hLA := hLinearAsym (wTwo 0) (wZero 3) (-wOne 1) hBTw.1
          (le_trans hpMinLo hBZ.2.2.2.2.2.2.1) hBZ.2.2.2.2.2.2.2
          (by linarith only [hqMinLo, hBO.2.2.2.1]) (by linarith only [hBO.2.2.1])
        have hLB := hLinearAsym (wTwo 1) (-wZero 0) (wOne 3) hBTw.2.2.1
          (by linarith only [hqMinLo, hBZ.2.1]) (by linarith only [hBZ.1])
          (le_trans hpMinLo hBO.2.2.2.2.2.2.1) hBO.2.2.2.2.2.2.2
        linarith [show wTwo 3 * (-wZero 0) * (-wOne 1) = (-wZero 0) * (-wOne 1) * wTwo 3 by ring,
          hM, hLA, hLB]
    let cLin : ℝ := max (qMin ^ 2 - ratioLo - 2 * oFin * (1 - pMin * qMin) - 3 * βMax ^ 2)
      (pMin * qMin ^ 2 - 2 * βNeg - 3 * βMax ^ 2)
    have hCLinEq : cLin = max (qMin ^ 2 - ratioLo - 2 * oFin * (1 - pMin * qMin))
        (pMin * qMin ^ 2 - 2 * βNeg) - 3 * βMax ^ 2 := by
      dsimp [cLin]
      rcases le_total (qMin ^ 2 - ratioLo - 2 * oFin * (1 - pMin * qMin))
        (pMin * qMin ^ 2 - 2 * βNeg) with hLe | hLe
      · rw [max_eq_right hLe, max_eq_right (by linarith only [hLe])]
      · rw [max_eq_left hLe, max_eq_left (by linarith only [hLe])]
    have hCofZero : cLin ≤ apexDetThreeCols 1 2 3 wZero wOne wTwo := by
      have hQFirst := (abs_le.mp (hProdSqThree hAbsZOne hAbsOTwo hAbsTwThree)).1
      have hQSecond := (abs_le.mp (hProdSqThree hAbsZTwo hAbsTwOne hAbsOThree)).1
      have hQThird := (abs_le.mp (hProdSqThree hAbsOTwo hAbsTwOne hAbsZThree)).2
      dsimp [apexDetThreeCols]
      have hId : wZero 1 * wOne 2 * wTwo 3 + wZero 2 * wOne 3 * wTwo 1 +
          wZero 3 * wOne 1 * wTwo 2 - wZero 1 * wOne 3 * wTwo 2 -
          wZero 2 * wOne 1 * wTwo 3 - wZero 3 * wOne 2 * wTwo 1 =
          wZero 3 * (-wOne 1) * (-wTwo 2) + wZero 1 * wOne 3 * (-wTwo 2) +
          wZero 2 * (-wOne 1) * wTwo 3 + (wZero 1 * wOne 2 * wTwo 3) +
          (wZero 2 * wTwo 1 * wOne 3) - (wOne 2 * wTwo 1 * wZero 3) := by ring
      linarith only [hCLinEq, hId, hMainThreeZ, hQFirst, hQSecond, hQThird]
    have hCofOne : cLin ≤ -apexDetThreeCols 0 2 3 wZero wOne wTwo := by
      have hQFirst := (abs_le.mp (hProdSqThree hAbsZTwo hAbsTwZero hAbsOThree)).2
      have hQSecond := (abs_le.mp (hProdSqThree hAbsZTwo hAbsOZero hAbsTwThree)).1
      have hQThird := (abs_le.mp (hProdSqThree hAbsOTwo hAbsTwZero hAbsZThree)).1
      dsimp [apexDetThreeCols]
      have hId : -(wZero 0 * wOne 2 * wTwo 3 + wZero 2 * wOne 3 * wTwo 0 +
          wZero 3 * wOne 0 * wTwo 2 - wZero 0 * wOne 3 * wTwo 2 -
          wZero 2 * wOne 0 * wTwo 3 - wZero 3 * wOne 2 * wTwo 0) =
          (-wZero 0) * wOne 3 * (-wTwo 2) + wOne 0 * wZero 3 * (-wTwo 2) +
          wOne 2 * (-wZero 0) * wTwo 3 - (wZero 2 * wTwo 0 * wOne 3) +
          (wZero 2 * wOne 0 * wTwo 3) + (wOne 2 * wTwo 0 * wZero 3) := by ring
      linarith only [hCLinEq, hId, hMainThreeO, hQFirst, hQSecond, hQThird]
    have hCofTwo : cLin ≤ apexDetThreeCols 0 1 3 wZero wOne wTwo := by
      have hQFirst := (abs_le.mp (hProdSqThree hAbsZOne hAbsTwZero hAbsOThree)).1
      have hQSecond := (abs_le.mp (hProdSqThree hAbsOZero hAbsTwOne hAbsZThree)).1
      have hQThird := (abs_le.mp (hProdSqThree hAbsZOne hAbsOZero hAbsTwThree)).2
      dsimp [apexDetThreeCols]
      have hId : wZero 0 * wOne 1 * wTwo 3 + wZero 1 * wOne 3 * wTwo 0 +
          wZero 3 * wOne 0 * wTwo 1 - wZero 0 * wOne 3 * wTwo 1 -
          wZero 1 * wOne 0 * wTwo 3 - wZero 3 * wOne 1 * wTwo 0 =
          (-wZero 0) * (-wOne 1) * wTwo 3 + wTwo 0 * wZero 3 * (-wOne 1) +
          wTwo 1 * (-wZero 0) * wOne 3 + (wZero 1 * wTwo 0 * wOne 3) +
          (wOne 0 * wTwo 1 * wZero 3) - (wZero 1 * wOne 0 * wTwo 3) := by ring
      linarith only [hCLinEq, hId, hMainThreeTw, hQFirst, hQSecond, hQThird]
    have hCofThree : qMin ^ 3 - 2 * βMax ^ 3 - 3 * βMax ^ 2 ≤
        -apexDetThreeCols 0 1 2 wZero wOne wTwo := by
      have hM := hQCubeGe (-wZero 0) (-wOne 1) (-wTwo 2) (by linarith only [hBZ.2.1])
        (by linarith only [hBO.2.2.2.1]) (by linarith only [hBTw.2.2.2.2.2.1])
      have hCFirst := (abs_le.mp (hProdCube hAbsZOne hAbsOTwo hAbsTwZero)).2
      have hCSecond := (abs_le.mp (hProdCube hAbsZTwo hAbsOZero hAbsTwOne)).2
      have hQFirst := (abs_le.mp (hProdSqThree hAbsOTwo hAbsTwOne hAbsZZero)).1
      have hQSecond := (abs_le.mp (hProdSqThree hAbsZOne hAbsOZero hAbsTwTwo)).1
      have hQThird := (abs_le.mp (hProdSqThree hAbsZTwo hAbsTwZero hAbsOOne)).1
      dsimp [apexDetThreeCols]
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
    dsimp [cLin, βMax] at hMZero hMOne hMTwo hMThree
    linarith only [hNegDet, hMZero, hMOne, hMTwo, hMThree]
  · intro huZero _huTwo
    have hBasisTwo : stdBasis 2 ∈ PolarPool := hBasis 2
    have hDet := (abs_le.mp (hMaxDet ![wZero, wOne, stdBasis 2, u] fun idx =>
      match idx with
      | ⟨0, _⟩ => hwZero | ⟨1, _⟩ => hwOne | ⟨2, _⟩ => hBasisTwo | ⟨3, _⟩ => hu)).2
    rw [apex_det_four_rows_eq] at hDet
    have hSB : stdBasis 2 0 = 0 ∧ stdBasis 2 1 = 0 ∧ stdBasis 2 2 = 1 ∧ stdBasis 2 3 = 0 := by
      simp [stdBasis]
    dsimp [apexDetThreeCols] at hDet
    rw [hSB.1, hSB.2.1, hSB.2.2.1, hSB.2.2.2] at hDet
    have hCofZero : pMin * qMin - βNeg ≤ wZero 3 * (-wOne 1) + wZero 1 * wOne 3 := by
      have hM := hPQTwoGe (wZero 3) (-wOne 1) hBZ.2.2.2.2.2.2.1 (by linarith only [hBO.2.2.2.1])
      have hL := hLinearTwo (wZero 1) (wOne 3) hBZ.2.2.1 (le_trans hpMinLo hBO.2.2.2.2.2.2.1)
        hBO.2.2.2.2.2.2.2
      linarith only [hM, hL]
    have hCofOne : pMin * qMin - βNeg ≤ (-wZero 0) * wOne 3 + wZero 3 * wOne 0 := by
      have hM := hPQTwoGe (wOne 3) (-wZero 0) hBO.2.2.2.2.2.2.1 (by linarith only [hBZ.2.1])
      have hL := hLinearTwo (wOne 0) (wZero 3) hBO.1 (le_trans hpMinLo hBZ.2.2.2.2.2.2.1)
        hBZ.2.2.2.2.2.2.2
      linarith [show wOne 3 * (-wZero 0) = (-wZero 0) * wOne 3 by ring, hM, hL]
    have hCofThree : qMin ^ 2 - βMax ^ 2 ≤ (-wZero 0) * (-wOne 1) - wZero 1 * wOne 0 := by
      have hM := hQSqGe (-wZero 0) (-wOne 1) (by linarith only [hBZ.2.1])
        (by linarith only [hBO.2.2.2.1])
      have hQ := (abs_le.mp (hProdSq hAbsZOne hAbsOZero)).2
      linarith only [hM, hQ]
    have hMZero := mul_le_mul_of_nonneg_right hCofZero huZero
    have hMOne := mul_le_mul_of_nonneg_right hCofOne huOne
    have hMThree := mul_le_mul_of_nonneg_right hCofThree huThree
    dsimp [βMax] at hMThree
    linarith only [hDet, hMZero, hMOne, hMThree]
  · intro _huZero huTwo
    have hBasisZero : stdBasis 0 ∈ PolarPool := hBasis 0
    have hDet := (abs_le.mp (hMaxDet ![stdBasis 0, wOne, wTwo, u] fun idx =>
      match idx with
      | ⟨0, _⟩ => hBasisZero | ⟨1, _⟩ => hwOne | ⟨2, _⟩ => hwTwo | ⟨3, _⟩ => hu)).2
    rw [apex_det_four_rows_eq] at hDet
    have hSB : stdBasis 0 0 = 1 ∧ stdBasis 0 1 = 0 ∧ stdBasis 0 2 = 0 ∧ stdBasis 0 3 = 0 := by
      simp [stdBasis]
    dsimp [apexDetThreeCols] at hDet
    rw [hSB.1, hSB.2.1, hSB.2.2.1, hSB.2.2.2] at hDet
    have hCofOne : pMin * qMin - βNeg ≤ wOne 3 * (-wTwo 2) + wOne 2 * wTwo 3 := by
      have hM := hPQTwoGe (wOne 3) (-wTwo 2) hBO.2.2.2.2.2.2.1 (by linarith only [hBTw.2.2.2.2.2.1])
      have hL := hLinearTwo (wOne 2) (wTwo 3) hBO.2.2.2.2.1 (le_trans hpMinLo hBTw.2.2.2.2.2.2.1)
        hBTw.2.2.2.2.2.2.2
      linarith only [hM, hL]
    have hCofTwo : pMin * qMin - βNeg ≤ (-wOne 1) * wTwo 3 + wOne 3 * wTwo 1 := by
      have hM := hPQTwoGe (wTwo 3) (-wOne 1) hBTw.2.2.2.2.2.2.1 (by linarith only [hBO.2.2.2.1])
      have hL := hLinearTwo (wTwo 1) (wOne 3) hBTw.2.2.1 (le_trans hpMinLo hBO.2.2.2.2.2.2.1)
        hBO.2.2.2.2.2.2.2
      linarith [show wTwo 3 * (-wOne 1) = (-wOne 1) * wTwo 3 by ring, hM, hL]
    have hCofThree : qMin ^ 2 - βMax ^ 2 ≤ (-wOne 1) * (-wTwo 2) - wOne 2 * wTwo 1 := by
      have hM := hQSqGe (-wOne 1) (-wTwo 2) (by linarith only [hBO.2.2.2.1])
        (by linarith only [hBTw.2.2.2.2.2.1])
      have hQ := (abs_le.mp (hProdSq hAbsOTwo hAbsTwOne)).2
      linarith only [hM, hQ]
    have hMOne := mul_le_mul_of_nonneg_right hCofOne huOne
    have hMTwo := mul_le_mul_of_nonneg_right hCofTwo huTwo
    have hMThree := mul_le_mul_of_nonneg_right hCofThree huThree
    dsimp [βMax] at hMThree
    linarith only [hDet, hMOne, hMTwo, hMThree]

private lemma threeVsOne_twoVar_pinching_step
    {PointPool PolarPool : Set (Fin 4 → ℝ)} {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    {epsLo epsMax aLo aHi sumHi dP dQ oNew : ℝ}
    (hepsPos : 0 < eps) (hepsLo : epsLo ≤ eps) (hepsHi : eps ≤ epsMax)
    (hEpsLoNonneg : 0 ≤ epsLo)
    (halphaLo : aLo ≤ alpha) (halphaHi : alpha ≤ aHi) (haLoNonneg : 0 ≤ aLo)
    (hHalfQPos : 0 < 1 / 2 - aHi * epsMax)
    (hPLo : ((1 - aLo) + (1 + aLo) * sumHi) * epsMax ≤ (1 / 2 + epsLo) * dP)
    (hPHi : ((1 - aHi) + (1 + aHi) * sumHi) * epsMax ≤ (1 / 2 + epsLo) * dP)
    (hQLo : ((1 - aLo) + (1 + aLo) * sumHi) * epsMax ≤ (1 / 2 - aHi * epsMax) * dQ)
    (hQHi : ((1 - aHi) + (1 + aHi) * sumHi) * epsMax ≤ (1 / 2 - aHi * epsMax) * dQ)
    (hPMinPos : 0 < 1 - dP) (hQMinPos : 0 < 1 - dQ)
    (hMinorStep : dP + dQ - dP * dQ ≤ (1 - dP) * oNew)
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
    (∀ i : Fin 4, i ≠ 3 → 1 - (w i) 3 ≤ dP ∧ 1 + (w i) i ≤ dQ) ∧
    (∀ i k : Fin 4, i ≠ 3 → k ≠ 3 → k ≠ i → (w i) k ≤ oNew) := by
  have hSelf : ∀ i : Fin 4, i ≠ 3 → -1 ≤ (w i) i ∧ (w i) 3 ≤ 1 := by
    intro i hi
    have hAbs := polar_coord_abs_le_one hChords hPolar (hwMem i hi)
    exact ⟨(abs_le.mp (hAbs i)).1, (abs_le.mp (hAbs 3)).2⟩
  have hHalfPPos : 0 < 1 / 2 + epsLo := by linarith only [hEpsLoNonneg]
  have hdStep : ∀ i : Fin 4, i ≠ 3 → 1 - (w i) 3 ≤ dP ∧ 1 + (w i) i ≤ dQ := by
    intro i hi
    have hDef := threeVsOne_hub_deficit_eq hc hi (hwEq i hi)
    have hSLe := hSumBound i hi
    have hAlphaNonneg : 0 ≤ alpha := le_trans haLoNonneg halphaLo
    have hRhsLe : (1 - alpha) * eps +
        (1 + alpha) * eps * ∑ k ∈ (Finset.univ.erase (3 : Fin 4)).erase i, (w i) k ≤
        ((1 - alpha) + (1 + alpha) * sumHi) * eps := by
      have hFac : 0 ≤ (1 + alpha) * eps :=
        mul_nonneg (by linarith only [hAlphaNonneg]) (le_of_lt hepsPos)
      nlinarith only [hFac, hSLe]
    have hLinAlpha : (1 - alpha) + (1 + alpha) * sumHi ≤
        max ((1 - aLo) + (1 + aLo) * sumHi) ((1 - aHi) + (1 + aHi) * sumHi) := by
      by_cases hSlope : 0 ≤ sumHi - 1
      · exact le_trans (by nlinarith only [hSlope, halphaHi]) (le_max_right _ _)
      · exact le_trans (by nlinarith only [hSlope, halphaLo]) (le_max_left _ _)
    have hPNonneg : 0 ≤ 1 - (w i) 3 := by linarith only [(hSelf i hi).2]
    have hQNonneg : 0 ≤ 1 + (w i) i := by linarith only [(hSelf i hi).1]
    have hHalfCurQ : 0 ≤ 1 / 2 - alpha * eps := by
      nlinarith only [hepsPos, hepsHi, hAlphaNonneg, halphaHi, hHalfQPos]
    have hLhsNonneg : 0 ≤ (1 / 2 + eps) * (1 - (w i) 3) + (1 / 2 - alpha * eps) * (1 + (w i) i) :=
      add_nonneg (mul_nonneg (by linarith only [hepsPos]) hPNonneg) (mul_nonneg hHalfCurQ hQNonneg)
    have hMaxNonneg : 0 ≤ max ((1 - aLo) + (1 + aLo) * sumHi) ((1 - aHi) + (1 + aHi) * sumHi) :=
      le_trans (nonneg_of_mul_nonneg_left (by linarith only [hLhsNonneg, hDef, hRhsLe]) hepsPos)
        hLinAlpha
    have hEpsProdLe : ((1 - alpha) + (1 + alpha) * sumHi) * eps ≤
        max ((1 - aLo) + (1 + aLo) * sumHi) ((1 - aHi) + (1 + aHi) * sumHi) * epsMax :=
      le_trans (mul_le_mul_of_nonneg_right hLinAlpha (le_of_lt hepsPos))
        (mul_le_mul_of_nonneg_left hepsHi hMaxNonneg)
    have hMaxP : max ((1 - aLo) + (1 + aLo) * sumHi) ((1 - aHi) + (1 + aHi) * sumHi) * epsMax ≤
        (1 / 2 + epsLo) * dP := by
      rcases max_choice ((1 - aLo) + (1 + aLo) * sumHi) ((1 - aHi) + (1 + aHi) * sumHi) with hC | hC <;>
        { rw [hC]; first | exact hPLo | exact hPHi }
    have hMaxQ : max ((1 - aLo) + (1 + aLo) * sumHi) ((1 - aHi) + (1 + aHi) * sumHi) * epsMax ≤
        (1 / 2 - aHi * epsMax) * dQ := by
      rcases max_choice ((1 - aLo) + (1 + aLo) * sumHi) ((1 - aHi) + (1 + aHi) * sumHi) with hC | hC <;>
        { rw [hC]; first | exact hQLo | exact hQHi }
    have hPLower : (1 / 2 + epsLo) * (1 - (w i) 3) ≤
        (1 / 2 + eps) * (1 - (w i) 3) + (1 / 2 - alpha * eps) * (1 + (w i) i) := by
      have hM := mul_le_mul_of_nonneg_right (show 1 / 2 + epsLo ≤ 1 / 2 + eps by linarith only [hepsLo])
        hPNonneg
      have hExtra := mul_nonneg hHalfCurQ hQNonneg
      linarith only [hM, hExtra]
    have hQLower : (1 / 2 - aHi * epsMax) * (1 + (w i) i) ≤
        (1 / 2 + eps) * (1 - (w i) 3) + (1 / 2 - alpha * eps) * (1 + (w i) i) := by
      have hSub : 1 / 2 - aHi * epsMax ≤ 1 / 2 - alpha * eps := by
        nlinarith only [hepsPos, hepsHi, hAlphaNonneg, halphaHi]
      have hM := mul_le_mul_of_nonneg_right hSub hQNonneg
      have hExtra := mul_nonneg (show 0 ≤ 1 / 2 + eps by linarith only [hepsPos]) hPNonneg
      linarith only [hM, hExtra]
    exact ⟨le_of_mul_le_mul_left (by linarith only [hPLower, hDef, hRhsLe, hEpsProdLe, hMaxP]) hHalfPPos,
           le_of_mul_le_mul_left (by linarith only [hQLower, hDef, hRhsLe, hEpsProdLe, hMaxQ]) hHalfQPos⟩
  refine ⟨hdStep, ?_⟩
  intro i k hi hk hik
  have hMinor := (abs_le.mp (coupled_twoByTwo_minor_abs_le_one hMaxDet hBasis
    (hwMem i hi) (hwMem k hk) hk.symm)).1
  have hMainProd : (1 - dP) * (1 - dQ) ≤ (w i) 3 * (-(w k) k) :=
    mul_le_mul (by linarith only [(hdStep i hi).1]) (by linarith only [(hdStep k hk).2])
      (le_of_lt hQMinPos) (by linarith only [(hdStep i hi).1, hPMinPos])
  have hUpper : (1 - dP) * (w i) k ≤ (1 - dP) * oNew := by
    by_cases hPos : 0 ≤ (w i) k
    · have hMul : (1 - dP) * (w i) k ≤ (w k) 3 * (w i) k :=
        mul_le_mul_of_nonneg_right (by linarith only [(hdStep k hk).1]) hPos
      linarith [show (1 - dP) * (1 - dQ) = 1 - (dP + dQ - dP * dQ) by ring,
        hMinor, hMainProd, hMul, hMinorStep]
    · have hoNonneg : 0 ≤ oNew := by
        have hdPNonneg : 0 ≤ dP := by linarith only [(hdStep i hi).1, (hSelf i hi).2]
        have hdQNonneg : 0 ≤ dQ := by linarith only [(hdStep i hi).2, (hSelf i hi).1]
        have hLhsNonneg : 0 ≤ dP + dQ - dP * dQ := by
          have hId : dP + dQ - dP * dQ = dP * (1 - dQ) + dQ := by ring
          nlinarith only [hId, hdPNonneg, hdQNonneg, hQMinPos]
        exact nonneg_of_mul_nonneg_right (le_trans hLhsNonneg hMinorStep) hPMinPos
      nlinarith only [hPos, hPMinPos, hoNonneg]
  exact le_of_mul_le_mul_left hUpper hPMinPos

private def exactDP (epsLo epsMax aLo aHi sumHi : ℝ) : ℝ :=
  (max ((1 - aLo) + (1 + aLo) * sumHi) ((1 - aHi) + (1 + aHi) * sumHi) * epsMax) / (1 / 2 + epsLo)

private def exactDQ (epsMax aLo aHi sumHi : ℝ) : ℝ :=
  (max ((1 - aLo) + (1 + aLo) * sumHi) ((1 - aHi) + (1 + aHi) * sumHi) * epsMax) / (1 / 2 - aHi * epsMax)

private inductive TwoVarPinchScheduleValid (epsLo epsMax aLo aHi : ℝ) :
    ℝ → List ℝ → ℝ → ℝ → ℝ → Prop
  | single (sumHi dPFin dQFin oFin : ℝ)
      (hPMinPos : 0 < 1 - exactDP epsLo epsMax aLo aHi sumHi)
      (hQMinPos : 0 < 1 - exactDQ epsMax aLo aHi sumHi)
      (hMinor :
        exactDP epsLo epsMax aLo aHi sumHi + exactDQ epsMax aLo aHi sumHi -
          exactDP epsLo epsMax aLo aHi sumHi * exactDQ epsMax aLo aHi sumHi ≤
          (1 - exactDP epsLo epsMax aLo aHi sumHi) * oFin)
      (hDPFin : exactDP epsLo epsMax aLo aHi sumHi ≤ dPFin)
      (hDQFin : exactDQ epsMax aLo aHi sumHi ≤ dQFin)
      (hPFinPos : 0 < 1 - dPFin) (hQFinPos : 0 < 1 - dQFin) :
      TwoVarPinchScheduleValid epsLo epsMax aLo aHi sumHi [oFin] dPFin dQFin oFin
  | cons (sumHi oStep dPFin dQFin oFin : ℝ) (rest : List ℝ)
      (hPMinPos : 0 < 1 - exactDP epsLo epsMax aLo aHi sumHi)
      (hQMinPos : 0 < 1 - exactDQ epsMax aLo aHi sumHi)
      (hMinor :
        exactDP epsLo epsMax aLo aHi sumHi + exactDQ epsMax aLo aHi sumHi -
          exactDP epsLo epsMax aLo aHi sumHi * exactDQ epsMax aLo aHi sumHi ≤
          (1 - exactDP epsLo epsMax aLo aHi sumHi) * oStep)
      (hRest : TwoVarPinchScheduleValid epsLo epsMax aLo aHi (2 * oStep) rest dPFin dQFin oFin) :
      TwoVarPinchScheduleValid epsLo epsMax aLo aHi sumHi (oStep :: rest) dPFin dQFin oFin

private lemma run_twoVar_pinch_schedule
    {PointPool PolarPool : Set (Fin 4 → ℝ)} {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    {epsLo epsMax aLo aHi sumHi dPFin dQFin oFin : ℝ} {sched : List ℝ}
    (hepsPos : 0 < eps) (hepsLo : epsLo ≤ eps) (hepsHi : eps ≤ epsMax)
    (hEpsLoNonneg : 0 ≤ epsLo)
    (halphaLo : aLo ≤ alpha) (halphaHi : alpha ≤ aHi) (haLoNonneg : 0 ≤ aLo)
    (hHalfQPos : 0 < 1 / 2 - aHi * epsMax)
    (hChords : ∀ r : Fin 4, c r ∈ PointPool ∧ c r - stdBasis r ∈ PointPool)
    (hPolar : ∀ v ∈ PolarPool, ∀ x ∈ PointPool, ∀ y ∈ PointPool,
      |∑ r : Fin 4, v r * (x r - y r)| ≤ 1)
    (hMaxDet : ∀ wTuple : Fin 4 → (Fin 4 → ℝ), (∀ r, wTuple r ∈ PolarPool) →
      |(Matrix.of wTuple).det| ≤ 1)
    (hBasis : ∀ r : Fin 4, stdBasis r ∈ PolarPool)
    {w : Fin 4 → (Fin 4 → ℝ)}
    (hwMem : ∀ i : Fin 4, i ≠ 3 → w i ∈ PolarPool)
    (hwEq : ∀ i : Fin 4, i ≠ 3 → (∑ r : Fin 4, w i r * (c 3 r - c i r)) = 1)
    (hValid : TwoVarPinchScheduleValid epsLo epsMax aLo aHi sumHi sched dPFin dQFin oFin)
    (hSumInit : ∀ i : Fin 4, i ≠ 3 →
      (∑ k ∈ (Finset.univ.erase (3 : Fin 4)).erase i, w i k) ≤ sumHi) :
    0 < 1 - dPFin ∧ 0 < 1 - dQFin ∧
    (∀ i : Fin 4, i ≠ 3 → 1 - (w i) 3 ≤ dPFin ∧ 1 + (w i) i ≤ dQFin) ∧
    (∀ i k : Fin 4, i ≠ 3 → k ≠ 3 → k ≠ i → (w i) k ≤ oFin) := by
  have hHalfPPos : 0 < 1 / 2 + epsLo := by linarith only [hEpsLoNonneg]
  have hExactBounds : ∀ (sCur : ℝ),
      ((1 - aLo) + (1 + aLo) * sCur) * epsMax ≤ (1 / 2 + epsLo) * exactDP epsLo epsMax aLo aHi sCur ∧
      ((1 - aHi) + (1 + aHi) * sCur) * epsMax ≤ (1 / 2 + epsLo) * exactDP epsLo epsMax aLo aHi sCur ∧
      ((1 - aLo) + (1 + aLo) * sCur) * epsMax ≤ (1 / 2 - aHi * epsMax) * exactDQ epsMax aLo aHi sCur ∧
      ((1 - aHi) + (1 + aHi) * sCur) * epsMax ≤ (1 / 2 - aHi * epsMax) * exactDQ epsMax aLo aHi sCur := by
    intro sCur
    have hEpsMaxPos : 0 ≤ epsMax := le_trans (le_of_lt hepsPos) hepsHi
    have hEqP : (1 / 2 + epsLo) * exactDP epsLo epsMax aLo aHi sCur =
        max ((1 - aLo) + (1 + aLo) * sCur) ((1 - aHi) + (1 + aHi) * sCur) * epsMax := by
      dsimp [exactDP]; exact mul_div_cancel₀ _ (ne_of_gt hHalfPPos)
    have hEqQ : (1 / 2 - aHi * epsMax) * exactDQ epsMax aLo aHi sCur =
        max ((1 - aLo) + (1 + aLo) * sCur) ((1 - aHi) + (1 + aHi) * sCur) * epsMax := by
      dsimp [exactDQ]; exact mul_div_cancel₀ _ (ne_of_gt hHalfQPos)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hEqP]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hEpsMaxPos
    · rw [hEqP]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hEpsMaxPos
    · rw [hEqQ]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hEpsMaxPos
    · rw [hEqQ]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hEpsMaxPos
  induction hValid with
  | single sCur dPF dQF oF hPMin hQMin hMin hDPF hDQF hPFP hQFP =>
    obtain ⟨hPLo, hPHi, hQLo, hQHi⟩ := hExactBounds sCur
    obtain ⟨hdE, hoE⟩ := threeVsOne_twoVar_pinching_step hc hepsPos hepsLo hepsHi hEpsLoNonneg
      halphaLo halphaHi haLoNonneg hHalfQPos hPLo hPHi hQLo hQHi hPMin hQMin hMin
      hChords hPolar hMaxDet hBasis hwMem hwEq hSumInit
    exact ⟨hPFP, hQFP, fun i hi => ⟨le_trans (hdE i hi).1 hDPF, le_trans (hdE i hi).2 hDQF⟩, hoE⟩
  | cons sCur oStep dPF dQF oF _ hPMin hQMin hMin _ ih =>
    obtain ⟨hPLo, hPHi, hQLo, hQHi⟩ := hExactBounds sCur
    obtain ⟨_, hoStep⟩ := threeVsOne_twoVar_pinching_step hc hepsPos hepsLo hepsHi hEpsLoNonneg
      halphaLo halphaHi haLoNonneg hHalfQPos hPLo hPHi hQLo hQHi hPMin hQMin hMin
      hChords hPolar hMaxDet hBasis hwMem hwEq hSumInit
    exact ih (coupled_hub_offDiag_sum_le_two_mul hoStep)

private lemma not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_coupled_box
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    {epsLo epsMax aLo aHi dPFin dQFin oFin : ℝ} {sched : List ℝ}
    {yAFirst yASecond yAThird yAFourth yBFirst yBSecond yBThird yBFourth : ℝ}
    (hepsPos : 0 < eps) (hepsLo : epsLo ≤ eps) (hepsHi : eps ≤ epsMax)
    (hEpsLoNonneg : 0 ≤ epsLo) (hEpsMaxLtQuarter : epsMax < (1 / 4 : ℝ))
    (haLoNonneg : 0 ≤ aLo) (halphaLo : aLo ≤ alpha) (halphaHi : alpha ≤ aHi) (haHiLeOne : aHi ≤ 1)
    (hHalfQPos : 0 < 1 / 2 - aHi * epsMax)
    (hValid : TwoVarPinchScheduleValid epsLo epsMax aLo aHi ((1 + 2 * epsMax) / (1 - 2 * epsMax))
      sched dPFin dQFin oFin)
    (hoFinNonneg : 0 ≤ oFin)
    (hyAFirst : 0 ≤ yAFirst) (hyASecond : 0 ≤ yASecond)
    (hyAThird : 0 ≤ yAThird) (hyAFourth : 0 ≤ yAFourth)
    (hyASumLtOne : yAThird + yAFourth < 1)
    (hyBFirst : 0 ≤ yBFirst) (hyBSecond : 0 ≤ yBSecond)
    (hyBThird : 0 ≤ yBThird) (hyBFourth : 0 ≤ yBFourth)
    (hyBFourthLtOne : yBFourth < 1)
    (hAS : (1 / 2 + aHi * epsMax) + yAFirst * (1 / 2 + aHi) - yASecond * (epsLo / 2) ≤
      yAThird * max ((1 - dQFin) ^ 2 - (1 - aLo) / (1 + aLo) -
          2 * oFin * (1 - (1 - dPFin) * (1 - dQFin)) -
          3 * (max (1 - ((1 - 2 * epsMax) / (1 + 2 * epsMax)) * (1 - dQFin)) oFin) ^ 2)
        ((1 - dPFin) * (1 - dQFin) ^ 2 -
          2 * (1 - ((1 - 2 * epsMax) / (1 + 2 * epsMax)) * (1 - dQFin)) -
          3 * (max (1 - ((1 - 2 * epsMax) / (1 + 2 * epsMax)) * (1 - dQFin)) oFin) ^ 2))
    (hAUOne : (1 / 2 + aHi * epsMax) - yAFirst * (1 - aHi) + yASecond * (1 / 2 - epsLo) ≤
      yAThird * max ((1 - dQFin) ^ 2 - (1 - aLo) / (1 + aLo) -
          2 * oFin * (1 - (1 - dPFin) * (1 - dQFin)) -
          3 * (max (1 - ((1 - 2 * epsMax) / (1 + 2 * epsMax)) * (1 - dQFin)) oFin) ^ 2)
        ((1 - dPFin) * (1 - dQFin) ^ 2 -
          2 * (1 - ((1 - 2 * epsMax) / (1 + 2 * epsMax)) * (1 - dQFin)) -
          3 * (max (1 - ((1 - 2 * epsMax) / (1 + 2 * epsMax)) * (1 - dQFin)) oFin) ^ 2) +
      yAFourth * (1 - dPFin))
    (hAUThree : 1 - yASecond * (1 / 2 + epsLo) ≤
      yAThird * ((1 - dQFin) ^ 3 -
        2 * (max (1 - ((1 - 2 * epsMax) / (1 + 2 * epsMax)) * (1 - dQFin)) oFin) ^ 3 -
        3 * (max (1 - ((1 - 2 * epsMax) / (1 + 2 * epsMax)) * (1 - dQFin)) oFin) ^ 2) +
      yAFourth * (1 - dQFin))
    (hBNeg : (1 / 2 - aLo * epsLo) - yBFirst * (1 / 2 + aHi) + yBSecond * (epsLo / 2) -
      yBThird * (1 / 2 + aLo * epsLo) ≤ 0)
    (hBPos : (1 / 2 + aHi * epsMax) + yBFirst * (1 / 2 + aHi) - yBSecond * (epsLo / 2) +
      yBThird * ((1 + aHi) * epsMax) ≤
      yBFourth * ((1 - dPFin) * (1 - dQFin) -
        (1 - ((1 - 2 * epsMax) / (1 + 2 * epsMax)) * (1 - dQFin))))
    (hBUOne : (1 / 2 + aHi * epsMax) - yBFirst * (1 - aHi) + yBSecond * (1 / 2 - epsLo) +
      yBThird * ((1 + aHi) * epsMax) ≤
      yBFourth * ((1 - dPFin) * (1 - dQFin) -
        (1 - ((1 - 2 * epsMax) / (1 + 2 * epsMax)) * (1 - dQFin))))
    (hBUThree : 1 - yBSecond * (1 / 2 + epsLo) + yBThird * (1 / 2 + epsMax) ≤
      yBFourth * ((1 - dQFin) ^ 2 -
        (max (1 - ((1 - 2 * epsMax) / (1 + 2 * epsMax)) * (1 - dQFin)) oFin) ^ 2)) :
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
  obtain ⟨hPMinPos, hQMinPos, hdFin, hoFin⟩ := run_twoVar_pinch_schedule hc
    hepsPos hepsLo hepsHi hEpsLoNonneg halphaLo halphaHi haLoNonneg hHalfQPos
    hChords hPolar hMaxDet hBasis hwFamMem hwFamEq hValid hSumInit
  let pMin : ℝ := 1 - dPFin
  let qMin : ℝ := 1 - dQFin
  let rMin : ℝ := (1 - 2 * epsMax) / (1 + 2 * epsMax)
  let βNeg : ℝ := 1 - rMin * qMin
  have hSelfPolar : ∀ v ∈ PolarPool, ∀ r : Fin 4, -1 ≤ v r ∧ v r ≤ 1 := fun v hv r =>
    abs_le.mp (polar_coord_abs_le_one hChords hPolar hv r)
  have hdQFinNonneg : 0 ≤ dQFin := by
    have hZ := (hSelfPolar wZero hwZeroMem 0).1
    have hD := (hdFin 0 (by decide)).2
    dsimp [wFam] at hD; linarith only [hZ, hD]
  have hqMinHi : qMin ≤ 1 := by dsimp [qMin]; linarith only [hdQFinNonneg]
  have hrMinPos : 0 < rMin :=
    div_pos (by linarith only [hEpsMaxLtQuarter]) (by linarith only [hepsPos, hepsHi])
  have hrMinLeOne : rMin ≤ 1 := by
    dsimp [rMin]; rw [div_le_one (by linarith only [hepsPos, hepsHi])]
    linarith only [hepsPos, hepsHi]
  have hβNegNonneg : 0 ≤ βNeg := by
    dsimp [βNeg, qMin]; nlinarith only [hrMinPos, hrMinLeOne, hQMinPos, hdQFinNonneg]
  have hrMinLeCur : rMin ≤ (1 - 2 * eps) / (1 + 2 * eps) := by
    dsimp [rMin]
    rw [div_le_div_iff₀ (by linarith only [hepsPos, hepsHi]) (by linarith only [hepsPos])]
    nlinarith only [hepsPos, hepsHi]
  have hOffLo : ∀ i k : Fin 4, i ≠ 3 → k ≠ 3 → k ≠ i → -βNeg ≤ wFam i k := by
    intro i k hi hk hik
    obtain ⟨wIn, hwInMem, hwInEq⟩ := hPairs i k hik.symm
    have hLin := threeVsOne_hub_inner_ring_linear_pinch hc hepsPos hChords hPolar hMaxDet hBasis
      hi hk hik (hwFamMem i hi) hwInMem (hwFamEq i hi) hwInEq
    have hDiagGe : qMin ≤ -(wFam i i) := by dsimp [qMin]; linarith only [(hdFin i hi).2]
    have hDiagNonneg : 0 ≤ -(wFam i i) := le_trans (le_of_lt hQMinPos) hDiagGe
    have hStepA := mul_le_mul_of_nonneg_right hrMinLeCur hDiagNonneg
    have hStepB := mul_le_mul_of_nonneg_left hDiagGe (le_of_lt hrMinPos)
    dsimp [βNeg]; linarith only [hLin, hStepA, hStepB]
  have hEpsQuarter : eps ≤ (1 / 4 : ℝ) := le_of_lt (lt_of_le_of_lt hepsHi hEpsMaxLtQuarter)
  have hAlphaOne : alpha ≤ 1 := le_trans halphaHi haHiLeOne
  have hSumCoupledZ : (1 - wZero 3) - (1 - aLo) / (1 + aLo) ≤ wZero 1 + wZero 2 := by
    have hS := threeVsOne_hub_coupled_sum_lower hc hepsPos hEpsQuarter haLoNonneg halphaLo hAlphaOne
      hChords hPolar (i := 0) (by decide) hwZeroMem hwZeroEq
    have hSet : (Finset.univ.erase (3 : Fin 4)).erase 0 = {1, 2} := by decide
    rw [hSet, Finset.sum_pair (by decide)] at hS; exact hS
  have hSumCoupledO : (1 - wOne 3) - (1 - aLo) / (1 + aLo) ≤ wOne 0 + wOne 2 := by
    have hS := threeVsOne_hub_coupled_sum_lower hc hepsPos hEpsQuarter haLoNonneg halphaLo hAlphaOne
      hChords hPolar (i := 1) (by decide) hwOneMem hwOneEq
    have hSet : (Finset.univ.erase (3 : Fin 4)).erase 1 = {0, 2} := by decide
    rw [hSet, Finset.sum_pair (by decide)] at hS; exact hS
  have hSumCoupledTw : (1 - wTwo 3) - (1 - aLo) / (1 + aLo) ≤ wTwo 0 + wTwo 1 := by
    have hS := threeVsOne_hub_coupled_sum_lower hc hepsPos hEpsQuarter haLoNonneg halphaLo hAlphaOne
      hChords hPolar (i := 2) (by decide) hwTwoMem hwTwoEq
    have hSet : (Finset.univ.erase (3 : Fin 4)).erase 2 = {0, 1} := by decide
    rw [hSet, Finset.sum_pair (by decide)] at hS; exact hS
  obtain ⟨u, huMem, yMin, hyMinMem, hSup, hDir, hWid⟩ := hBlocks 3 diagFaceUpperThreeIndex
  obtain ⟨huThree, huOnePos, hTilt, hSumNonneg, hDirIneq, hNegBound, hWidthUpper⟩ :=
    threeVsOne_diagFaceUpperThree_blocker_structure hc hepsPos
      (lt_of_le_of_lt hepsHi hEpsMaxLtQuarter) (le_trans haLoNonneg halphaLo) hAlphaOne
      hCube hChords hyMinMem hSup hDir hWid
  have hdZ := hdFin 0 (by decide); dsimp [wFam] at hdZ
  have hdO := hdFin 1 (by decide); dsimp [wFam] at hdO
  have hdTw := hdFin 2 (by decide); dsimp [wFam] at hdTw
  have hWOneUMinor : pMin * u 1 + qMin * u 3 ≤ 1 := by
    have hMinRaw := (abs_le.mp (coupled_twoByTwo_minor_abs_le_one hMaxDet hBasis
      hwOneMem huMem (p := 1) (q := 3) (by decide))).1
    have hPOne : pMin * u 1 ≤ wOne 3 * u 1 :=
      mul_le_mul_of_nonneg_right (by dsimp [pMin]; linarith only [hdO.1]) (le_of_lt huOnePos)
    have hQOne : qMin * u 3 ≤ (-wOne 1) * u 3 :=
      mul_le_mul_of_nonneg_right (by dsimp [qMin]; linarith only [hdO.2]) huThree
    linarith only [hMinRaw, hPOne, hQOne]
  have hDetBounds := threeVsOne_twoVar_coupled_det_bounds hMaxDet hBasis
    (pMin := pMin) (qMin := qMin) (βNeg := βNeg) (oFin := oFin)
    (ratioLo := (1 - aLo) / (1 + aLo))
    (le_of_lt hPMinPos) (le_of_lt hQMinPos) hqMinHi hβNegNonneg hoFinNonneg
    hwZeroMem hwOneMem hwTwoMem huMem (le_of_lt huOnePos) huThree
    ⟨(hSelfPolar wZero hwZeroMem 0).1, by dsimp [qMin]; linarith only [hdZ.2],
     hOffLo 0 1 (by decide) (by decide) (by decide), hoFin 0 1 (by decide) (by decide) (by decide),
     hOffLo 0 2 (by decide) (by decide) (by decide), hoFin 0 2 (by decide) (by decide) (by decide),
     by dsimp [pMin]; linarith only [hdZ.1], (hSelfPolar wZero hwZeroMem 3).2⟩
    ⟨hOffLo 1 0 (by decide) (by decide) (by decide), hoFin 1 0 (by decide) (by decide) (by decide),
     (hSelfPolar wOne hwOneMem 1).1, by dsimp [qMin]; linarith only [hdO.2],
     hOffLo 1 2 (by decide) (by decide) (by decide), hoFin 1 2 (by decide) (by decide) (by decide),
     by dsimp [pMin]; linarith only [hdO.1], (hSelfPolar wOne hwOneMem 3).2⟩
    ⟨hOffLo 2 0 (by decide) (by decide) (by decide), hoFin 2 0 (by decide) (by decide) (by decide),
     hOffLo 2 1 (by decide) (by decide) (by decide), hoFin 2 1 (by decide) (by decide) (by decide),
     (hSelfPolar wTwo hwTwoMem 2).1, by dsimp [qMin]; linarith only [hdTw.2],
     by dsimp [pMin]; linarith only [hdTw.1], (hSelfPolar wTwo hwTwoMem 3).2⟩
    hSumCoupledZ hSumCoupledO hSumCoupledTw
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
    rw [max_eq_left huZero, max_eq_left huTwo,
      max_eq_right (by linarith only [huZero]),
      max_eq_right (by linarith only [huTwo])] at hWidthUpper
    let s : ℝ := u 0 + u 2
    have hWidUnif : 1 ≤ (1 / 2 + aHi * epsMax) * (u 1 + s) + u 3 := by
      dsimp [s]; nlinarith only [hWidthUpper, hAEpsHi, huOnePos, huZero, huTwo]
    have hDetA := hDetBounds.1 huZero huTwo
    dsimp [pMin, qMin, βNeg, rMin] at hDetA hWOneUMinor
    have hSlAOne : 0 ≤ yAFirst * ((1 / 2 + aHi) * s - (1 - aHi) * u 1) :=
      mul_nonneg hyAFirst (by dsimp [s]; linarith only [hTiltUnif])
    have hSlATwo : 0 ≤ yASecond *
        ((1 / 2 - epsLo) * u 1 - (epsLo / 2) * s - (1 / 2 + epsLo) * u 3) :=
      mul_nonneg hyASecond (by dsimp [s]; linarith only [hDirUnif])
    have hScaledDetA := mul_le_mul_of_nonneg_left hDetA hyAThird
    have hScaledMinorA := mul_le_mul_of_nonneg_left hWOneUMinor hyAFourth
    have hTermS := mul_le_mul_of_nonneg_right hAS (show 0 ≤ s by dsimp [s]; linarith only [hSumNonneg])
    have hTermUOne := mul_le_mul_of_nonneg_right hAUOne (le_of_lt huOnePos)
    have hTermUThree := mul_le_mul_of_nonneg_right hAUThree huThree
    have hSId : u 0 + u 1 + u 2 = u 1 + s := by dsimp [s]; ring
    rw [hSId] at hScaledDetA
    linarith only [hWidUnif, hSlAOne, hSlATwo, hScaledDetA, hScaledMinorA,
      hTermS, hTermUOne, hTermUThree, hyASumLtOne]
  · let posSum : ℝ := max (u 0) 0 + max (u 2) 0
    let negSum : ℝ := max (-u 0) 0 + max (-u 2) 0
    have hPosNonneg : 0 ≤ posSum := add_nonneg (le_max_right _ _) (le_max_right _ _)
    have hNegNonneg : 0 ≤ negSum := add_nonneg (le_max_right _ _) (le_max_right _ _)
    have hDecomp : u 0 + u 2 = posSum - negSum := by
      dsimp [posSum, negSum]
      linarith only [coupled_val_eq_posPart_sub_negPart (u 0),
        coupled_val_eq_posPart_sub_negPart (u 2)]
    have hDetB : ((1 - dPFin) * (1 - dQFin) -
          (1 - ((1 - 2 * epsMax) / (1 + 2 * epsMax)) * (1 - dQFin))) * (u 1 + posSum) +
        ((1 - dQFin) ^ 2 -
          (max (1 - ((1 - 2 * epsMax) / (1 + 2 * epsMax)) * (1 - dQFin)) oFin) ^ 2) * u 3 ≤ 1 := by
      by_cases huZero : 0 ≤ u 0
      · have huTwoLe : u 2 ≤ 0 := le_of_not_ge fun huTwo => hBoth ⟨huZero, huTwo⟩
        have hEqPos : u 1 + posSum = u 0 + u 1 := by
          dsimp [posSum]; rw [max_eq_left huZero, max_eq_right huTwoLe]; ring
        have hDB := hDetBounds.2.1 huZero huTwoLe
        dsimp [pMin, qMin, βNeg, rMin] at hDB
        rwa [hEqPos]
      · have huZeroLe : u 0 ≤ 0 := le_of_not_ge huZero
        have huTwo : 0 ≤ u 2 := by linarith only [hSumNonneg, huZeroLe]
        have hEqPos : u 1 + posSum = u 1 + u 2 := by
          dsimp [posSum]; rw [max_eq_right huZeroLe, max_eq_left huTwo]; ring
        have hDB := hDetBounds.2.2 huZeroLe huTwo
        dsimp [pMin, qMin, βNeg, rMin] at hDB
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
    have hScaledDetB := mul_le_mul_of_nonneg_left hDetB hyBFourth
    have hTermNeg := mul_le_mul_of_nonneg_right hBNeg hNegNonneg
    have hTermPos := mul_le_mul_of_nonneg_right hBPos hPosNonneg
    have hTermUOne := mul_le_mul_of_nonneg_right hBUOne (le_of_lt huOnePos)
    have hTermUThree := mul_le_mul_of_nonneg_right hBUThree huThree
    linarith only [hWidUnif, hSlBOne, hSlBTwo, hSlBThree, hScaledDetB,
      hTermNeg, hTermPos, hTermUOne, hTermUThree, hyBFourthLtOne]

/-- Polar refutation on `1 / 48 ≤ eps ≤ 1 / 45` across `4 / 11 ≤ alpha ≤ 1`. -/
theorem not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_forty_eighth_to_forty_fifth
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsLo : (1 / 48 : ℝ) ≤ eps) (hepsHi : eps ≤ (1 / 45 : ℝ))
    (halphaLo : (4 / 11 : ℝ) ≤ alpha) (halphaHi : alpha ≤ 1) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  have hepsPos : 0 < eps := by linarith only [hepsLo]
  by_cases hTwoThirds : (2 / 3 : ℝ) ≤ alpha
  · exact not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_upper_third_fortieth hc
      hepsPos (by linarith only [hepsHi]) hTwoThirds halphaHi
  · by_cases hFiveTwelfths : alpha ≤ (5 / 12 : ℝ)
    · refine not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_coupled_box hc
        (epsLo := 1 / 48) (epsMax := 1 / 45) (aLo := 4 / 11) (aHi := 5 / 12)
        (dPFin := 19 / 500) (dQFin := 1 / 25) (oFin := 39 / 500)
        (sched := [99 / 500, 27 / 250, 17 / 200, 79 / 1000, 39 / 500])
        (yAFirst := 0) (yASecond := 1449 / 5000) (yAThird := 8457 / 10000) (yAFourth := 59 / 400)
        (yBFirst := 1301 / 5000) (yBSecond := 1993 / 2500) (yBThird := 323 / 625) (yBFourth := 9427 / 10000)
        hepsPos hepsLo hepsHi (by norm_num) (by norm_num) (by norm_num) halphaLo hFiveTwelfths
        (by norm_num) (by norm_num) ?_ (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      refine .cons _ _ _ _ _ _ (by norm_num [exactDP]) (by norm_num [exactDQ]) (by norm_num [exactDP, exactDQ]) ?_
      refine .cons _ _ _ _ _ _ (by norm_num [exactDP]) (by norm_num [exactDQ]) (by norm_num [exactDP, exactDQ]) ?_
      refine .cons _ _ _ _ _ _ (by norm_num [exactDP]) (by norm_num [exactDQ]) (by norm_num [exactDP, exactDQ]) ?_
      refine .cons _ _ _ _ _ _ (by norm_num [exactDP]) (by norm_num [exactDQ]) (by norm_num [exactDP, exactDQ]) ?_
      exact .single _ _ _ _ (by norm_num [exactDP]) (by norm_num [exactDQ])
        (by norm_num [exactDP, exactDQ]) (by norm_num [exactDP]) (by norm_num [exactDQ])
        (by norm_num) (by norm_num)
    · by_cases hHalf : alpha ≤ (1 / 2 : ℝ)
      · refine not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_coupled_box hc
          (epsLo := 1 / 48) (epsMax := 1 / 45) (aLo := 5 / 12) (aHi := 1 / 2)
          (dPFin := 7 / 200) (dQFin := 19 / 500) (oFin := 73 / 1000)
          (sched := [199 / 1000, 21 / 200, 81 / 1000, 37 / 500, 73 / 1000])
          (yAFirst := 0) (yASecond := 2949 / 10000) (yAThird := 8327 / 10000) (yAFourth := 187 / 1250)
          (yBFirst := 309 / 1250) (yBSecond := 3787 / 5000) (yBThird := 1239 / 2500) (yBFourth := 593 / 625)
          hepsPos hepsLo hepsHi (by norm_num) (by norm_num) (by norm_num)
          (le_of_not_ge hFiveTwelfths) hHalf (by norm_num) (by norm_num) ?_ (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num)
        refine .cons _ _ _ _ _ _ (by norm_num [exactDP]) (by norm_num [exactDQ]) (by norm_num [exactDP, exactDQ]) ?_
        refine .cons _ _ _ _ _ _ (by norm_num [exactDP]) (by norm_num [exactDQ]) (by norm_num [exactDP, exactDQ]) ?_
        refine .cons _ _ _ _ _ _ (by norm_num [exactDP]) (by norm_num [exactDQ]) (by norm_num [exactDP, exactDQ]) ?_
        refine .cons _ _ _ _ _ _ (by norm_num [exactDP]) (by norm_num [exactDQ]) (by norm_num [exactDP, exactDQ]) ?_
        exact .single _ _ _ _ (by norm_num [exactDP]) (by norm_num [exactDQ])
          (by norm_num [exactDP, exactDQ]) (by norm_num [exactDP]) (by norm_num [exactDQ])
          (by norm_num) (by norm_num)
      · refine not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_coupled_box hc
          (epsLo := 1 / 48) (epsMax := 1 / 45) (aLo := 1 / 2) (aHi := 2 / 3)
          (dPFin := 31 / 1000) (dQFin := 33 / 1000) (oFin := 8 / 125)
          (sched := [201 / 1000, 101 / 1000, 37 / 500, 33 / 500, 8 / 125])
          (yAFirst := 0) (yASecond := 1519 / 5000) (yAThird := 8051 / 10000) (yAFourth := 307 / 2000)
          (yBFirst := 561 / 2500) (yBSecond := 1719 / 2500) (yBThird := 1151 / 2500) (yBFourth := 9573 / 10000)
          hepsPos hepsLo hepsHi (by norm_num) (by norm_num) (by norm_num)
          (le_of_not_ge hHalf) (le_of_not_ge hTwoThirds) (by norm_num) (by norm_num) ?_ (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num)
        refine .cons _ _ _ _ _ _ (by norm_num [exactDP]) (by norm_num [exactDQ]) (by norm_num [exactDP, exactDQ]) ?_
        refine .cons _ _ _ _ _ _ (by norm_num [exactDP]) (by norm_num [exactDQ]) (by norm_num [exactDP, exactDQ]) ?_
        refine .cons _ _ _ _ _ _ (by norm_num [exactDP]) (by norm_num [exactDQ]) (by norm_num [exactDP, exactDQ]) ?_
        refine .cons _ _ _ _ _ _ (by norm_num [exactDP]) (by norm_num [exactDQ]) (by norm_num [exactDP, exactDQ]) ?_
        exact .single _ _ _ _ (by norm_num [exactDP]) (by norm_num [exactDQ])
          (by norm_num [exactDP, exactDQ]) (by norm_num [exactDP]) (by norm_num [exactDQ])
          (by norm_num) (by norm_num)

/-- **Universal Sub-Forty-Fifth `3`-vs-`1` Closure (`0 < eps ≤ 1 / 45`, All `0 ≤ alpha ≤ 1`)**:
Closes `100%` of `[0, 1]` for every `0 < eps ≤ 1 / 45`. -/
theorem coveredBySmallerHomothets_ninety_one_of_threeVsOne_le_forty_fifth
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
    (hepsPos : 0 < eps) (hepsHi : eps ≤ (1 / 45 : ℝ))
    (halphaLo : 0 ≤ alpha) (halphaHi : alpha ≤ 1) :
    CoveredBySmallerHomothets K 91 := by
  by_cases hFortyEighth : eps ≤ (1 / 48 : ℝ)
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_le_forty_eighth
      hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc
      hepsPos hFortyEighth halphaLo halphaHi
  · by_cases hLowAlpha : alpha < (4 / 11 : ℝ)
    · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_diagFace_branch
        hcomp hconv hint hcube ha hLower hcMem hcRel hcUniq hεPos hεCone hc
        hepsPos (by linarith only [hepsHi]) halphaLo halphaHi
        (by
          have hGe : (1 / 48 : ℝ) ≤ eps := le_of_not_ge hFortyEighth
          nlinarith only [hGe, hepsHi, halphaLo, hLowAlpha])
    · exact coveredBySmallerHomothets_ninety_one_of_not_symmetricGroupPolarCertificate
        hcomp hconv hint hcube hMaxDet ha hLower hcMem hc.1 hcRel hcUniq hεPos hεCone
        (fun hSym => not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_forty_eighth_to_forty_fifth
          hc (le_of_not_ge hFortyEighth) hepsHi (not_lt.mp hLowAlpha) halphaHi
          (hasSubcaseTwoBPolarCertificate_of_symmetricGroup hSym))

/-- Polar refutation on `0 < eps ≤ 1 / 36` across `2 / 3 ≤ alpha ≤ 1`. -/
theorem not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_upper_third_thirty_sixth
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps) (hepsHi : eps ≤ (1 / 36 : ℝ))
    (halphaLo : (2 / 3 : ℝ) ≤ alpha) (halphaHi : alpha ≤ 1) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  by_cases hFortieth : eps ≤ (1 / 40 : ℝ)
  · exact not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_upper_third_fortieth hc
      hepsPos hFortieth halphaLo halphaHi
  · by_cases hSevenEighths : (7 / 8 : ℝ) ≤ alpha
    · exact not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_high_alpha_thirty_sixth hc
        hepsPos hepsHi hSevenEighths halphaHi
    · by_cases hThreeQuarters : alpha ≤ (3 / 4 : ℝ)
      · refine not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_coupled_box hc
          (epsLo := 1 / 40) (epsMax := 1 / 36) (aLo := 2 / 3) (aHi := 3 / 4)
          (dPFin := 4 / 125) (dQFin := 7 / 200) (oFin := 67 / 1000)
          (sched := [131 / 500, 7 / 50, 23 / 250, 37 / 500, 67 / 1000])
          (yAFirst := 0) (yASecond := 347 / 1000) (yAThird := 969 / 1250) (yAFourth := 437 / 2500)
          (yBFirst := 2059 / 10000) (yBSecond := 3167 / 5000) (yBThird := 453 / 1000) (yBFourth := 1987 / 2000)
          hepsPos (le_of_not_ge hFortieth) hepsHi (by norm_num) (by norm_num) (by norm_num)
          halphaLo hThreeQuarters (by norm_num) (by norm_num) ?_ (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num)
        refine .cons _ _ _ _ _ _ (by norm_num [exactDP]) (by norm_num [exactDQ]) (by norm_num [exactDP, exactDQ]) ?_
        refine .cons _ _ _ _ _ _ (by norm_num [exactDP]) (by norm_num [exactDQ]) (by norm_num [exactDP, exactDQ]) ?_
        refine .cons _ _ _ _ _ _ (by norm_num [exactDP]) (by norm_num [exactDQ]) (by norm_num [exactDP, exactDQ]) ?_
        refine .cons _ _ _ _ _ _ (by norm_num [exactDP]) (by norm_num [exactDQ]) (by norm_num [exactDP, exactDQ]) ?_
        exact .single _ _ _ _ (by norm_num [exactDP]) (by norm_num [exactDQ])
          (by norm_num [exactDP, exactDQ]) (by norm_num [exactDP]) (by norm_num [exactDQ])
          (by norm_num) (by norm_num)
      · refine not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_coupled_box hc
          (epsLo := 1 / 40) (epsMax := 1 / 36) (aLo := 3 / 4) (aHi := 7 / 8)
          (dPFin := 13 / 500) (dQFin := 29 / 1000) (oFin := 11 / 200)
          (sched := [33 / 125, 17 / 125, 21 / 250, 63 / 1000, 11 / 200])
          (yAFirst := 0) (yASecond := 493 / 1250) (yAThird := 3499 / 5000) (yAFourth := 987 / 5000)
          (yBFirst := 483 / 2500) (yBSecond := 2973 / 5000) (yBThird := 43 / 100) (yBFourth := 2471 / 2500)
          hepsPos (le_of_not_ge hFortieth) hepsHi (by norm_num) (by norm_num) (by norm_num)
          (le_of_not_ge hThreeQuarters) (le_of_not_ge hSevenEighths) (by norm_num) (by norm_num) ?_
          (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num)
        refine .cons _ _ _ _ _ _ (by norm_num [exactDP]) (by norm_num [exactDQ]) (by norm_num [exactDP, exactDQ]) ?_
        refine .cons _ _ _ _ _ _ (by norm_num [exactDP]) (by norm_num [exactDQ]) (by norm_num [exactDP, exactDQ]) ?_
        refine .cons _ _ _ _ _ _ (by norm_num [exactDP]) (by norm_num [exactDQ]) (by norm_num [exactDP, exactDQ]) ?_
        refine .cons _ _ _ _ _ _ (by norm_num [exactDP]) (by norm_num [exactDQ]) (by norm_num [exactDP, exactDQ]) ?_
        exact .single _ _ _ _ (by norm_num [exactDP]) (by norm_num [exactDQ])
          (by norm_num [exactDP, exactDQ]) (by norm_num [exactDP]) (by norm_num [exactDQ])
          (by norm_num) (by norm_num)

/-- Unconditional `H_4 ≤ 91` on `0 < eps ≤ 1 / 36` across `2 / 3 ≤ alpha ≤ 1`. -/
theorem coveredBySmallerHomothets_ninety_one_of_threeVsOne_upper_third_thirty_sixth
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
    (halphaLo : (2 / 3 : ℝ) ≤ alpha) (halphaHi : alpha ≤ 1) :
    CoveredBySmallerHomothets K 91 :=
  coveredBySmallerHomothets_ninety_one_of_not_symmetricGroupPolarCertificate
    hcomp hconv hint hcube hMaxDet ha hLower hcMem hc.1 hcRel hcUniq hεPos hεCone
    (fun hSym => not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_upper_third_thirty_sixth hc
      hepsPos hepsHi halphaLo halphaHi
      (hasSubcaseTwoBPolarCertificate_of_symmetricGroup hSym))

/-- Polar refutation on `0 < eps ≤ 1 / 32` across `7 / 8 ≤ alpha ≤ 1`. -/
theorem not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_high_alpha_thirty_second
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps) (hepsHi : eps ≤ (1 / 32 : ℝ))
    (halphaLo : (7 / 8 : ℝ) ≤ alpha) (halphaHi : alpha ≤ 1) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  by_cases hThirtySixth : eps ≤ (1 / 36 : ℝ)
  · exact not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_high_alpha_thirty_sixth hc
      hepsPos hThirtySixth halphaLo halphaHi
  · by_cases hFifteenSixteenths : (15 / 16 : ℝ) ≤ alpha
    · exact not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_top_alpha_thirty_second hc
        hepsPos hepsHi hFifteenSixteenths halphaHi
    · refine not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_coupled_box hc
        (epsLo := 1 / 36) (epsMax := 1 / 32) (aLo := 7 / 8) (aHi := 15 / 16)
        (dPFin := 33 / 2000) (dQFin := 37 / 2000) (oFin := 7 / 200)
        (sched := [61 / 200, 83 / 500, 193 / 2000, 63 / 1000, 93 / 2000, 77 / 2000, 7 / 200])
        (yAFirst := 0) (yASecond := 2211 / 5000) (yAThird := 3113 / 5000) (yAFourth := 1093 / 5000)
        (yBFirst := 23 / 125) (yBSecond := 5677 / 10000) (yBThird := 4181 / 10000) (yBFourth := 9759 / 10000)
        hepsPos (le_of_not_ge hThirtySixth) hepsHi (by norm_num) (by norm_num) (by norm_num)
        halphaLo (le_of_not_ge hFifteenSixteenths) (by norm_num) (by norm_num) ?_ (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      refine .cons _ _ _ _ _ _ (by norm_num [exactDP]) (by norm_num [exactDQ]) (by norm_num [exactDP, exactDQ]) ?_
      refine .cons _ _ _ _ _ _ (by norm_num [exactDP]) (by norm_num [exactDQ]) (by norm_num [exactDP, exactDQ]) ?_
      refine .cons _ _ _ _ _ _ (by norm_num [exactDP]) (by norm_num [exactDQ]) (by norm_num [exactDP, exactDQ]) ?_
      refine .cons _ _ _ _ _ _ (by norm_num [exactDP]) (by norm_num [exactDQ]) (by norm_num [exactDP, exactDQ]) ?_
      refine .cons _ _ _ _ _ _ (by norm_num [exactDP]) (by norm_num [exactDQ]) (by norm_num [exactDP, exactDQ]) ?_
      refine .cons _ _ _ _ _ _ (by norm_num [exactDP]) (by norm_num [exactDQ]) (by norm_num [exactDP, exactDQ]) ?_
      exact .single _ _ _ _ (by norm_num [exactDP]) (by norm_num [exactDQ])
        (by norm_num [exactDP, exactDQ]) (by norm_num [exactDP]) (by norm_num [exactDQ])
        (by norm_num) (by norm_num)

/-- Unconditional `H_4 ≤ 91` on `0 < eps ≤ 1 / 32` across `7 / 8 ≤ alpha ≤ 1`. -/
theorem coveredBySmallerHomothets_ninety_one_of_threeVsOne_high_alpha_thirty_second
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
    (halphaLo : (7 / 8 : ℝ) ≤ alpha) (halphaHi : alpha ≤ 1) :
    CoveredBySmallerHomothets K 91 :=
  coveredBySmallerHomothets_ninety_one_of_not_symmetricGroupPolarCertificate
    hcomp hconv hint hcube hMaxDet ha hLower hcMem hc.1 hcRel hcUniq hεPos hεCone
    (fun hSym => not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_high_alpha_thirty_second hc
      hepsPos hepsHi halphaLo halphaHi
      (hasSubcaseTwoBPolarCertificate_of_symmetricGroup hSym))

/-- Polar refutation on `0 < eps ≤ 1 / 29` across `15 / 16 ≤ alpha ≤ 1`. -/
theorem not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_top_alpha_twenty_ninth
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps) (hepsHi : eps ≤ (1 / 29 : ℝ))
    (halphaLo : (15 / 16 : ℝ) ≤ alpha) (halphaHi : alpha ≤ 1) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  by_cases hThirtySecond : eps ≤ (1 / 32 : ℝ)
  · exact not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_top_alpha_thirty_second hc
      hepsPos hThirtySecond halphaLo halphaHi
  · refine not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_coupled_box hc
      (epsLo := 1 / 32) (epsMax := 1 / 29) (aLo := 15 / 16) (aHi := 1)
      (dPFin := 11 / 800) (dQFin := 31 / 2000) (oFin := 29 / 1000)
      (sched := [1383 / 4000, 409 / 2000, 49 / 400, 61 / 800, 203 / 4000, 147 / 4000, 29 / 1000])
      (yAFirst := 0) (yASecond := 229 / 500) (yAThird := 377 / 625) (yAFourth := 2249 / 10000)
      (yBFirst := 87 / 500) (yBSecond := 1347 / 2500) (yBThird := 4123 / 10000) (yBFourth := 1969 / 2000)
      hepsPos (le_of_not_ge hThirtySecond) hepsHi (by norm_num) (by norm_num) (by norm_num)
      halphaLo halphaHi le_rfl (by norm_num) ?_ (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    refine .cons _ _ _ _ _ _ (by norm_num [exactDP]) (by norm_num [exactDQ]) (by norm_num [exactDP, exactDQ]) ?_
    refine .cons _ _ _ _ _ _ (by norm_num [exactDP]) (by norm_num [exactDQ]) (by norm_num [exactDP, exactDQ]) ?_
    refine .cons _ _ _ _ _ _ (by norm_num [exactDP]) (by norm_num [exactDQ]) (by norm_num [exactDP, exactDQ]) ?_
    refine .cons _ _ _ _ _ _ (by norm_num [exactDP]) (by norm_num [exactDQ]) (by norm_num [exactDP, exactDQ]) ?_
    refine .cons _ _ _ _ _ _ (by norm_num [exactDP]) (by norm_num [exactDQ]) (by norm_num [exactDP, exactDQ]) ?_
    refine .cons _ _ _ _ _ _ (by norm_num [exactDP]) (by norm_num [exactDQ]) (by norm_num [exactDP, exactDQ]) ?_
    exact .single _ _ _ _ (by norm_num [exactDP]) (by norm_num [exactDQ])
      (by norm_num [exactDP, exactDQ]) (by norm_num [exactDP]) (by norm_num [exactDQ])
      (by norm_num) (by norm_num)

/-- Unconditional `H_4 ≤ 91` on `0 < eps ≤ 1 / 29` across `15 / 16 ≤ alpha ≤ 1`. -/
theorem coveredBySmallerHomothets_ninety_one_of_threeVsOne_top_alpha_twenty_ninth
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
    (hepsPos : 0 < eps) (hepsHi : eps ≤ (1 / 29 : ℝ))
    (halphaLo : (15 / 16 : ℝ) ≤ alpha) (halphaHi : alpha ≤ 1) :
    CoveredBySmallerHomothets K 91 :=
  coveredBySmallerHomothets_ninety_one_of_not_symmetricGroupPolarCertificate
    hcomp hconv hint hcube hMaxDet ha hLower hcMem hc.1 hcRel hcUniq hεPos hεCone
    (fun hSym => not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_top_alpha_twenty_ninth hc
      hepsPos hepsHi halphaLo halphaHi
      (hasSubcaseTwoBPolarCertificate_of_symmetricGroup hSym))

/-- **Unified `3`-vs-`1` Coupled-Staircase & Near-Eighth Master Covering Theorem**:
Compresses the open `3`-vs-`1` region in `(0, 1 / 2) × [0, 1]` to the sub-eighth interior
`1 / 45 < eps ≤ 1 / 8 - 1 / 2147483648` outside the closed staircase strips
`(0, 1 / 36] × [2 / 3, 1]`, `(0, 1 / 32] × [7 / 8, 1]`, `(0, 1 / 29] × [15 / 16, 1]`,
and the critical lower `diagFace` boundary arc `[255 / 2048, 1 / 8]`. -/
theorem coveredBySmallerHomothets_ninety_one_of_threeVsOne_coupled_master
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
      eps ≤ (1 / 45 : ℝ) ∨
      (eps ≤ (1 / 36 : ℝ) ∧ (2 / 3 : ℝ) ≤ alpha) ∨
      (eps ≤ (1 / 32 : ℝ) ∧ (7 / 8 : ℝ) ≤ alpha) ∨
      (eps ≤ (1 / 29 : ℝ) ∧ (15 / 16 : ℝ) ≤ alpha) ∨
      ((255 / 2048 : ℝ) ≤ eps ∧ eps ≤ (1 / 8 : ℝ) ∧ alpha = 1 / (3 - 12 * eps)) ∨
      ((1 / 8 : ℝ) - (1 / 2147483648 : ℝ) < eps ∧ eps ≤ (1 / 8 : ℝ)) ∨
      (1 / 8 : ℝ) ≤ eps ∨
      alpha * (3 - 12 * eps) < 1 ∨
      1 < 6 * eps + 4 * alpha * eps * (1 - 2 * eps)) :
    CoveredBySmallerHomothets K 91 := by
  rcases hRegime with hFortyFifth | ⟨hThirtySixth, hTwoThirds⟩ | ⟨hThirtySecond, hSevenEighths⟩ |
      ⟨hTwentyNinth, hFifteenSixteenths⟩ | ⟨hArcLo, hArcHi, hArcEq⟩ | ⟨hNearLo, hNearHi⟩ |
      hGeEighth | hDF | hAF
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_le_forty_fifth
      hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc
      hepsPos hFortyFifth halphaLo halphaHi
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_upper_third_thirty_sixth
      hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc
      hepsPos hThirtySixth hTwoThirds halphaHi
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_high_alpha_thirty_second
      hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc
      hepsPos hThirtySecond hSevenEighths halphaHi
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_top_alpha_twenty_ninth
      hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc
      hepsPos hTwentyNinth hFifteenSixteenths halphaHi
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_critical_diagFace_curve
      hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc
      hArcLo hArcHi hArcEq
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_near_eighth_band
      hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc
      hNearLo hNearHi halphaLo halphaHi
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_outside_window
      hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc
      hepsPos hepsHi halphaLo halphaHi (Or.inr (Or.inl hGeEighth))
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_outside_window
      hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc
      hepsPos hepsHi halphaLo halphaHi (Or.inr (Or.inr (Or.inl hDF)))
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_outside_window
      hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc
      hepsPos hepsHi halphaLo halphaHi (Or.inr (Or.inr (Or.inr (Or.inl hAF))))

end

end TruthMines.HadwigerCoveringFourDim
