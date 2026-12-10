import TruthMines.HadwigerCoveringFourDim.InnerRingThreeMinorAndGeneralOrthotopeBalls

/-!
# Three-Hub Total-Sum Coupled Contraction and Seven-Tier `3`-vs-`1` Staircase up to `eps ≤ 1 / 15`

Building on `InnerRingThreeMinorAndGeneralOrthotopeBalls.lean`, this module combines four coupled
mechanisms to dramatically expand the analytic polar refutation locus on the `3`-vs-`1` cone:

1. **Three-Hub Total-Sum Coupled Contraction (`totalOffDiagPosSum` + `TotalSumScheduleValid`)**:
   Summing `threeVsOne_hub_deficit_eq` across all three hubs `i ∈ {0, 1, 2}` and all six ordered
   off-diagonal `2 × 2` minors proves `(1 - dP) * totalOffDiagPosSum w ≤ 2 * totExactDAll`,
   contracting the `6`-entry positive off-diagonal sum roughly `3×` faster than single-row
   iteration while feeding `totRowCap = min initCap (min (2 * oCur) sCur)` back into `(dP, dQ)`.
2. **Coupled Lower-Bound Sharpening of `βNeg`**:
   Combines `(w i k + w i m) ≥ -(1 - aLo) / (1 + aLo)` with `w i m ≤ oFin` to sharpen the negative
   off-diagonal hub bound from `-(1 - rMin * qMin)` to
   `-min (1 - rMin * qMin) ((1 - aLo) / (1 + aLo) + oFin)`.
3. **Blocker Inner-Ring `2 × 2` and `3 × 3` `u_3`-Free Determinant Bounds**:
   Integrates `rMin * (u 0 + u 2) ≤ 1`, `rMin * u 1 + (rMin / 2) * (u 0 + u 2) ≤ 1`,
   `rMin * (u 1 + posSum) ≤ 1`, and the `u_3`-eliminating `3 × 3` inner-ring determinant
   `(rMin ^ 2 - dMax) * (u 0 + u 2) + (rMin ^ 2 - dMax ^ 2) * u 1 ≤ 1`.
4. **Seven-Tier `3`-vs-`1` Staircase & Unified Master Covering Theorem (`H_4 ≤ 91`)**:
   - `0 < eps ≤ 1 / 44` across **all** `0 ≤ alpha ≤ 1`;
   - `0 < eps ≤ 1 / 34` across `2 / 3 ≤ alpha ≤ 1`;
   - `0 < eps ≤ 1 / 30` across `7 / 8 ≤ alpha ≤ 1`;
   - `0 < eps ≤ 1 / 26` across `15 / 16 ≤ alpha ≤ 1`;
   - `0 < eps ≤ 1 / 21` across `31 / 32 ≤ alpha ≤ 1`;
   - `0 < eps ≤ 1 / 16` across `63 / 64 ≤ alpha ≤ 1`;
   - `0 < eps ≤ 1 / 15` across `127 / 128 ≤ alpha ≤ 1`.
-/

set_option autoImplicit false

namespace TruthMines.HadwigerCoveringFourDim

open scoped BigOperators Matrix

noncomputable section

/-! ## Section 1: Three-Hub Total-Sum Coupled Contraction Engine -/

private lemma tot_val_eq_posPart_sub_negPart (x : ℝ) : x = max x 0 - max (-x) 0 := by
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx, max_eq_right (by linarith only [hx])]; ring
  · rw [max_eq_right hx, max_eq_left (by linarith only [hx])]; ring

private lemma tot_twoByTwo_minor_abs_le_one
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
      | ⟨0, _⟩ => hu | ⟨1, _⟩ => hv | ⟨2, _⟩ => hBasis kA | ⟨3, _⟩ => hBasis kB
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

private def totalOffDiagPosSum (w : Fin 4 → (Fin 4 → ℝ)) : ℝ :=
  max (w 0 1) 0 + max (w 0 2) 0 +
  max (w 1 0) 0 + max (w 1 2) 0 +
  max (w 2 0) 0 + max (w 2 1) 0

def totRowCap (epsMax oCur sCur : ℝ) : ℝ :=
  min ((1 + 2 * epsMax) / (1 - 2 * epsMax)) (min (2 * oCur) sCur)

def totExactDP (epsLo epsMax aLo aHi rCap : ℝ) : ℝ :=
  (max ((1 - aLo) + (1 + aLo) * rCap) ((1 - aHi) + (1 + aHi) * rCap) * epsMax) / (1 / 2 + epsLo)

def totExactDQ (epsMax aLo aHi rCap : ℝ) : ℝ :=
  (max ((1 - aLo) + (1 + aLo) * rCap) ((1 - aHi) + (1 + aHi) * rCap) * epsMax) / (1 / 2 - aHi * epsMax)

def totExactDAll (epsMax aLo aHi sCur : ℝ) : ℝ :=
  (max (3 * (1 - aLo) + (1 + aLo) * sCur) (3 * (1 - aHi) + (1 + aHi) * sCur) * epsMax) /
    (1 / 2 - aHi * epsMax)

private lemma tot_hub_coupled_sum_lower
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

private lemma tot_cofactor_main_three_ge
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

private lemma tot_twoVar_coupled_det_bounds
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
      · exact tot_cofactor_main_three_ge hpMinLo hqMinLo hqMinHi hoFinLo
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
      · have hC := tot_cofactor_main_three_ge (qj := -wZero 0) (qm := -wTwo 2)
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
      · have hC := tot_cofactor_main_three_ge (qj := -wZero 0) (qm := -wOne 1)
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

private lemma tot_row_sum_le_cap
    {w : Fin 4 → (Fin 4 → ℝ)} {epsMax oCur sCur : ℝ}
    (hInit : ∀ i : Fin 4, i ≠ 3 →
      (∑ k ∈ (Finset.univ.erase (3 : Fin 4)).erase i, w i k) ≤
        (1 + 2 * epsMax) / (1 - 2 * epsMax))
    (ho : ∀ i k : Fin 4, i ≠ 3 → k ≠ 3 → k ≠ i → w i k ≤ oCur)
    (hs : totalOffDiagPosSum w ≤ sCur) :
    ∀ i : Fin 4, i ≠ 3 →
      (∑ k ∈ (Finset.univ.erase (3 : Fin 4)).erase i, w i k) ≤ totRowCap epsMax oCur sCur := by
  intro i hi
  refine le_min (hInit i hi) (le_min ?_ ?_)
  · fin_cases i <;> dsimp at hi ⊢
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
  · dsimp [totalOffDiagPosSum] at hs
    have hNN : ∀ a b : Fin 4, 0 ≤ max (w a b) 0 := fun _ _ => le_max_right _ _
    have hLe : ∀ a b : Fin 4, w a b ≤ max (w a b) 0 := fun _ _ => le_max_left _ _
    fin_cases i <;> dsimp at hi ⊢
    · have hSet : (Finset.univ.erase (3 : Fin 4)).erase 0 = {1, 2} := by decide
      rw [hSet, Finset.sum_pair (by decide)]
      linarith only [hs, hLe 0 1, hLe 0 2, hNN 1 0, hNN 1 2, hNN 2 0, hNN 2 1]
    · have hSet : (Finset.univ.erase (3 : Fin 4)).erase 1 = {0, 2} := by decide
      rw [hSet, Finset.sum_pair (by decide)]
      linarith only [hs, hLe 1 0, hLe 1 2, hNN 0 1, hNN 0 2, hNN 2 0, hNN 2 1]
    · have hSet : (Finset.univ.erase (3 : Fin 4)).erase 2 = {0, 1} := by decide
      rw [hSet, Finset.sum_pair (by decide)]
      linarith only [hs, hLe 2 0, hLe 2 1, hNN 0 1, hNN 0 2, hNN 1 0, hNN 1 2]
    · exact False.elim (hi rfl)

private lemma threeVsOne_totalSum_pinching_step
    {PointPool PolarPool : Set (Fin 4 → ℝ)} {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    {epsLo epsMax aLo aHi oCur sCur oNew sNew : ℝ}
    (hepsPos : 0 < eps) (hepsLo : epsLo ≤ eps) (hepsHi : eps ≤ epsMax)
    (hEpsLoNonneg : 0 ≤ epsLo)
    (halphaLo : aLo ≤ alpha) (halphaHi : alpha ≤ aHi) (haLoNonneg : 0 ≤ aLo)
    (_haHiLeOne : aHi ≤ 1)
    (hHalfQPos : 0 < 1 / 2 - aHi * epsMax)
    (hPMinPos : 0 < 1 - totExactDP epsLo epsMax aLo aHi (totRowCap epsMax oCur sCur))
    (hQMinPos : 0 < 1 - totExactDQ epsMax aLo aHi (totRowCap epsMax oCur sCur))
    (hMinorStep :
      totExactDP epsLo epsMax aLo aHi (totRowCap epsMax oCur sCur) +
        totExactDQ epsMax aLo aHi (totRowCap epsMax oCur sCur) -
        totExactDP epsLo epsMax aLo aHi (totRowCap epsMax oCur sCur) *
          totExactDQ epsMax aLo aHi (totRowCap epsMax oCur sCur) ≤
        (1 - totExactDP epsLo epsMax aLo aHi (totRowCap epsMax oCur sCur)) * oNew)
    (hSumStep :
      2 * totExactDAll epsMax aLo aHi sCur ≤
        (1 - totExactDP epsLo epsMax aLo aHi (totRowCap epsMax oCur sCur)) * sNew)
    (hChords : ∀ r : Fin 4, c r ∈ PointPool ∧ c r - stdBasis r ∈ PointPool)
    (hPolar : ∀ v ∈ PolarPool, ∀ x ∈ PointPool, ∀ y ∈ PointPool,
      |∑ r : Fin 4, v r * (x r - y r)| ≤ 1)
    (hMaxDet : ∀ wTuple : Fin 4 → (Fin 4 → ℝ), (∀ r, wTuple r ∈ PolarPool) →
      |(Matrix.of wTuple).det| ≤ 1)
    (hBasis : ∀ r : Fin 4, stdBasis r ∈ PolarPool)
    {w : Fin 4 → (Fin 4 → ℝ)}
    (hwMem : ∀ i : Fin 4, i ≠ 3 → w i ∈ PolarPool)
    (hwEq : ∀ i : Fin 4, i ≠ 3 → (∑ r : Fin 4, w i r * (c 3 r - c i r)) = 1)
    (hInit : ∀ i : Fin 4, i ≠ 3 →
      (∑ k ∈ (Finset.univ.erase (3 : Fin 4)).erase i, w i k) ≤
        (1 + 2 * epsMax) / (1 - 2 * epsMax))
    (hoCur : ∀ i k : Fin 4, i ≠ 3 → k ≠ 3 → k ≠ i → w i k ≤ oCur)
    (hsCur : totalOffDiagPosSum w ≤ sCur) :
    (∀ i : Fin 4, i ≠ 3 →
      1 - (w i) 3 ≤ totExactDP epsLo epsMax aLo aHi (totRowCap epsMax oCur sCur) ∧
      1 + (w i) i ≤ totExactDQ epsMax aLo aHi (totRowCap epsMax oCur sCur)) ∧
    (∀ i k : Fin 4, i ≠ 3 → k ≠ 3 → k ≠ i → (w i) k ≤ oNew) ∧
    totalOffDiagPosSum w ≤ sNew := by
  let rCap : ℝ := totRowCap epsMax oCur sCur
  let dP : ℝ := totExactDP epsLo epsMax aLo aHi rCap
  let dQ : ℝ := totExactDQ epsMax aLo aHi rCap
  change 0 < 1 - dP at hPMinPos
  change 0 < 1 - dQ at hQMinPos
  change dP + dQ - dP * dQ ≤ (1 - dP) * oNew at hMinorStep
  change 2 * totExactDAll epsMax aLo aHi sCur ≤ (1 - dP) * sNew at hSumStep
  have hRowCap := tot_row_sum_le_cap hInit hoCur hsCur
  have hSelf : ∀ i : Fin 4, i ≠ 3 → -1 ≤ (w i) i ∧ (w i) i ≤ 1 ∧ (w i) 3 ≤ 1 := by
    intro i hi
    have hAbs := polar_coord_abs_le_one hChords hPolar (hwMem i hi)
    exact ⟨(abs_le.mp (hAbs i)).1, (abs_le.mp (hAbs i)).2, (abs_le.mp (hAbs 3)).2⟩
  have hHalfPPos : 0 < 1 / 2 + epsLo := by linarith only [hEpsLoNonneg]
  have hAlphaNonneg : 0 ≤ alpha := le_trans haLoNonneg halphaLo
  have hEpsMaxNonneg : 0 ≤ epsMax := le_trans (le_of_lt hepsPos) hepsHi
  have hdStep : ∀ i : Fin 4, i ≠ 3 → 1 - (w i) 3 ≤ dP ∧ 1 + (w i) i ≤ dQ := by
    intro i hi
    have hDef := threeVsOne_hub_deficit_eq hc hi (hwEq i hi)
    have hSLe : (∑ k ∈ (Finset.univ.erase (3 : Fin 4)).erase i, (w i) k) ≤ rCap := hRowCap i hi
    have hRhsLe : (1 - alpha) * eps +
        (1 + alpha) * eps * ∑ k ∈ (Finset.univ.erase (3 : Fin 4)).erase i, (w i) k ≤
        ((1 - alpha) + (1 + alpha) * rCap) * eps := by
      have hFac : 0 ≤ (1 + alpha) * eps :=
        mul_nonneg (by linarith only [hAlphaNonneg]) (le_of_lt hepsPos)
      nlinarith only [hFac, hSLe]
    have hLinAlpha : (1 - alpha) + (1 + alpha) * rCap ≤
        max ((1 - aLo) + (1 + aLo) * rCap) ((1 - aHi) + (1 + aHi) * rCap) := by
      by_cases hSlope : 0 ≤ rCap - 1
      · exact le_trans (by nlinarith only [hSlope, halphaHi]) (le_max_right _ _)
      · exact le_trans (by nlinarith only [hSlope, halphaLo]) (le_max_left _ _)
    have hPNonneg : 0 ≤ 1 - (w i) 3 := by linarith only [(hSelf i hi).2.2]
    have hQNonneg : 0 ≤ 1 + (w i) i := by linarith only [(hSelf i hi).1]
    have hHalfCurQ : 0 ≤ 1 / 2 - alpha * eps := by
      nlinarith only [hepsPos, hepsHi, hAlphaNonneg, halphaHi, hHalfQPos]
    have hLhsNonneg : 0 ≤ (1 / 2 + eps) * (1 - (w i) 3) + (1 / 2 - alpha * eps) * (1 + (w i) i) :=
      add_nonneg (mul_nonneg (by linarith only [hepsPos]) hPNonneg) (mul_nonneg hHalfCurQ hQNonneg)
    have hMaxNonneg : 0 ≤ max ((1 - aLo) + (1 + aLo) * rCap) ((1 - aHi) + (1 + aHi) * rCap) :=
      le_trans (nonneg_of_mul_nonneg_left (by linarith only [hLhsNonneg, hDef, hRhsLe]) hepsPos)
        hLinAlpha
    have hEpsProdLe : ((1 - alpha) + (1 + alpha) * rCap) * eps ≤
        max ((1 - aLo) + (1 + aLo) * rCap) ((1 - aHi) + (1 + aHi) * rCap) * epsMax :=
      le_trans (mul_le_mul_of_nonneg_right hLinAlpha (le_of_lt hepsPos))
        (mul_le_mul_of_nonneg_left hepsHi hMaxNonneg)
    have hEqP : (1 / 2 + epsLo) * dP =
        max ((1 - aLo) + (1 + aLo) * rCap) ((1 - aHi) + (1 + aHi) * rCap) * epsMax := by
      dsimp [dP, totExactDP]; exact mul_div_cancel₀ _ (ne_of_gt hHalfPPos)
    have hEqQ : (1 / 2 - aHi * epsMax) * dQ =
        max ((1 - aLo) + (1 + aLo) * rCap) ((1 - aHi) + (1 + aHi) * rCap) * epsMax := by
      dsimp [dQ, totExactDQ]; exact mul_div_cancel₀ _ (ne_of_gt hHalfQPos)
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
    exact ⟨le_of_mul_le_mul_left (by linarith only [hPLower, hDef, hRhsLe, hEpsProdLe, hEqP]) hHalfPPos,
           le_of_mul_le_mul_left (by linarith only [hQLower, hDef, hRhsLe, hEpsProdLe, hEqQ]) hHalfQPos⟩
  have hPairPosLe : ∀ i k : Fin 4, i ≠ 3 → k ≠ 3 → k ≠ i →
      (1 - dP) * max ((w i) k) 0 ≤ (1 - (w i) 3) + (1 + (w k) k) ∧ (w i) k ≤ oNew := by
    intro i k hi hk hik
    have hMinor := (abs_le.mp (tot_twoByTwo_minor_abs_le_one hMaxDet hBasis
      (hwMem i hi) (hwMem k hk) hk.symm)).1
    have hPNonneg : 0 ≤ 1 - (w i) 3 := by linarith only [(hSelf i hi).2.2]
    have hQNonneg : 0 ≤ 1 + (w k) k := by linarith only [(hSelf k hk).1]
    have hMainProd : (1 - dP) * (1 - dQ) ≤ (w i) 3 * (-(w k) k) :=
      mul_le_mul (by linarith only [(hdStep i hi).1]) (by linarith only [(hdStep k hk).2])
        (le_of_lt hQMinPos) (by linarith only [(hdStep i hi).1, hPMinPos])
    have hOneSubProd : 1 - (w i) 3 * (-(w k) k) ≤ (1 - (w i) 3) + (1 + (w k) k) := by
      have hId : ((1 - (w i) 3) + (1 + (w k) k)) - (1 - (w i) 3 * (-(w k) k)) =
          (1 - (w i) 3) * (1 + (w k) k) := by ring
      have hProd : 0 ≤ (1 - (w i) 3) * (1 + (w k) k) := mul_nonneg hPNonneg hQNonneg
      linarith only [hId, hProd]
    by_cases hPos : 0 ≤ (w i) k
    · have hMul : (1 - dP) * (w i) k ≤ (w k) 3 * (w i) k :=
        mul_le_mul_of_nonneg_right (by linarith only [(hdStep k hk).1]) hPos
      have hMaxEq : max ((w i) k) 0 = (w i) k := max_eq_left hPos
      have hUpper : (1 - dP) * (w i) k ≤ (1 - dP) * oNew := by
        linarith [show (1 - dP) * (1 - dQ) = 1 - (dP + dQ - dP * dQ) by ring,
          hMinor, hMainProd, hMul, hMinorStep]
      exact ⟨by rw [hMaxEq]; linarith only [hMinor, hMul, hOneSubProd],
             le_of_mul_le_mul_left hUpper hPMinPos⟩
    · have hMaxEq : max ((w i) k) 0 = 0 := max_eq_right (le_of_lt (not_le.mp hPos))
      have hoNonneg : 0 ≤ oNew := by
        have hdPNonneg : 0 ≤ dP := by linarith only [(hdStep i hi).1, (hSelf i hi).2.2]
        have hdQNonneg : 0 ≤ dQ := by linarith only [(hdStep i hi).2, (hSelf i hi).1]
        have hLhsNonneg : 0 ≤ dP + dQ - dP * dQ := by
          have hId : dP + dQ - dP * dQ = dP * (1 - dQ) + dQ := by ring
          nlinarith only [hId, hdPNonneg, hdQNonneg, hQMinPos]
        exact nonneg_of_mul_nonneg_right (le_trans hLhsNonneg hMinorStep) hPMinPos
      exact ⟨by rw [hMaxEq, mul_zero]; linarith only [hPNonneg, hQNonneg],
             by linarith only [not_le.mp hPos, hoNonneg]⟩
  refine ⟨hdStep, fun i k hi hk hik => (hPairPosLe i k hi hk hik).2, ?_⟩
  have hDefZero := threeVsOne_hub_deficit_eq hc (i := 0) (by decide) (hwEq 0 (by decide))
  have hDefOne := threeVsOne_hub_deficit_eq hc (i := 1) (by decide) (hwEq 1 (by decide))
  have hDefTwo := threeVsOne_hub_deficit_eq hc (i := 2) (by decide) (hwEq 2 (by decide))
  have hSetZ : (Finset.univ.erase (3 : Fin 4)).erase 0 = {1, 2} := by decide
  have hSetO : (Finset.univ.erase (3 : Fin 4)).erase 1 = {0, 2} := by decide
  have hSetTw : (Finset.univ.erase (3 : Fin 4)).erase 2 = {0, 1} := by decide
  rw [hSetZ, Finset.sum_pair (by decide)] at hDefZero
  rw [hSetO, Finset.sum_pair (by decide)] at hDefOne
  rw [hSetTw, Finset.sum_pair (by decide)] at hDefTwo
  let dSum : ℝ := (1 - w 0 3) + (1 - w 1 3) + (1 - w 2 3) +
    (1 + w 0 0) + (1 + w 1 1) + (1 + w 2 2)
  have hPSumNonneg : 0 ≤ (1 - w 0 3) + (1 - w 1 3) + (1 - w 2 3) := by
    linarith only [(hSelf 0 (by decide)).2.2, (hSelf 1 (by decide)).2.2, (hSelf 2 (by decide)).2.2]
  have hQSumNonneg : 0 ≤ (1 + w 0 0) + (1 + w 1 1) + (1 + w 2 2) := by
    linarith only [(hSelf 0 (by decide)).1, (hSelf 1 (by decide)).1, (hSelf 2 (by decide)).1]
  have hRawOffLePos : w 0 1 + w 0 2 + w 1 0 + w 1 2 + w 2 0 + w 2 1 ≤ sCur := by
    dsimp [totalOffDiagPosSum] at hsCur
    linarith only [hsCur, le_max_left (w 0 1) 0, le_max_left (w 0 2) 0,
      le_max_left (w 1 0) 0, le_max_left (w 1 2) 0,
      le_max_left (w 2 0) 0, le_max_left (w 2 1) 0]
  have hTotalDefLe : (1 / 2 - aHi * epsMax) * dSum ≤
      (3 * (1 - alpha) + (1 + alpha) * sCur) * eps := by
    have hWLoP : 1 / 2 - aHi * epsMax ≤ 1 / 2 + eps := by
      have hAE : 0 ≤ aHi * epsMax :=
        mul_nonneg (le_trans haLoNonneg (le_trans halphaLo halphaHi)) hEpsMaxNonneg
      linarith only [hepsPos, hAE]
    have hWLoQ : 1 / 2 - aHi * epsMax ≤ 1 / 2 - alpha * eps := by
      nlinarith only [hepsPos, hepsHi, hAlphaNonneg, halphaHi]
    have hMP := mul_le_mul_of_nonneg_right hWLoP hPSumNonneg
    have hMQ := mul_le_mul_of_nonneg_right hWLoQ hQSumNonneg
    have hFac : 0 ≤ (1 + alpha) * eps :=
      mul_nonneg (by linarith only [hAlphaNonneg]) (le_of_lt hepsPos)
    have hMRhs := mul_le_mul_of_nonneg_left hRawOffLePos hFac
    dsimp [dSum]
    linarith only [hDefZero, hDefOne, hDefTwo, hMP, hMQ, hMRhs]
  have hLinThree : 3 * (1 - alpha) + (1 + alpha) * sCur ≤
      max (3 * (1 - aLo) + (1 + aLo) * sCur) (3 * (1 - aHi) + (1 + aHi) * sCur) := by
    by_cases hSlope : 0 ≤ sCur - 3
    · exact le_trans (by nlinarith only [hSlope, halphaHi]) (le_max_right _ _)
    · exact le_trans (by nlinarith only [hSlope, halphaLo]) (le_max_left _ _)
  have hDSumNonneg : 0 ≤ dSum := by dsimp [dSum]; linarith only [hPSumNonneg, hQSumNonneg]
  have hMaxThreeNonneg : 0 ≤ max (3 * (1 - aLo) + (1 + aLo) * sCur)
      (3 * (1 - aHi) + (1 + aHi) * sCur) := by
    have hLhsNN := mul_nonneg (le_of_lt hHalfQPos) hDSumNonneg
    exact le_trans (nonneg_of_mul_nonneg_left (le_trans hLhsNN hTotalDefLe) hepsPos) hLinThree
  have hDSumLe : dSum ≤ totExactDAll epsMax aLo aHi sCur := by
    have hEqAll : (1 / 2 - aHi * epsMax) * totExactDAll epsMax aLo aHi sCur =
        max (3 * (1 - aLo) + (1 + aLo) * sCur) (3 * (1 - aHi) + (1 + aHi) * sCur) * epsMax := by
      dsimp [totExactDAll]; exact mul_div_cancel₀ _ (ne_of_gt hHalfQPos)
    have hProdLe : (3 * (1 - alpha) + (1 + alpha) * sCur) * eps ≤
        max (3 * (1 - aLo) + (1 + aLo) * sCur) (3 * (1 - aHi) + (1 + aHi) * sCur) * epsMax :=
      le_trans (mul_le_mul_of_nonneg_right hLinThree (le_of_lt hepsPos))
        (mul_le_mul_of_nonneg_left hepsHi hMaxThreeNonneg)
    exact le_of_mul_le_mul_left (by linarith only [hTotalDefLe, hProdLe, hEqAll]) hHalfQPos
  have hSixSum : (1 - dP) * totalOffDiagPosSum w ≤ 2 * dSum := by
    dsimp [totalOffDiagPosSum, dSum]
    linarith only [(hPairPosLe 0 1 (by decide) (by decide) (by decide)).1,
      (hPairPosLe 0 2 (by decide) (by decide) (by decide)).1,
      (hPairPosLe 1 0 (by decide) (by decide) (by decide)).1,
      (hPairPosLe 1 2 (by decide) (by decide) (by decide)).1,
      (hPairPosLe 2 0 (by decide) (by decide) (by decide)).1,
      (hPairPosLe 2 1 (by decide) (by decide) (by decide)).1]
  exact le_of_mul_le_mul_left (by linarith only [hSixSum, hDSumLe, hSumStep]) hPMinPos

inductive TotalSumScheduleValid (epsLo epsMax aLo aHi : ℝ) :
    ℝ → ℝ → List (ℝ × ℝ) → ℝ → ℝ → ℝ → ℝ → Prop
  | single (oCur sCur dPFin dQFin oFin sFin : ℝ)
      (hPMinPos : 0 < 1 - totExactDP epsLo epsMax aLo aHi (totRowCap epsMax oCur sCur))
      (hQMinPos : 0 < 1 - totExactDQ epsMax aLo aHi (totRowCap epsMax oCur sCur))
      (hMinor :
        totExactDP epsLo epsMax aLo aHi (totRowCap epsMax oCur sCur) +
          totExactDQ epsMax aLo aHi (totRowCap epsMax oCur sCur) -
          totExactDP epsLo epsMax aLo aHi (totRowCap epsMax oCur sCur) *
            totExactDQ epsMax aLo aHi (totRowCap epsMax oCur sCur) ≤
          (1 - totExactDP epsLo epsMax aLo aHi (totRowCap epsMax oCur sCur)) * oFin)
      (hSum :
        2 * totExactDAll epsMax aLo aHi sCur ≤
          (1 - totExactDP epsLo epsMax aLo aHi (totRowCap epsMax oCur sCur)) * sFin)
      (hDPFin : totExactDP epsLo epsMax aLo aHi (totRowCap epsMax oCur sCur) ≤ dPFin)
      (hDQFin : totExactDQ epsMax aLo aHi (totRowCap epsMax oCur sCur) ≤ dQFin)
      (hPFinPos : 0 < 1 - dPFin) (hQFinPos : 0 < 1 - dQFin) :
      TotalSumScheduleValid epsLo epsMax aLo aHi oCur sCur [(oFin, sFin)] dPFin dQFin oFin sFin
  | cons (oCur sCur oStep sStep dPFin dQFin oFin sFin : ℝ) (rest : List (ℝ × ℝ))
      (hPMinPos : 0 < 1 - totExactDP epsLo epsMax aLo aHi (totRowCap epsMax oCur sCur))
      (hQMinPos : 0 < 1 - totExactDQ epsMax aLo aHi (totRowCap epsMax oCur sCur))
      (hMinor :
        totExactDP epsLo epsMax aLo aHi (totRowCap epsMax oCur sCur) +
          totExactDQ epsMax aLo aHi (totRowCap epsMax oCur sCur) -
          totExactDP epsLo epsMax aLo aHi (totRowCap epsMax oCur sCur) *
            totExactDQ epsMax aLo aHi (totRowCap epsMax oCur sCur) ≤
          (1 - totExactDP epsLo epsMax aLo aHi (totRowCap epsMax oCur sCur)) * oStep)
      (hSum :
        2 * totExactDAll epsMax aLo aHi sCur ≤
          (1 - totExactDP epsLo epsMax aLo aHi (totRowCap epsMax oCur sCur)) * sStep)
      (hRest : TotalSumScheduleValid epsLo epsMax aLo aHi oStep sStep rest dPFin dQFin oFin sFin) :
      TotalSumScheduleValid epsLo epsMax aLo aHi oCur sCur ((oStep, sStep) :: rest)
        dPFin dQFin oFin sFin

private lemma run_totalSum_schedule
    {PointPool PolarPool : Set (Fin 4 → ℝ)} {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    {epsLo epsMax aLo aHi oCur sCur dPFin dQFin oFin sFin : ℝ} {sched : List (ℝ × ℝ)}
    (hepsPos : 0 < eps) (hepsLo : epsLo ≤ eps) (hepsHi : eps ≤ epsMax)
    (hEpsLoNonneg : 0 ≤ epsLo)
    (halphaLo : aLo ≤ alpha) (halphaHi : alpha ≤ aHi) (haLoNonneg : 0 ≤ aLo)
    (haHiLeOne : aHi ≤ 1)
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
    (hInit : ∀ i : Fin 4, i ≠ 3 →
      (∑ k ∈ (Finset.univ.erase (3 : Fin 4)).erase i, w i k) ≤
        (1 + 2 * epsMax) / (1 - 2 * epsMax))
    (hValid : TotalSumScheduleValid epsLo epsMax aLo aHi oCur sCur sched dPFin dQFin oFin sFin)
    (hoInit : ∀ i k : Fin 4, i ≠ 3 → k ≠ 3 → k ≠ i → w i k ≤ oCur)
    (hsInit : totalOffDiagPosSum w ≤ sCur) :
    0 < 1 - dPFin ∧ 0 < 1 - dQFin ∧
    (∀ i : Fin 4, i ≠ 3 → 1 - (w i) 3 ≤ dPFin ∧ 1 + (w i) i ≤ dQFin) ∧
    (∀ i k : Fin 4, i ≠ 3 → k ≠ 3 → k ≠ i → (w i) k ≤ oFin) ∧
    totalOffDiagPosSum w ≤ sFin := by
  induction hValid with
  | single oC sC dPF dQF oF sF hPMin hQMin hMin hSum hDPF hDQF hPFP hQFP =>
    obtain ⟨hdE, hoE, hsE⟩ := threeVsOne_totalSum_pinching_step hc hepsPos hepsLo hepsHi
      hEpsLoNonneg halphaLo halphaHi haLoNonneg haHiLeOne hHalfQPos
      hPMin hQMin hMin hSum hChords hPolar hMaxDet hBasis hwMem hwEq hInit hoInit hsInit
    exact ⟨hPFP, hQFP, fun i hi => ⟨le_trans (hdE i hi).1 hDPF, le_trans (hdE i hi).2 hDQF⟩,
      hoE, hsE⟩
  | cons oC sC oSt sSt dPF dQF oF sF _ hPMin hQMin hMin hSum _ ih =>
    obtain ⟨_, hoSt, hsSt⟩ := threeVsOne_totalSum_pinching_step hc hepsPos hepsLo hepsHi
      hEpsLoNonneg halphaLo halphaHi haLoNonneg haHiLeOne hHalfQPos
      hPMin hQMin hMin hSum hChords hPolar hMaxDet hBasis hwMem hwEq hInit hoInit hsInit
    exact ih hoSt hsSt

private lemma tot_polar_posPart_pair_le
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
    {v : Fin 4 → ℝ} (hvMem : v ∈ PolarPool)
    {i k m : Fin 4} (hi : i ≠ 3)
    (hSet : (Finset.univ.erase (3 : Fin 4)).erase i = {k, m}) (hkm : k ≠ m) :
    max (v k) 0 + max (v m) 0 ≤ (1 + 2 * epsMax) / (1 - 2 * epsMax) := by
  have hRaw := threeVsOne_hub_offDiag_sum_init_le hc hepsPos hepsHi hEpsMaxHi
    hChords hPolar hMaxDet hBasis hPairs hvMem hi
  rw [hSet, Finset.sum_pair hkm] at hRaw
  have hvAbs := polar_coord_abs_le_one hChords hPolar hvMem
  have hvkHi : v k ≤ 1 := (abs_le.mp (hvAbs k)).2
  have hvmHi : v m ≤ 1 := (abs_le.mp (hvAbs m)).2
  have hCapGeOne : 1 ≤ (1 + 2 * epsMax) / (1 - 2 * epsMax) := by
    rw [one_le_div (by linarith only [hEpsMaxHi])]
    linarith only [hepsPos, hepsHi]
  rcases le_total 0 (v k) with hvk | hvk <;> rcases le_total 0 (v m) with hvm | hvm
  · rw [max_eq_left hvk, max_eq_left hvm]; exact hRaw
  · rw [max_eq_left hvk, max_eq_right hvm]; linarith only [hvkHi, hCapGeOne]
  · rw [max_eq_right hvk, max_eq_left hvm]; linarith only [hvmHi, hCapGeOne]
  · rw [max_eq_right hvk, max_eq_right hvm]; linarith only [hCapGeOne]

theorem not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_totalSum_box
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    {epsLo epsMax aLo aHi dPFin dQFin oFin sFin : ℝ} {sched : List (ℝ × ℝ)}
    {yAFirst yASecond yAThird yAFourth yAFifth yASixth yASeventh : ℝ}
    {yBFirst yBSecond yBThird yBFourth yBFifth yBSixth : ℝ}
    (hepsPos : 0 < eps) (hepsLo : epsLo ≤ eps) (hepsHi : eps ≤ epsMax)
    (hEpsLoNonneg : 0 ≤ epsLo) (hEpsMaxLtQuarter : epsMax < (1 / 4 : ℝ))
    (haLoNonneg : 0 ≤ aLo) (halphaLo : aLo ≤ alpha) (halphaHi : alpha ≤ aHi) (haHiLeOne : aHi ≤ 1)
    (hHalfQPos : 0 < 1 / 2 - aHi * epsMax)
    (hValid : TotalSumScheduleValid epsLo epsMax aLo aHi 1
      (3 * ((1 + 2 * epsMax) / (1 - 2 * epsMax))) sched dPFin dQFin oFin sFin)
    (hoFinNonneg : 0 ≤ oFin)
    (hyAFirst : 0 ≤ yAFirst) (hyASecond : 0 ≤ yASecond)
    (hyAThird : 0 ≤ yAThird) (hyAFourth : 0 ≤ yAFourth)
    (hyAFifth : 0 ≤ yAFifth) (hyASixth : 0 ≤ yASixth) (hyASeventh : 0 ≤ yASeventh)
    (hyASumLtOne : yAThird + yAFourth + yAFifth + yASixth + yASeventh < 1)
    (hyBFirst : 0 ≤ yBFirst) (hyBSecond : 0 ≤ yBSecond)
    (hyBThird : 0 ≤ yBThird) (hyBFourth : 0 ≤ yBFourth)
    (hyBFifth : 0 ≤ yBFifth) (hyBSixth : 0 ≤ yBSixth)
    (hyBSumLtOne : yBFourth + yBFifth + yBSixth < 1)
    (hAS :
      let rMin : ℝ := (1 - 2 * epsMax) / (1 + 2 * epsMax)
      let βNeg : ℝ := min (1 - rMin * (1 - dQFin)) ((1 - aLo) / (1 + aLo) + oFin)
      let bMax : ℝ := max βNeg oFin
      let dMax : ℝ := (1 - rMin ^ 2) / rMin
      (1 / 2 + aHi * epsMax) + yAFirst * (1 / 2 + aHi) - yASecond * (epsLo / 2) ≤
        yAThird * max ((1 - dQFin) ^ 2 - (1 - aLo) / (1 + aLo) -
            2 * oFin * (1 - (1 - dPFin) * (1 - dQFin)) - 3 * bMax ^ 2)
          ((1 - dPFin) * (1 - dQFin) ^ 2 - 2 * βNeg - 3 * bMax ^ 2) +
        yAFifth * (rMin / 2) + yASixth * rMin + yASeventh * (rMin ^ 2 - dMax))
    (hAUOne :
      let rMin : ℝ := (1 - 2 * epsMax) / (1 + 2 * epsMax)
      let βNeg : ℝ := min (1 - rMin * (1 - dQFin)) ((1 - aLo) / (1 + aLo) + oFin)
      let bMax : ℝ := max βNeg oFin
      let dMax : ℝ := (1 - rMin ^ 2) / rMin
      (1 / 2 + aHi * epsMax) - yAFirst * (1 - aHi) + yASecond * (1 / 2 - epsLo) ≤
        yAThird * max ((1 - dQFin) ^ 2 - (1 - aLo) / (1 + aLo) -
            2 * oFin * (1 - (1 - dPFin) * (1 - dQFin)) - 3 * bMax ^ 2)
          ((1 - dPFin) * (1 - dQFin) ^ 2 - 2 * βNeg - 3 * bMax ^ 2) +
        yAFourth * (1 - dPFin) + yAFifth * rMin + yASeventh * (rMin ^ 2 - dMax ^ 2))
    (hAUThree :
      let rMin : ℝ := (1 - 2 * epsMax) / (1 + 2 * epsMax)
      let βNeg : ℝ := min (1 - rMin * (1 - dQFin)) ((1 - aLo) / (1 + aLo) + oFin)
      let bMax : ℝ := max βNeg oFin
      1 - yASecond * (1 / 2 + epsLo) ≤
        yAThird * ((1 - dQFin) ^ 3 - 2 * bMax ^ 3 - 3 * bMax ^ 2) +
        yAFourth * (1 - dQFin))
    (hBNeg : (1 / 2 - aLo * epsLo) - yBFirst * (1 / 2 + aHi) + yBSecond * (epsLo / 2) -
      yBThird * (1 / 2 + aLo * epsLo) ≤ 0)
    (hBPos :
      let rMin : ℝ := (1 - 2 * epsMax) / (1 + 2 * epsMax)
      let βNeg : ℝ := min (1 - rMin * (1 - dQFin)) ((1 - aLo) / (1 + aLo) + oFin)
      (1 / 2 + aHi * epsMax) + yBFirst * (1 / 2 + aHi) - yBSecond * (epsLo / 2) +
        yBThird * ((1 + aHi) * epsMax) ≤
        yBFourth * ((1 - dPFin) * (1 - dQFin) - βNeg) + yBFifth * rMin)
    (hBUOne :
      let rMin : ℝ := (1 - 2 * epsMax) / (1 + 2 * epsMax)
      let βNeg : ℝ := min (1 - rMin * (1 - dQFin)) ((1 - aLo) / (1 + aLo) + oFin)
      (1 / 2 + aHi * epsMax) - yBFirst * (1 - aHi) + yBSecond * (1 / 2 - epsLo) +
        yBThird * ((1 + aHi) * epsMax) ≤
        yBFourth * ((1 - dPFin) * (1 - dQFin) - βNeg) + yBFifth * rMin +
        yBSixth * (1 - dPFin))
    (hBUThree :
      let rMin : ℝ := (1 - 2 * epsMax) / (1 + 2 * epsMax)
      let βNeg : ℝ := min (1 - rMin * (1 - dQFin)) ((1 - aLo) / (1 + aLo) + oFin)
      let bMax : ℝ := max βNeg oFin
      1 - yBSecond * (1 / 2 + epsLo) + yBThird * (1 / 2 + epsMax) ≤
        yBFourth * ((1 - dQFin) ^ 2 - bMax ^ 2) + yBSixth * (1 - dQFin)) :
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
  have hSelfPolar : ∀ v ∈ PolarPool, ∀ r : Fin 4, -1 ≤ v r ∧ v r ≤ 1 := fun v hv r =>
    abs_le.mp (polar_coord_abs_le_one hChords hPolar hv r)
  have hEpsMaxHalf : epsMax < (1 / 2 : ℝ) := by linarith only [hEpsMaxLtQuarter]
  have hSumInit : ∀ i : Fin 4, i ≠ 3 →
      (∑ k ∈ (Finset.univ.erase (3 : Fin 4)).erase i, wFam i k) ≤
        (1 + 2 * epsMax) / (1 - 2 * epsMax) := fun i hi =>
    threeVsOne_hub_offDiag_sum_init_le hc hepsPos hepsHi hEpsMaxHalf
      hChords hPolar hMaxDet hBasis hPairs (hwFamMem i hi) hi
  have hoInit : ∀ i k : Fin 4, i ≠ 3 → k ≠ 3 → k ≠ i → wFam i k ≤ 1 :=
    fun i k hi _ _ => (hSelfPolar (wFam i) (hwFamMem i hi) k).2
  have hsInit : totalOffDiagPosSum wFam ≤ 3 * ((1 + 2 * epsMax) / (1 - 2 * epsMax)) := by
    have hZ := tot_polar_posPart_pair_le hc hepsPos hepsHi hEpsMaxHalf hChords hPolar hMaxDet
      hBasis hPairs hwZeroMem (i := 0) (k := 1) (m := 2) (by decide) (by decide) (by decide)
    have hO := tot_polar_posPart_pair_le hc hepsPos hepsHi hEpsMaxHalf hChords hPolar hMaxDet
      hBasis hPairs hwOneMem (i := 1) (k := 0) (m := 2) (by decide) (by decide) (by decide)
    have hTw := tot_polar_posPart_pair_le hc hepsPos hepsHi hEpsMaxHalf hChords hPolar hMaxDet
      hBasis hPairs hwTwoMem (i := 2) (k := 0) (m := 1) (by decide) (by decide) (by decide)
    dsimp [totalOffDiagPosSum, wFam]
    linarith only [hZ, hO, hTw]
  obtain ⟨hPMinPos, hQMinPos, hdFin, hoFin, _⟩ := run_totalSum_schedule hc
    hepsPos hepsLo hepsHi hEpsLoNonneg halphaLo halphaHi haLoNonneg haHiLeOne hHalfQPos
    hChords hPolar hMaxDet hBasis hwFamMem hwFamEq hSumInit hValid hoInit hsInit
  let pMin : ℝ := 1 - dPFin
  let qMin : ℝ := 1 - dQFin
  let rMin : ℝ := (1 - 2 * epsMax) / (1 + 2 * epsMax)
  let ratioLo : ℝ := (1 - aLo) / (1 + aLo)
  let βNeg : ℝ := min (1 - rMin * qMin) (ratioLo + oFin)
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
  have haLoLeOne : aLo ≤ 1 := le_trans halphaLo (le_trans halphaHi haHiLeOne)
  have hRatioLoNonneg : 0 ≤ ratioLo :=
    div_nonneg (by linarith only [haLoLeOne]) (by linarith only [haLoNonneg])
  have hβNegNonneg : 0 ≤ βNeg := by
    refine le_min ?_ (add_nonneg hRatioLoNonneg hoFinNonneg)
    dsimp [qMin]; nlinarith only [hrMinPos, hrMinLeOne, hQMinPos, hdQFinNonneg]
  have hrMinLeCur : rMin ≤ (1 - 2 * eps) / (1 + 2 * eps) := by
    dsimp [rMin]
    rw [div_le_div_iff₀ (by linarith only [hepsPos, hepsHi]) (by linarith only [hepsPos])]
    nlinarith only [hepsPos, hepsHi]
  have hEpsQuarter : eps ≤ (1 / 4 : ℝ) := le_of_lt (lt_of_le_of_lt hepsHi hEpsMaxLtQuarter)
  have hAlphaOne : alpha ≤ 1 := le_trans halphaHi haHiLeOne
  have hSumCoupledZ : (1 - wZero 3) - ratioLo ≤ wZero 1 + wZero 2 := by
    have hS := tot_hub_coupled_sum_lower hc hepsPos hEpsQuarter haLoNonneg halphaLo hAlphaOne
      hChords hPolar (i := 0) (by decide) hwZeroMem hwZeroEq
    have hSet : (Finset.univ.erase (3 : Fin 4)).erase 0 = {1, 2} := by decide
    rw [hSet, Finset.sum_pair (by decide)] at hS; exact hS
  have hSumCoupledO : (1 - wOne 3) - ratioLo ≤ wOne 0 + wOne 2 := by
    have hS := tot_hub_coupled_sum_lower hc hepsPos hEpsQuarter haLoNonneg halphaLo hAlphaOne
      hChords hPolar (i := 1) (by decide) hwOneMem hwOneEq
    have hSet : (Finset.univ.erase (3 : Fin 4)).erase 1 = {0, 2} := by decide
    rw [hSet, Finset.sum_pair (by decide)] at hS; exact hS
  have hSumCoupledTw : (1 - wTwo 3) - ratioLo ≤ wTwo 0 + wTwo 1 := by
    have hS := tot_hub_coupled_sum_lower hc hepsPos hEpsQuarter haLoNonneg halphaLo hAlphaOne
      hChords hPolar (i := 2) (by decide) hwTwoMem hwTwoEq
    have hSet : (Finset.univ.erase (3 : Fin 4)).erase 2 = {0, 1} := by decide
    rw [hSet, Finset.sum_pair (by decide)] at hS; exact hS
  have hOffLo : ∀ i k : Fin 4, i ≠ 3 → k ≠ 3 → k ≠ i → -βNeg ≤ wFam i k := by
    intro i k hi hk hik
    have hFirst : -(1 - rMin * qMin) ≤ wFam i k := by
      obtain ⟨wIn, hwInMem, hwInEq⟩ := hPairs i k hik.symm
      have hLin := threeVsOne_hub_inner_ring_linear_pinch hc hepsPos hChords hPolar hMaxDet hBasis
        hi hk hik (hwFamMem i hi) hwInMem (hwFamEq i hi) hwInEq
      have hDiagGe : qMin ≤ -(wFam i i) := by dsimp [qMin]; linarith only [(hdFin i hi).2]
      have hDiagNonneg : 0 ≤ -(wFam i i) := le_trans (le_of_lt hQMinPos) hDiagGe
      have hStepA := mul_le_mul_of_nonneg_right hrMinLeCur hDiagNonneg
      have hStepB := mul_le_mul_of_nonneg_left hDiagGe (le_of_lt hrMinPos)
      linarith only [hLin, hStepA, hStepB]
    have hSecond : -(ratioLo + oFin) ≤ wFam i k := by
      fin_cases i <;> fin_cases k <;> dsimp [wFam] at hi hk hik ⊢
      all_goals try exact False.elim (hi rfl)
      all_goals try exact False.elim (hk rfl)
      all_goals try exact False.elim (hik rfl)
      · have hP := (hSelfPolar wZero hwZeroMem 3).2
        have hO := hoFin 0 2 (by decide) (by decide) (by decide); dsimp [wFam] at hO
        linarith only [hSumCoupledZ, hP, hO]
      · have hP := (hSelfPolar wZero hwZeroMem 3).2
        have hO := hoFin 0 1 (by decide) (by decide) (by decide); dsimp [wFam] at hO
        linarith only [hSumCoupledZ, hP, hO]
      · have hP := (hSelfPolar wOne hwOneMem 3).2
        have hO := hoFin 1 2 (by decide) (by decide) (by decide); dsimp [wFam] at hO
        linarith only [hSumCoupledO, hP, hO]
      · have hP := (hSelfPolar wOne hwOneMem 3).2
        have hO := hoFin 1 0 (by decide) (by decide) (by decide); dsimp [wFam] at hO
        linarith only [hSumCoupledO, hP, hO]
      · have hP := (hSelfPolar wTwo hwTwoMem 3).2
        have hO := hoFin 2 1 (by decide) (by decide) (by decide); dsimp [wFam] at hO
        linarith only [hSumCoupledTw, hP, hO]
      · have hP := (hSelfPolar wTwo hwTwoMem 3).2
        have hO := hoFin 2 0 (by decide) (by decide) (by decide); dsimp [wFam] at hO
        linarith only [hSumCoupledTw, hP, hO]
    dsimp [βNeg]
    rcases min_choice (1 - rMin * qMin) (ratioLo + oFin) with hC | hC <;>
      { rw [hC]; first | exact hFirst | exact hSecond }
  obtain ⟨u, huMem, yMin, hyMinMem, hSup, hDir, hWid⟩ := hBlocks 3 diagFaceUpperThreeIndex
  obtain ⟨huThree, huOnePos, hTilt, hSumNonneg, hDirIneq, hNegBound, hWidthUpper⟩ :=
    threeVsOne_diagFaceUpperThree_blocker_structure hc hepsPos
      (lt_of_le_of_lt hepsHi hEpsMaxLtQuarter) (le_trans haLoNonneg halphaLo) hAlphaOne
      hCube hChords hyMinMem hSup hDir hWid
  have hdZ := hdFin 0 (by decide); dsimp [wFam] at hdZ
  have hdO := hdFin 1 (by decide); dsimp [wFam] at hdO
  have hdTw := hdFin 2 (by decide); dsimp [wFam] at hdTw
  have hWOneUMinor : pMin * u 1 + qMin * u 3 ≤ 1 := by
    have hMinRaw := (abs_le.mp (tot_twoByTwo_minor_abs_le_one hMaxDet hBasis
      hwOneMem huMem (p := 1) (q := 3) (by decide))).1
    have hPOne : pMin * u 1 ≤ wOne 3 * u 1 :=
      mul_le_mul_of_nonneg_right (by dsimp [pMin]; linarith only [hdO.1]) (le_of_lt huOnePos)
    have hQOne : qMin * u 3 ≤ (-wOne 1) * u 3 :=
      mul_le_mul_of_nonneg_right (by dsimp [qMin]; linarith only [hdO.2]) huThree
    linarith only [hMinRaw, hPOne, hQOne]
  have hUInitBound : ∀ {i k m : Fin 4}, i ≠ 3 →
      (Finset.univ.erase (3 : Fin 4)).erase i = {k, m} → k ≠ m →
      rMin * (u k + u m) ≤ 1 := by
    intro i k m hi hSet hkm
    have hRaw := threeVsOne_hub_offDiag_sum_init_le hc hepsPos hepsHi hEpsMaxHalf
      hChords hPolar hMaxDet hBasis hPairs huMem hi
    rw [hSet, Finset.sum_pair hkm] at hRaw
    have hDenPos : 0 < 1 - 2 * epsMax := by linarith only [hEpsMaxHalf]
    have hNumPos : 0 < 1 + 2 * epsMax := by linarith only [hepsPos, hepsHi]
    have hM := mul_le_mul_of_nonneg_left hRaw (le_of_lt hrMinPos)
    have hCanc : rMin * ((1 + 2 * epsMax) / (1 - 2 * epsMax)) = 1 := by
      dsimp [rMin]
      field_simp [ne_of_gt hDenPos, ne_of_gt hNumPos]
    rwa [hCanc] at hM
  have hUZeroTwo : rMin * (u 0 + u 2) ≤ 1 :=
    hUInitBound (i := 1) (by decide) (by decide) (by decide)
  have hUZeroOne : rMin * (u 0 + u 1) ≤ 1 :=
    hUInitBound (i := 2) (by decide) (by decide) (by decide)
  have hUOneTwo : rMin * (u 1 + u 2) ≤ 1 :=
    hUInitBound (i := 0) (by decide) (by decide) (by decide)
  have hDetBounds := tot_twoVar_coupled_det_bounds hMaxDet hBasis
    (pMin := pMin) (qMin := qMin) (βNeg := βNeg) (oFin := oFin) (ratioLo := ratioLo)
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
    have hSNonneg : 0 ≤ s := add_nonneg huZero huTwo
    have hWidUnif : 1 ≤ (1 / 2 + aHi * epsMax) * (u 1 + s) + u 3 := by
      dsimp [s]; nlinarith only [hWidthUpper, hAEpsHi, huOnePos, huZero, huTwo]
    have hDetA := hDetBounds.1 huZero huTwo
    have hFifthIneq : rMin * u 1 + (rMin / 2) * s ≤ 1 := by
      dsimp [s]; linarith only [hUZeroOne, hUOneTwo]
    have hSixthIneq : rMin * s ≤ 1 := hUZeroTwo
    have hSeventhIneq :
        let dMax : ℝ := (1 - rMin ^ 2) / rMin
        (rMin ^ 2 - dMax) * s + (rMin ^ 2 - dMax ^ 2) * u 1 ≤ 1 := by
      intro dMax
      have hEpsHalf : eps < (1 / 2 : ℝ) := lt_of_le_of_lt hepsHi hEpsMaxHalf
      have hCur := (threeVsOne_inner_ring_three_minor_pivot_bounds hc hepsPos hEpsHalf
        hChords hPolar hMaxDet hBasis hPairs huMem huZero (le_of_lt huOnePos) huTwo).1
      let rCur : ℝ := (1 - 2 * eps) / (1 + 2 * eps)
      let dCur : ℝ := (1 - rCur ^ 2) / rCur
      change (rCur ^ 2 - dCur) * (u 0 + u 2) + (rCur ^ 2 - dCur ^ 2) * u 1 ≤ 1 at hCur
      have hrCurPos : 0 < rCur := lt_of_lt_of_le hrMinPos hrMinLeCur
      have hrCurLeOne : rCur ≤ 1 := by
        dsimp [rCur]; rw [div_le_one (by linarith only [hepsPos])]; linarith only [hepsPos]
      have hrSqLe : rMin ^ 2 ≤ rCur ^ 2 := by
        rw [sq, sq]; exact mul_le_mul hrMinLeCur hrMinLeCur (le_of_lt hrMinPos) (le_of_lt hrCurPos)
      have hdCurNonneg : 0 ≤ dCur :=
        div_nonneg (by nlinarith only [hrCurPos, hrCurLeOne]) (le_of_lt hrCurPos)
      have hdMaxNonneg : 0 ≤ dMax :=
        div_nonneg (by nlinarith only [hrMinPos, hrMinLeOne]) (le_of_lt hrMinPos)
      have hdLe : dCur ≤ dMax := by
        dsimp [dCur, dMax]
        rw [div_le_div_iff₀ hrCurPos hrMinPos]
        have hOneSub : 0 ≤ 1 - rCur ^ 2 := by nlinarith only [hrCurPos, hrCurLeOne]
        have hStepA := mul_le_mul_of_nonneg_left hrMinLeCur hOneSub
        have hStepB := mul_le_mul_of_nonneg_right (show 1 - rCur ^ 2 ≤ 1 - rMin ^ 2 by linarith only [hrSqLe])
          (le_of_lt hrCurPos)
        linarith only [hStepA, hStepB]
      have hdSqLe : dCur ^ 2 ≤ dMax ^ 2 := by
        rw [sq, sq]; exact mul_le_mul hdLe hdLe hdCurNonneg hdMaxNonneg
      have hMS := mul_le_mul_of_nonneg_right (show rMin ^ 2 - dMax ≤ rCur ^ 2 - dCur by linarith only [hrSqLe, hdLe])
        hSNonneg
      have hMU := mul_le_mul_of_nonneg_right (show rMin ^ 2 - dMax ^ 2 ≤ rCur ^ 2 - dCur ^ 2 by linarith only [hrSqLe, hdSqLe])
        (le_of_lt huOnePos)
      dsimp [s] at hMS ⊢
      linarith only [hCur, hMS, hMU]
    dsimp only at hAS hAUOne hAUThree hSeventhIneq
    dsimp [pMin, qMin, βNeg, ratioLo, rMin] at hDetA hWOneUMinor hFifthIneq hSixthIneq hSeventhIneq
    have hSlAOne : 0 ≤ yAFirst * ((1 / 2 + aHi) * s - (1 - aHi) * u 1) :=
      mul_nonneg hyAFirst (by dsimp [s]; linarith only [hTiltUnif])
    have hSlATwo : 0 ≤ yASecond *
        ((1 / 2 - epsLo) * u 1 - (epsLo / 2) * s - (1 / 2 + epsLo) * u 3) :=
      mul_nonneg hyASecond (by dsimp [s]; linarith only [hDirUnif])
    have hScThird := mul_le_mul_of_nonneg_left hDetA hyAThird
    have hScFourth := mul_le_mul_of_nonneg_left hWOneUMinor hyAFourth
    have hScFifth := mul_le_mul_of_nonneg_left hFifthIneq hyAFifth
    have hScSixth := mul_le_mul_of_nonneg_left hSixthIneq hyASixth
    have hScSeventh := mul_le_mul_of_nonneg_left hSeventhIneq hyASeventh
    have hTermS := mul_le_mul_of_nonneg_right hAS hSNonneg
    have hTermUOne := mul_le_mul_of_nonneg_right hAUOne (le_of_lt huOnePos)
    have hTermUThree := mul_le_mul_of_nonneg_right hAUThree huThree
    have hSId : u 0 + u 1 + u 2 = u 1 + s := by dsimp [s]; ring
    rw [hSId] at hScThird
    linarith only [hWidUnif, hSlAOne, hSlATwo, hScThird, hScFourth, hScFifth, hScSixth,
      hScSeventh, hTermS, hTermUOne, hTermUThree, hyASumLtOne]
  · let posSum : ℝ := max (u 0) 0 + max (u 2) 0
    let negSum : ℝ := max (-u 0) 0 + max (-u 2) 0
    have hPosNonneg : 0 ≤ posSum := add_nonneg (le_max_right _ _) (le_max_right _ _)
    have hNegNonneg : 0 ≤ negSum := add_nonneg (le_max_right _ _) (le_max_right _ _)
    have hDecomp : u 0 + u 2 = posSum - negSum := by
      dsimp [posSum, negSum]
      linarith only [tot_val_eq_posPart_sub_negPart (u 0),
        tot_val_eq_posPart_sub_negPart (u 2)]
    have hDetAndInnerB :
        ((pMin * qMin - βNeg) * (u 1 + posSum) +
          (qMin ^ 2 - (max βNeg oFin) ^ 2) * u 3 ≤ 1) ∧
        rMin * (u 1 + posSum) ≤ 1 := by
      by_cases huZero : 0 ≤ u 0
      · have huTwoLe : u 2 ≤ 0 := le_of_not_ge fun huTwo => hBoth ⟨huZero, huTwo⟩
        have hEqPos : u 1 + posSum = u 0 + u 1 := by
          dsimp [posSum]; rw [max_eq_left huZero, max_eq_right huTwoLe]; ring
        rw [hEqPos]
        exact ⟨hDetBounds.2.1 huZero huTwoLe, hUZeroOne⟩
      · have huZeroLe : u 0 ≤ 0 := le_of_not_ge huZero
        have huTwo : 0 ≤ u 2 := by linarith only [hSumNonneg, huZeroLe]
        have hEqPos : u 1 + posSum = u 1 + u 2 := by
          dsimp [posSum]; rw [max_eq_right huZeroLe, max_eq_left huTwo]; ring
        rw [hEqPos]
        exact ⟨hDetBounds.2.2 huZeroLe huTwo, hUOneTwo⟩
    obtain ⟨hDetB, hInnerB⟩ := hDetAndInnerB
    dsimp only at hBPos hBUOne hBUThree
    dsimp [pMin, qMin, βNeg, ratioLo, rMin] at hDetB hInnerB hWOneUMinor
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
    have hScFourth := mul_le_mul_of_nonneg_left hDetB hyBFourth
    have hScFifth := mul_le_mul_of_nonneg_left hInnerB hyBFifth
    have hScSixth := mul_le_mul_of_nonneg_left hWOneUMinor hyBSixth
    have hTermNeg := mul_le_mul_of_nonneg_right hBNeg hNegNonneg
    have hTermPos := mul_le_mul_of_nonneg_right hBPos hPosNonneg
    have hTermUOne := mul_le_mul_of_nonneg_right hBUOne (le_of_lt huOnePos)
    have hTermUThree := mul_le_mul_of_nonneg_right hBUThree huThree
    linarith only [hWidUnif, hSlBOne, hSlBTwo, hSlBThree, hScFourth, hScFifth, hScSixth,
      hTermNeg, hTermPos, hTermUOne, hTermUThree, hyBSumLtOne]

/-! ## Section 2: Universal `1 / 44`, High-`alpha` `1 / 30`, and Top-`alpha` `1 / 26` Closures -/

private lemma refute_ff_box_one
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps)
    (hepsLo : (1/45 : ℝ) ≤ eps) (hepsHi : eps ≤ (1/44 : ℝ))
    (halphaLo : (15/41 : ℝ) ≤ alpha) (halphaHi : alpha ≤ (19/50 : ℝ)) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  refine not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_totalSum_box hc
    (epsLo := 1/45) (epsMax := 1/44) (aLo := 15/41) (aHi := 19/50)
    (dPFin := 37/1000) (dQFin := 157/4000) (oFin := 31/400) (sFin := 421/2000)
    (sched := [(201/1000, 2609/4000), (437/4000, 109/400), (171/2000, 439/2000), (159/2000, 53/250), (39/500, 843/4000), (31/400, 421/2000)])
    (yAFirst := 0) (yASecond := 2889/10000) (yAThird := 423/500) (yAFourth := 1467/10000)
    (yAFifth := 0) (yASixth := 0) (yASeventh := 0)
    (yBFirst := 133/500) (yBSecond := 8161/10000) (yBThird := 2631/5000)
    (yBFourth := 1871/2000) (yBFifth := 0) (yBSixth := 0)
    hepsPos hepsLo hepsHi (by norm_num) (by norm_num) (by norm_num)
    halphaLo halphaHi (by norm_num) (by norm_num) ?_ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
    (by norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  exact .single _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num) (by norm_num)

private lemma refute_ff_box_two
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps)
    (hepsLo : (1/45 : ℝ) ≤ eps) (hepsHi : eps ≤ (1/44 : ℝ))
    (halphaLo : (19/50 : ℝ) ≤ alpha) (halphaHi : alpha ≤ (2/5 : ℝ)) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  refine not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_totalSum_box hc
    (epsLo := 1/45) (epsMax := 1/44) (aLo := 19/50) (aHi := 2/5)
    (dPFin := 29/800) (dQFin := 31/800) (oFin := 61/800) (sFin := 33/160)
    (sched := [(161/800, 1307/2000), (217/2000, 1079/4000), (169/2000, 431/2000), (313/4000, 831/4000), (153/2000, 413/2000), (61/800, 33/160)])
    (yAFirst := 0) (yASecond := 1451/5000) (yAThird := 8427/10000) (yAFourth := 92/625)
    (yAFifth := 0) (yASixth := 0) (yASeventh := 0)
    (yBFirst := 1313/5000) (yBSecond := 8057/10000) (yBThird := 2603/5000)
    (yBFourth := 2343/2500) (yBFifth := 0) (yBSixth := 0)
    hepsPos hepsLo hepsHi (by norm_num) (by norm_num) (by norm_num)
    halphaLo halphaHi (by norm_num) (by norm_num) ?_ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
    (by norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  exact .single _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num) (by norm_num)

private lemma refute_ff_box_three
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps)
    (hepsLo : (1/45 : ℝ) ≤ eps) (hepsHi : eps ≤ (1/44 : ℝ))
    (halphaLo : (2/5 : ℝ) ≤ alpha) (halphaHi : alpha ≤ (9/20 : ℝ)) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  refine not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_totalSum_box hc
    (epsLo := 1/45) (epsMax := 1/44) (aLo := 2/5) (aHi := 9/20)
    (dPFin := 141/4000) (dQFin := 151/4000) (oFin := 297/4000) (sFin := 801/4000)
    (sched := [(101/500, 1313/2000), (431/4000, 133/500), (331/4000, 21/100), (61/800, 807/4000), (149/2000, 401/2000), (297/4000, 801/4000)])
    (yAFirst := 0) (yASecond := 1459/5000) (yAThird := 2093/2500) (yAFourth := 1479/10000)
    (yAFifth := 0) (yASixth := 0) (yASeventh := 0)
    (yBFirst := 159/625) (yBSecond := 1951/2500) (yBThird := 5083/10000)
    (yBFourth := 589/625) (yBFifth := 0) (yBSixth := 0)
    hepsPos hepsLo hepsHi (by norm_num) (by norm_num) (by norm_num)
    halphaLo halphaHi (by norm_num) (by norm_num) ?_ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
    (by norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  exact .single _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num) (by norm_num)

private lemma refute_ff_box_four
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps)
    (hepsLo : (1/45 : ℝ) ≤ eps) (hepsHi : eps ≤ (1/44 : ℝ))
    (halphaLo : (9/20 : ℝ) ≤ alpha) (halphaHi : alpha ≤ (1/2 : ℝ)) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  refine not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_totalSum_box hc
    (epsLo := 1/45) (epsMax := 1/44) (aLo := 9/20) (aHi := 1/2)
    (dPFin := 131/4000) (dQFin := 7/200) (oFin := 69/1000) (sFin := 369/2000)
    (sched := [(811/4000, 2639/4000), (421/4000, 1021/4000), (157/2000, 781/4000), (57/800, 149/800), (139/2000, 739/4000), (69/1000, 369/2000)])
    (yAFirst := 0) (yASecond := 1493/5000) (yAThird := 2049/2500) (yAFourth := 1509/10000)
    (yAFifth := 0) (yASixth := 0) (yASeventh := 0)
    (yBFirst := 2467/10000) (yBSecond := 757/1000) (yBThird := 989/2000)
    (yBFourth := 4709/5000) (yBFifth := 0) (yBSixth := 0)
    hepsPos hepsLo hepsHi (by norm_num) (by norm_num) (by norm_num)
    halphaLo halphaHi (by norm_num) (by norm_num) ?_ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
    (by norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  exact .single _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num) (by norm_num)

private lemma refute_ff_box_five
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps)
    (hepsLo : (1/45 : ℝ) ≤ eps) (hepsHi : eps ≤ (1/44 : ℝ))
    (halphaLo : (1/2 : ℝ) ≤ alpha) (halphaHi : alpha ≤ (2/3 : ℝ)) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  refine not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_totalSum_box hc
    (epsLo := 1/45) (epsMax := 1/44) (aLo := 1/2) (aHi := 2/3)
    (dPFin := 121/4000) (dQFin := 131/4000) (oFin := 51/800) (sFin := 679/4000)
    (sched := [(41/200, 2681/4000), (207/2000, 247/1000), (299/4000, 91/500), (267/4000, 687/4000), (129/2000, 681/4000), (51/800, 679/4000)])
    (yAFirst := 0) (yASecond := 601/2000) (yAThird := 8099/10000) (yAFourth := 303/2000)
    (yAFifth := 0) (yASixth := 0) (yASeventh := 0)
    (yBFirst := 1119/5000) (yBSecond := 6867/10000) (yBThird := 577/1250)
    (yBFourth := 479/500) (yBFifth := 0) (yBSixth := 0)
    hepsPos hepsLo hepsHi (by norm_num) (by norm_num) (by norm_num)
    halphaLo halphaHi (by norm_num) (by norm_num) ?_ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
    (by norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  exact .single _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num) (by norm_num)

private lemma refute_ts_box_full
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps)
    (hepsLo : (1/29 : ℝ) ≤ eps) (hepsHi : eps ≤ (1/26 : ℝ))
    (halphaLo : (15/16 : ℝ) ≤ alpha) (halphaHi : alpha ≤ (1 : ℝ)) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  refine not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_totalSum_box hc
    (epsLo := 1/29) (epsMax := 1/26) (aLo := 15/16) (aHi := 1)
    (dPFin := 23/2000) (dQFin := 53/4000) (oFin := 1/40) (sFin := 6/125)
    (sched := [(793/2000, 5609/4000), (527/2000, 2189/4000), (7/40, 903/4000), (79/1000, 433/4000), (171/4000, 271/4000), (61/2000, 27/500), (21/800, 99/2000), (1/40, 6/125)])
    (yAFirst := 0) (yASecond := 563/1250) (yAThird := 571/1000) (yAFourth := 11/50)
    (yAFifth := 0) (yASixth := 0) (yASeventh := 0)
    (yBFirst := 47/250) (yBSecond := 73/125) (yBThird := 461/1250)
    (yBFourth := 457/500) (yBFifth := 0) (yBSixth := 0)
    hepsPos hepsLo hepsHi (by norm_num) (by norm_num) (by norm_num)
    halphaLo halphaHi le_rfl (by norm_num) ?_ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
    (by norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  exact .single _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num) (by norm_num)

private lemma refute_th_box_one
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps)
    (hepsLo : (1/32 : ℝ) ≤ eps) (hepsHi : eps ≤ (1/30 : ℝ))
    (halphaLo : (7/8 : ℝ) ≤ alpha) (halphaHi : alpha ≤ (29/32 : ℝ)) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  refine not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_totalSum_box hc
    (epsLo := 1/32) (epsMax := 1/30) (aLo := 7/8) (aHi := 29/32)
    (dPFin := 67/4000) (dQFin := 19/1000) (oFin := 9/250) (sFin := 3/40)
    (sched := [(1311/4000, 2257/2000), (189/1000, 773/2000), (229/2000, 659/4000), (59/1000, 1/10), (169/4000, 163/2000), (3/80, 153/2000), (9/250, 3/40)])
    (yAFirst := 0) (yASecond := 4407/10000) (yAThird := 76/125) (yAFourth := 2171/10000)
    (yAFifth := 0) (yASixth := 0) (yASeventh := 0)
    (yBFirst := 957/5000) (yBSecond := 2963/5000) (yBThird := 809/2000)
    (yBFourth := 9471/10000) (yBFifth := 0) (yBSixth := 0)
    hepsPos hepsLo hepsHi (by norm_num) (by norm_num) (by norm_num)
    halphaLo halphaHi (by norm_num) (by norm_num) ?_ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
    (by norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  exact .single _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num) (by norm_num)

private lemma refute_th_box_two
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps)
    (hepsLo : (1/32 : ℝ) ≤ eps) (hepsHi : eps ≤ (1/30 : ℝ))
    (halphaLo : (29/32 : ℝ) ≤ alpha) (halphaHi : alpha ≤ (15/16 : ℝ)) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  refine not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_totalSum_box hc
    (epsLo := 1/32) (epsMax := 1/30) (aLo := 29/32) (aHi := 15/16)
    (dPFin := 13/1000) (dQFin := 59/4000) (oFin := 111/4000) (sFin := 227/4000)
    (sched := [(263/800, 2267/2000), (753/4000, 759/2000), (223/2000, 603/4000), (207/4000, 83/1000), (137/4000, 51/800), (117/4000, 233/4000), (111/4000, 227/4000)])
    (yAFirst := 0) (yASecond := 897/2000) (yAThird := 727/1250) (yAFourth := 2201/10000)
    (yAFifth := 0) (yASixth := 0) (yASeventh := 0)
    (yBFirst := 1931/10000) (yBSecond := 299/500) (yBThird := 3861/10000)
    (yBFourth := 2303/2500) (yBFifth := 0) (yBSixth := 0)
    hepsPos hepsLo hepsHi (by norm_num) (by norm_num) (by norm_num)
    halphaLo halphaHi (by norm_num) (by norm_num) ?_ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
    (by norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  exact .single _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num) (by norm_num)

/-- Polar refutation on `1 / 45 ≤ eps ≤ 1 / 44` across `15 / 41 ≤ alpha ≤ 1`. -/
theorem not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_forty_fifth_to_forty_fourth
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsLo : (1 / 45 : ℝ) ≤ eps) (hepsHi : eps ≤ (1 / 44 : ℝ))
    (halphaLo : (15 / 41 : ℝ) ≤ alpha) (halphaHi : alpha ≤ 1) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  have hepsPos : 0 < eps := by linarith only [hepsLo]
  by_cases hTwoThirds : (2 / 3 : ℝ) ≤ alpha
  · exact not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_upper_third_thirty_sixth hc
      hepsPos (by linarith only [hepsHi]) hTwoThirds halphaHi
  · by_cases hSplitA : alpha ≤ (19 / 50 : ℝ)
    · exact refute_ff_box_one hc hepsPos hepsLo hepsHi halphaLo hSplitA
    · by_cases hSplitB : alpha ≤ (2 / 5 : ℝ)
      · exact refute_ff_box_two hc hepsPos hepsLo hepsHi (le_of_not_ge hSplitA) hSplitB
      · by_cases hSplitC : alpha ≤ (9 / 20 : ℝ)
        · exact refute_ff_box_three hc hepsPos hepsLo hepsHi (le_of_not_ge hSplitB) hSplitC
        · by_cases hSplitD : alpha ≤ (1 / 2 : ℝ)
          · exact refute_ff_box_four hc hepsPos hepsLo hepsHi (le_of_not_ge hSplitC) hSplitD
          · exact refute_ff_box_five hc hepsPos hepsLo hepsHi (le_of_not_ge hSplitD) (le_of_not_ge hTwoThirds)

/-- **Universal Sub-Forty-Fourth `3`-vs-`1` Closure (`0 < eps ≤ 1 / 44`, All `0 ≤ alpha ≤ 1`)**:
Closes `100%` of `[0, 1]` for every `0 < eps ≤ 1 / 44`. -/
theorem coveredBySmallerHomothets_ninety_one_of_threeVsOne_le_forty_fourth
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
    (hepsPos : 0 < eps) (hepsHi : eps ≤ (1 / 44 : ℝ))
    (halphaLo : 0 ≤ alpha) (halphaHi : alpha ≤ 1) :
    CoveredBySmallerHomothets K 91 := by
  by_cases hFortyFifth : eps ≤ (1 / 45 : ℝ)
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_le_forty_fifth
      hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc
      hepsPos hFortyFifth halphaLo halphaHi
  · by_cases hAlphaCut : (15 / 41 : ℝ) ≤ alpha
    · exact coveredBySmallerHomothets_ninety_one_of_not_symmetricGroupPolarCertificate
        hcomp hconv hint hcube hMaxDet ha hLower hcMem hc.1 hcRel hcUniq hεPos hεCone
        (fun hSym => not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_forty_fifth_to_forty_fourth
          hc (le_of_not_ge hFortyFifth) hepsHi hAlphaCut halphaHi
          (hasSubcaseTwoBPolarCertificate_of_symmetricGroup hSym))
    · have hDF : alpha * (3 - 12 * eps) < 1 := by
        have hEpsGt : (1 / 45 : ℝ) < eps := not_le.mp hFortyFifth
        have hAlphaLt : alpha < (15 / 41 : ℝ) := not_le.mp hAlphaCut
        nlinarith only [hEpsGt, hepsHi, halphaLo, hAlphaLt]
      exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_outside_window
        hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc
        hepsPos (by linarith only [hepsHi]) halphaLo halphaHi (Or.inr (Or.inr (Or.inl hDF)))

/-- Polar refutation on `0 < eps ≤ 1 / 26` across `15 / 16 ≤ alpha ≤ 1`. -/
theorem not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_top_alpha_twenty_sixth
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps) (hepsHi : eps ≤ (1 / 26 : ℝ))
    (halphaLo : (15 / 16 : ℝ) ≤ alpha) (halphaHi : alpha ≤ 1) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  by_cases hTwentyNinth : eps ≤ (1 / 29 : ℝ)
  · exact not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_top_alpha_twenty_ninth hc
      hepsPos hTwentyNinth halphaLo halphaHi
  · exact refute_ts_box_full hc hepsPos (le_of_not_ge hTwentyNinth) hepsHi halphaLo halphaHi

/-- Unconditional `H_4 ≤ 91` on `0 < eps ≤ 1 / 26` across `15 / 16 ≤ alpha ≤ 1`. -/
theorem coveredBySmallerHomothets_ninety_one_of_threeVsOne_top_alpha_twenty_sixth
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
    (hepsPos : 0 < eps) (hepsHi : eps ≤ (1 / 26 : ℝ))
    (halphaLo : (15 / 16 : ℝ) ≤ alpha) (halphaHi : alpha ≤ 1) :
    CoveredBySmallerHomothets K 91 :=
  coveredBySmallerHomothets_ninety_one_of_not_symmetricGroupPolarCertificate
    hcomp hconv hint hcube hMaxDet ha hLower hcMem hc.1 hcRel hcUniq hεPos hεCone
    (fun hSym => not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_top_alpha_twenty_sixth hc
      hepsPos hepsHi halphaLo halphaHi
      (hasSubcaseTwoBPolarCertificate_of_symmetricGroup hSym))

/-- Polar refutation on `0 < eps ≤ 1 / 30` across `7 / 8 ≤ alpha ≤ 1`. -/
theorem not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_high_alpha_thirtieth
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps) (hepsHi : eps ≤ (1 / 30 : ℝ))
    (halphaLo : (7 / 8 : ℝ) ≤ alpha) (halphaHi : alpha ≤ 1) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  by_cases hThirtySecond : eps ≤ (1 / 32 : ℝ)
  · exact not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_high_alpha_thirty_second hc
      hepsPos hThirtySecond halphaLo halphaHi
  · by_cases hFifteenSixteenths : (15 / 16 : ℝ) ≤ alpha
    · exact not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_top_alpha_twenty_sixth hc
        hepsPos (by linarith only [hepsHi]) hFifteenSixteenths halphaHi
    · by_cases hSplitA : alpha ≤ (29 / 32 : ℝ)
      · exact refute_th_box_one hc hepsPos (le_of_not_ge hThirtySecond) hepsHi halphaLo hSplitA
      · exact refute_th_box_two hc hepsPos (le_of_not_ge hThirtySecond) hepsHi
          (le_of_not_ge hSplitA) (le_of_not_ge hFifteenSixteenths)

/-- Unconditional `H_4 ≤ 91` on `0 < eps ≤ 1 / 30` across `7 / 8 ≤ alpha ≤ 1`. -/
theorem coveredBySmallerHomothets_ninety_one_of_threeVsOne_high_alpha_thirtieth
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
    (hepsPos : 0 < eps) (hepsHi : eps ≤ (1 / 30 : ℝ))
    (halphaLo : (7 / 8 : ℝ) ≤ alpha) (halphaHi : alpha ≤ 1) :
    CoveredBySmallerHomothets K 91 :=
  coveredBySmallerHomothets_ninety_one_of_not_symmetricGroupPolarCertificate
    hcomp hconv hint hcube hMaxDet ha hLower hcMem hc.1 hcRel hcUniq hεPos hεCone
    (fun hSym => not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_high_alpha_thirtieth hc
      hepsPos hepsHi halphaLo halphaHi
      (hasSubcaseTwoBPolarCertificate_of_symmetricGroup hSym))

end

end TruthMines.HadwigerCoveringFourDim
