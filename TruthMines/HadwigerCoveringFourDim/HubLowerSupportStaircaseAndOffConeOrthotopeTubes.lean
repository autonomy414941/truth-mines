import TruthMines.HadwigerCoveringFourDim.HighAlphaTotalSumStaircaseAndMaster
import TruthMines.HadwigerCoveringFourDim.HighAlphaTotalSumStaircaseAndMaster
import TruthMines.HadwigerCoveringFourDim.InnerRingThreeMinorAndGeneralOrthotopeBalls

/-!
# Hub Lower-Support Staircase, Extended Critical `diagFace` Band, and Off-Cone `(2, 2)` Tubes

Building on `HighAlphaTotalSumStaircaseAndMaster.lean` and
`InnerRingThreeMinorAndGeneralOrthotopeBalls.lean`, this module advances the unconditional
`H_4 ≤ 91` attack in three directions:

1. **Universal `yMin ∈ PointPool` Hub Lower-Support & Case-A `3 × 3` Hub-Hub-Blocker Minors (`DG3`)**:
   Pairs each hub `w_i` (`<w_i, c_3 - c_i> = 1`) with `yMin ∈ PointPool` to prove
   `((2 * aLo) / (1 + aLo)) * (1 / 2 - epsMax) ≤ (1 - yMin i) + oFin * (∑ k ≠ i, 3, yMin k) + yMin 3`,
   and pairs `w_0, w_1, w_2, u` in Case A (`0 ≤ u 0, u 1, u 2`) to obtain two `3 × 3`
   hub-hub-blocker determinant bounds, expanding the `3`-vs-`1` staircase to:
   - `0 < eps ≤ 1 / 42` across all `0 ≤ alpha ≤ 1`;
   - `0 < eps ≤ 1 / 36` across `7 / 12 ≤ alpha ≤ 1`;
   - `0 < eps ≤ 1 / 31` across `2 / 3 ≤ alpha ≤ 1`;
   - `0 < eps ≤ 1 / 29` across `3 / 4 ≤ alpha ≤ 1`;
   - `0 < eps ≤ 1 / 22` across `7 / 8 ≤ alpha ≤ 1`;
   - `0 < eps ≤ 1 / 19` across `15 / 16 ≤ alpha ≤ 1`;
   - `0 < eps ≤ 1 / 18` across `31 / 32 ≤ alpha ≤ 1`.
2. **Extended `2`-Dimensional Interior Critical `diagFace` Strip (`DF_0`)**:
   Closes `127 / 1024 ≤ eps ≤ 1 / 8`, `1 ≤ alpha * (3 - 12 * eps) ≤ 1 + 1 / 16384`.
3. **Off-Cone `(2, 2)` Contact Matrices `twoVsTwoContactMatrix` & `3`-vs-`1` Upper-Curve Open Tubes**:
   Certifies explicit `12`-dimensional `S_4`-orbit open `ℓ_∞`-balls via `orthotopeEntryBallRadius`
   around `twoVsTwoContactMatrix` families and `alpha = 1` upper-curve `3`-vs-`1` boundaries.
-/

set_option autoImplicit false

namespace TruthMines.HadwigerCoveringFourDim

open scoped BigOperators Matrix

noncomputable section

/-! ## Section 1: Universal Hub Lower-Support & Case-A `3 × 3` Hub-Hub-Blocker Minors -/

theorem threeVsOne_hub_ymin_lower_support
    {PointPool PolarPool : Set (Fin 4 → ℝ)} {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha aLo epsMax oFin : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps) (hepsHi : eps ≤ epsMax) (hepsQuarter : eps ≤ (1 / 4 : ℝ))
    (haLoNonneg : 0 ≤ aLo) (halphaLo : aLo ≤ alpha) (halphaOne : alpha ≤ 1)
    (hCube : ∀ x ∈ PointPool, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    (hChords : ∀ r : Fin 4, c r ∈ PointPool ∧ c r - stdBasis r ∈ PointPool)
    (hPolar : ∀ v ∈ PolarPool, ∀ x ∈ PointPool, ∀ y ∈ PointPool,
      |∑ r : Fin 4, v r * (x r - y r)| ≤ 1)
    {yMin : Fin 4 → ℝ} (hyMinMem : yMin ∈ PointPool)
    {i : Fin 4} (hi : i ≠ 3) {w : Fin 4 → ℝ}
    (hwMem : w ∈ PolarPool) (hwEq : (∑ r : Fin 4, w r * (c 3 r - c i r)) = 1)
    (_hoFinNonneg : 0 ≤ oFin)
    (hoFin : ∀ k : Fin 4, k ≠ 3 → k ≠ i → w k ≤ oFin) :
    ((2 * aLo) / (1 + aLo)) * (1 / 2 - epsMax) ≤
      (1 - yMin i) + oFin * (∑ k ∈ (Finset.univ.erase (3 : Fin 4)).erase i, yMin k) +
        yMin 3 := by
  have hCoupled := tot_hub_coupled_sum_lower hc hepsPos hepsQuarter haLoNonneg halphaLo halphaOne
    hChords hPolar hi hwMem hwEq
  have hwAbs : ∀ r : Fin 4, -1 ≤ w r ∧ w r ≤ 1 := fun r =>
    abs_le.mp (polar_coord_abs_le_one hChords hPolar hwMem r)
  have hYMinPolar : (∑ r : Fin 4, w r * (c 3 r - yMin r)) ≤ 1 :=
    (abs_le.mp (hPolar w hwMem (c 3) (hChords 3).1 yMin hyMinMem)).2
  have hDiffNonneg : 0 ≤ ∑ r : Fin 4, w r * (yMin r - c i r) := by
    have hId : (∑ r : Fin 4, w r * (yMin r - c i r)) =
        (∑ r : Fin 4, w r * (c 3 r - c i r)) - (∑ r : Fin 4, w r * (c 3 r - yMin r)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      ring
    linarith only [hId, hwEq, hYMinPolar]
  have hSumSplit : ∀ f : Fin 4 → ℝ,
      (∑ r : Fin 4, f r) =
        f i + f 3 + ∑ k ∈ (Finset.univ.erase (3 : Fin 4)).erase i, f k := by
    intro f
    have hThree : (3 : Fin 4) ∈ Finset.univ := Finset.mem_univ 3
    have hiMem : i ∈ Finset.univ.erase (3 : Fin 4) := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
    rw [← Finset.add_sum_erase Finset.univ f hThree,
      ← Finset.add_sum_erase (Finset.univ.erase (3 : Fin 4)) f hiMem]
    ring
  have hMainEq : (∑ r : Fin 4, w r * (yMin r - c i r)) =
      (-w i) * (1 - yMin i) + w 3 * yMin 3 +
        (∑ k ∈ (Finset.univ.erase (3 : Fin 4)).erase i, w k * yMin k) -
        (1 / 2 - eps) * (w 3 + ∑ k ∈ (Finset.univ.erase (3 : Fin 4)).erase i, w k) := by
    rw [hSumSplit (fun r => w r * (yMin r - c i r)),
      hc.1 i, hc.2.1 i 3 hi hi]
    have hOffEq : (∑ k ∈ (Finset.univ.erase (3 : Fin 4)).erase i, w k * (yMin k - c i k)) =
        (∑ k ∈ (Finset.univ.erase (3 : Fin 4)).erase i, w k * yMin k) -
        (1 / 2 - eps) * (∑ k ∈ (Finset.univ.erase (3 : Fin 4)).erase i, w k) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hki : i ≠ k := (Finset.mem_erase.mp hk).1.symm
      rw [hc.2.1 i k hki hi]; ring
    rw [hOffEq]; ring
  have hyCube := fun r => hCube yMin hyMinMem r
  have hWiTerm : (-w i) * (1 - yMin i) ≤ 1 - yMin i := by
    have hOneSub : 0 ≤ 1 - yMin i := by linarith only [(hyCube i).2]
    nlinarith only [(hwAbs i).1, hOneSub]
  have hWThreeTerm : w 3 * yMin 3 ≤ yMin 3 := by
    nlinarith only [(hwAbs 3).2, (hyCube 3).1]
  have hOffTerm : (∑ k ∈ (Finset.univ.erase (3 : Fin 4)).erase i, w k * yMin k) ≤
      oFin * (∑ k ∈ (Finset.univ.erase (3 : Fin 4)).erase i, yMin k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hkNeThree : k ≠ 3 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hkNeI : k ≠ i := (Finset.mem_erase.mp hk).1
    exact mul_le_mul_of_nonneg_right (hoFin k hkNeThree hkNeI) (hyCube k).1
  have hRatioBound : (2 * aLo) / (1 + aLo) ≤ w 3 + ∑ k ∈ (Finset.univ.erase (3 : Fin 4)).erase i, w k := by
    have hId : (2 * aLo) / (1 + aLo) = 1 - (1 - aLo) / (1 + aLo) := by
      have hDen : 1 + aLo ≠ 0 := by linarith only [haLoNonneg]
      field_simp [hDen]; ring
    linarith only [hId, hCoupled]
  have hRatioNonneg : 0 ≤ (2 * aLo) / (1 + aLo) :=
    div_nonneg (by linarith only [haLoNonneg]) (by linarith only [haLoNonneg])
  have hEpsTerm : ((2 * aLo) / (1 + aLo)) * (1 / 2 - epsMax) ≤
      (1 / 2 - eps) * (w 3 + ∑ k ∈ (Finset.univ.erase (3 : Fin 4)).erase i, w k) := by
    have hOne : (1 / 2 - epsMax) * ((2 * aLo) / (1 + aLo)) ≤
        (1 / 2 - eps) * ((2 * aLo) / (1 + aLo)) :=
      mul_le_mul_of_nonneg_right (by linarith only [hepsHi]) hRatioNonneg
    have hTwo : (1 / 2 - eps) * ((2 * aLo) / (1 + aLo)) ≤
        (1 / 2 - eps) * (w 3 + ∑ k ∈ (Finset.univ.erase (3 : Fin 4)).erase i, w k) :=
      mul_le_mul_of_nonneg_left hRatioBound (by linarith only [hepsQuarter])
    linarith only [hOne, hTwo]
  linarith only [hDiffNonneg, hMainEq, hWiTerm, hWThreeTerm, hOffTerm, hEpsTerm]

theorem tot_caseA_threeMinor_bounds
    {PolarPool : Set (Fin 4 → ℝ)}
    (hMaxDet : ∀ wTuple : Fin 4 → (Fin 4 → ℝ), (∀ r, wTuple r ∈ PolarPool) →
      |(Matrix.of wTuple).det| ≤ 1)
    (hBasis : ∀ k : Fin 4, stdBasis k ∈ PolarPool)
    {pMin qMin βNeg oFin : ℝ}
    (hpMinNonneg : 0 ≤ pMin) (hqMinNonneg : 0 ≤ qMin)
    (hβNegNonneg : 0 ≤ βNeg) (_hoFinNonneg : 0 ≤ oFin)
    {wZero wOne wTwo u : Fin 4 → ℝ}
    (hwZeroMem : wZero ∈ PolarPool) (hwOneMem : wOne ∈ PolarPool)
    (hwTwoMem : wTwo ∈ PolarPool) (huMem : u ∈ PolarPool)
    (huZero : 0 ≤ u 0) (huOne : 0 ≤ u 1) (huTwo : 0 ≤ u 2) (huThree : 0 ≤ u 3)
    (hwZ : -1 ≤ wZero 0 ∧ qMin ≤ -wZero 0 ∧ -βNeg ≤ wZero 1 ∧ wZero 1 ≤ oFin ∧
      -βNeg ≤ wZero 2 ∧ wZero 2 ≤ oFin ∧ pMin ≤ wZero 3 ∧ wZero 3 ≤ 1)
    (hwO : -βNeg ≤ wOne 0 ∧ wOne 0 ≤ oFin ∧ -1 ≤ wOne 1 ∧ qMin ≤ -wOne 1 ∧
      -βNeg ≤ wOne 2 ∧ wOne 2 ≤ oFin ∧ pMin ≤ wOne 3 ∧ wOne 3 ≤ 1)
    (hwTw : -βNeg ≤ wTwo 0 ∧ wTwo 0 ≤ oFin ∧ -βNeg ≤ wTwo 1 ∧ wTwo 1 ≤ oFin ∧
      -1 ≤ wTwo 2 ∧ qMin ≤ -wTwo 2 ∧ pMin ≤ wTwo 3 ∧ wTwo 3 ≤ 1) :
    let bMax : ℝ := max βNeg oFin
    ((pMin * qMin - βNeg) / 2) * (u 0 + u 2) +
        (pMin * qMin - βNeg) * u 1 + (qMin ^ 2 - bMax ^ 2) * u 3 ≤ 1 ∧
      (pMin * qMin - βNeg) * (u 0 + u 2) + (qMin ^ 2 - bMax ^ 2) * u 3 ≤ 1 := by
  intro bMax
  have hbMaxNonneg : 0 ≤ bMax := le_trans hβNegNonneg (le_max_left _ _)
  have hPairHelper : ∀ {a b : Fin 4 → ℝ} {cA cB cC : Fin 4},
      -1 ≤ a cA → qMin ≤ -a cA → -βNeg ≤ a cB → a cB ≤ oFin → pMin ≤ a cC → a cC ≤ 1 →
      -βNeg ≤ b cA → b cA ≤ oFin → -1 ≤ b cB → qMin ≤ -b cB → pMin ≤ b cC → b cC ≤ 1 →
      pMin * qMin - βNeg ≤ a cB * b cC - a cC * b cB ∧
      pMin * qMin - βNeg ≤ a cC * b cA - a cA * b cC ∧
      qMin ^ 2 - bMax ^ 2 ≤ a cA * b cB - a cB * b cA := by
    intro a b cA cB cC haALo haAMin haBLo haBHi haCMin haCHi hbALo hbAHi hbBLo hbBMin hbCMin hbCHi
    have hbCNonneg : 0 ≤ b cC := le_trans hpMinNonneg hbCMin
    have haCNonneg : 0 ≤ a cC := le_trans hpMinNonneg haCMin
    have hFirst : pMin * qMin - βNeg ≤ a cB * b cC - a cC * b cB := by
      have hTOne : -βNeg ≤ a cB * b cC := by
        by_cases hSign : 0 ≤ a cB
        · have hProdNonneg : 0 ≤ a cB * b cC := mul_nonneg hSign hbCNonneg
          linarith only [hβNegNonneg, hProdNonneg]
        · have hNegGe : 0 ≤ -a cB := by linarith only [not_le.mp hSign]
          have hProdLe : (-a cB) * b cC ≤ βNeg * 1 :=
            mul_le_mul (by linarith only [haBLo]) hbCHi hbCNonneg hβNegNonneg
          linarith only [hProdLe]
      have hTTwo : pMin * qMin ≤ a cC * (-b cB) :=
        mul_le_mul haCMin hbBMin hqMinNonneg haCNonneg
      linarith only [hTOne, hTTwo]
    have hSecond : pMin * qMin - βNeg ≤ a cC * b cA - a cA * b cC := by
      have hTOne : -βNeg ≤ a cC * b cA := by
        by_cases hSign : 0 ≤ b cA
        · have hProdNonneg : 0 ≤ a cC * b cA := mul_nonneg haCNonneg hSign
          linarith only [hβNegNonneg, hProdNonneg]
        · have hProdLe : a cC * (-b cA) ≤ 1 * βNeg :=
            mul_le_mul haCHi (by linarith only [hbALo]) (by linarith only [not_le.mp hSign]) zero_le_one
          linarith only [hProdLe]
      have hTTwo : pMin * qMin ≤ b cC * (-a cA) :=
        mul_le_mul hbCMin haAMin hqMinNonneg hbCNonneg
      linarith only [hTOne, hTTwo]
    have hThird : qMin ^ 2 - bMax ^ 2 ≤ a cA * b cB - a cB * b cA := by
      have haBAbs : |a cB| ≤ bMax := abs_le.mpr
        ⟨by linarith only [haBLo, le_max_left βNeg oFin],
         by linarith only [haBHi, le_max_right βNeg oFin]⟩
      have hbAAbs : |b cA| ≤ bMax := abs_le.mpr
        ⟨by linarith only [hbALo, le_max_left βNeg oFin],
         by linarith only [hbAHi, le_max_right βNeg oFin]⟩
      have hOffAbs : |a cB * b cA| ≤ bMax ^ 2 := by
        rw [abs_mul, sq]
        exact mul_le_mul haBAbs hbAAbs (abs_nonneg _) hbMaxNonneg
      have hOffLe : a cB * b cA ≤ bMax ^ 2 := (abs_le.mp hOffAbs).2
      have hDiagGe : qMin ^ 2 ≤ (-a cA) * (-b cB) := by
        rw [sq]; exact mul_le_mul haAMin hbBMin hqMinNonneg (by linarith only [hqMinNonneg, haAMin])
      linarith only [hOffLe, hDiagGe]
    exact ⟨hFirst, hSecond, hThird⟩
  have hDetZO : (pMin * qMin - βNeg) * u 0 + (pMin * qMin - βNeg) * u 1 +
      (qMin ^ 2 - bMax ^ 2) * u 3 ≤ 1 := by
    obtain ⟨hC0, hC1, hC3⟩ := hPairHelper (a := wZero) (b := wOne) (cA := 0) (cB := 1) (cC := 3)
      hwZ.1 hwZ.2.1 hwZ.2.2.1 hwZ.2.2.2.1 hwZ.2.2.2.2.2.2.1 hwZ.2.2.2.2.2.2.2
      hwO.1 hwO.2.1 hwO.2.2.1 hwO.2.2.2.1 hwO.2.2.2.2.2.2.1 hwO.2.2.2.2.2.2.2
    have hRaw := (abs_le.mp (hMaxDet ![wZero, wOne, u, stdBasis 2] fun idx =>
      match idx with
      | ⟨0, _⟩ => hwZeroMem | ⟨1, _⟩ => hwOneMem | ⟨2, _⟩ => huMem | ⟨3, _⟩ => hBasis 2)).1
    have hNeg : -(Matrix.of ![wZero, wOne, u, stdBasis 2]).det ≤ 1 := by linarith only [hRaw]
    rw [apex_det_four_rows_eq] at hNeg
    dsimp [apexDetThreeCols, stdBasis] at hNeg
    norm_num at hNeg
    have hM0 := mul_le_mul_of_nonneg_right hC0 huZero
    have hMFirst := mul_le_mul_of_nonneg_right hC1 huOne
    have hM3 := mul_le_mul_of_nonneg_right hC3 huThree
    linarith only [hNeg, hM0, hMFirst, hM3]
  have hDetTwO : (pMin * qMin - βNeg) * u 2 + (pMin * qMin - βNeg) * u 1 +
      (qMin ^ 2 - bMax ^ 2) * u 3 ≤ 1 := by
    obtain ⟨hC2, hC1, hC3⟩ := hPairHelper (a := wTwo) (b := wOne) (cA := 2) (cB := 1) (cC := 3)
      hwTw.2.2.2.2.1 hwTw.2.2.2.2.2.1 hwTw.2.2.1 hwTw.2.2.2.1 hwTw.2.2.2.2.2.2.1 hwTw.2.2.2.2.2.2.2
      hwO.2.2.2.2.1 hwO.2.2.2.2.2.1 hwO.2.2.1 hwO.2.2.2.1 hwO.2.2.2.2.2.2.1 hwO.2.2.2.2.2.2.2
    have hRaw := (abs_le.mp (hMaxDet ![wTwo, wOne, u, stdBasis 0] fun idx =>
      match idx with
      | ⟨0, _⟩ => hwTwoMem | ⟨1, _⟩ => hwOneMem | ⟨2, _⟩ => huMem | ⟨3, _⟩ => hBasis 0)).2
    rw [apex_det_four_rows_eq] at hRaw
    dsimp [apexDetThreeCols, stdBasis] at hRaw
    norm_num at hRaw
    have hMSecond := mul_le_mul_of_nonneg_right hC2 huTwo
    have hMFirst := mul_le_mul_of_nonneg_right hC1 huOne
    have hM3 := mul_le_mul_of_nonneg_right hC3 huThree
    linarith only [hRaw, hMSecond, hMFirst, hM3]
  have hDetZTw : (pMin * qMin - βNeg) * (u 0 + u 2) + (qMin ^ 2 - bMax ^ 2) * u 3 ≤ 1 := by
    obtain ⟨hC0, hC2, hC3⟩ := hPairHelper (a := wZero) (b := wTwo) (cA := 0) (cB := 2) (cC := 3)
      hwZ.1 hwZ.2.1 hwZ.2.2.2.2.1 hwZ.2.2.2.2.2.1 hwZ.2.2.2.2.2.2.1 hwZ.2.2.2.2.2.2.2
      hwTw.1 hwTw.2.1 hwTw.2.2.2.2.1 hwTw.2.2.2.2.2.1 hwTw.2.2.2.2.2.2.1 hwTw.2.2.2.2.2.2.2
    have hRaw := (abs_le.mp (hMaxDet ![wZero, wTwo, u, stdBasis 1] fun idx =>
      match idx with
      | ⟨0, _⟩ => hwZeroMem | ⟨1, _⟩ => hwTwoMem | ⟨2, _⟩ => huMem | ⟨3, _⟩ => hBasis 1)).2
    rw [apex_det_four_rows_eq] at hRaw
    dsimp [apexDetThreeCols, stdBasis] at hRaw
    norm_num at hRaw
    have hM0 := mul_le_mul_of_nonneg_right hC0 huZero
    have hMSecond := mul_le_mul_of_nonneg_right hC2 huTwo
    have hM3 := mul_le_mul_of_nonneg_right hC3 huThree
    linarith only [hRaw, hM0, hMSecond, hM3]
  exact ⟨by linarith only [hDetZO, hDetTwO], hDetZTw⟩

theorem tot_caseB_neg_minor
    {PolarPool : Set (Fin 4 → ℝ)}
    (hMaxDet : ∀ wTuple : Fin 4 → (Fin 4 → ℝ), (∀ r, wTuple r ∈ PolarPool) →
      |(Matrix.of wTuple).det| ≤ 1)
    (hBasis : ∀ k : Fin 4, stdBasis k ∈ PolarPool)
    {pMin : ℝ}
    {w u : Fin 4 → ℝ} (hwMem : w ∈ PolarPool) (huMem : u ∈ PolarPool)
    {i : Fin 4} (hi : i ≠ 3)
    (hpW : pMin ≤ w 3) (hwLo : -1 ≤ w i)
    (huNeg : u i ≤ 0) (huThree : 0 ≤ u 3) :
    pMin * (-u i) - u 3 ≤ 1 := by
  have hMinRaw := (abs_le.mp (tot_twoByTwo_minor_abs_le_one hMaxDet hBasis hwMem huMem hi)).2
  have hNegNonneg : 0 ≤ -u i := by linarith only [huNeg]
  have hP := mul_le_mul_of_nonneg_right hpW hNegNonneg
  have hQ := mul_le_mul_of_nonneg_right hwLo huThree
  linarith only [hMinRaw, hP, hQ]

theorem threeVsOne_hub_ymin_width_boost
    {PointPool PolarPool : Set (Fin 4 → ℝ)} {c : Fin 4 → (Fin 4 → ℝ)}
    {eps alpha epsLo epsMax aLo aHi oFin : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps) (hepsLo : epsLo ≤ eps) (hepsHi : eps ≤ epsMax) (hEpsLoNonneg : 0 ≤ epsLo)
    (hEpsQuarter : eps ≤ (1 / 4 : ℝ))
    (haLoNonneg : 0 ≤ aLo) (halphaLo : aLo ≤ alpha) (halphaHi : alpha ≤ aHi) (haHiLeOne : aHi ≤ 1)
    (hCube : ∀ x ∈ PointPool, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    (hChords : ∀ r : Fin 4, c r ∈ PointPool ∧ c r - stdBasis r ∈ PointPool)
    (hPolar : ∀ v ∈ PolarPool, ∀ x ∈ PointPool, ∀ y ∈ PointPool,
      |∑ r : Fin 4, v r * (x r - y r)| ≤ 1)
    {u yMin wNeg : Fin 4 → ℝ} (hyMinMem : yMin ∈ PointPool)
    {negIdx posIdx : Fin 4} (hSym : (negIdx = 0 ∧ posIdx = 2) ∨ (negIdx = 2 ∧ posIdx = 0))
    (hwMem : wNeg ∈ PolarPool)
    (hwEq : (∑ r : Fin 4, wNeg r * (c 3 r - c negIdx r)) = 1)
    (hoFinNonneg : 0 ≤ oFin) (hoFinLeOne : oFin ≤ 1)
    (hoFin : ∀ k : Fin 4, k ≠ 3 → k ≠ negIdx → wNeg k ≤ oFin)
    (hWid : (∑ k : Fin 4, u k * (c 3 k - yMin k)) = 1)
    (huNeg : u negIdx < 0) (huPos : 0 ≤ u posIdx) (huOnePos : 0 < u 1) (huThree : 0 ≤ u 3)
    (hNegPos : -u negIdx ≤ u posIdx)
    (hNegBound : (1 / 2 + alpha * eps) * (-u negIdx) ≤
      (1 / 2 + eps) * u 3 + (1 + alpha) * eps * (u 1 + u posIdx)) :
    let lam : ℝ := (1 / 2 + aLo * epsLo) / (1 / 2 + epsMax)
    let extra : ℝ := (1 + aHi) * epsMax / (1 / 2 + epsMax)
    let hubLb : ℝ := ((2 * aLo) / (1 + aLo)) * (1 / 2 - epsMax)
    (1 ≤ (1 / 2 + aHi * epsMax + (1 + oFin) * extra) * (u 1 + u posIdx) +
        ((1 / 2 - aLo * epsLo) - lam * hubLb) * (-u negIdx) + (1 + oFin) * u 3) ∧
    (1 ≤ (1 / 2 + aHi * epsMax + extra + oFin) * u posIdx +
        ((1 / 2 - aLo * epsLo) - lam * hubLb) * (-u negIdx) +
        (1 / 2 + aHi * epsMax + extra) * u 1 + u 3) := by
  intro lam extra hubLb
  have hAlphaOne : alpha ≤ 1 := le_trans halphaHi haHiLeOne
  have hNegNonneg : 0 ≤ -u negIdx := by linarith only [huNeg]
  have hHalfEpsMaxPos : 0 < 1 / 2 + epsMax := by linarith only [hepsPos, hepsHi]
  have hLamNonneg : 0 ≤ lam :=
    div_nonneg (by nlinarith only [haLoNonneg, hEpsLoNonneg]) (le_of_lt hHalfEpsMaxPos)
  have hLamLeOne : lam ≤ 1 := by
    dsimp [lam]; rw [div_le_one hHalfEpsMaxPos]
    have hAOne : aLo ≤ 1 := le_trans halphaLo hAlphaOne
    nlinarith only [hepsPos, hepsHi, hEpsLoNonneg, hepsLo, haLoNonneg, hAOne]
  have hLamNegUpper : lam * (-u negIdx) ≤ u 3 + extra * (u 1 + u posIdx) := by
    have hAEpsLo : aLo * epsLo ≤ alpha * eps :=
      mul_le_mul halphaLo hepsLo hEpsLoNonneg (le_trans haLoNonneg halphaLo)
    have hAEpsHi : (1 + alpha) * eps ≤ (1 + aHi) * epsMax :=
      mul_le_mul (by linarith only [halphaHi]) hepsHi (le_of_lt hepsPos)
        (by linarith only [haLoNonneg, halphaLo, halphaHi])
    have hUpPos : 0 ≤ u 1 + u posIdx := add_nonneg (le_of_lt huOnePos) huPos
    have hStepFirst : (1 / 2 + aLo * epsLo) * (-u negIdx) ≤ (1 / 2 + alpha * eps) * (-u negIdx) :=
      mul_le_mul_of_nonneg_right (by linarith only [hAEpsLo]) hNegNonneg
    have hStepSecond : (1 / 2 + eps) * u 3 + (1 + alpha) * eps * (u 1 + u posIdx) ≤
        (1 / 2 + epsMax) * u 3 + (1 + aHi) * epsMax * (u 1 + u posIdx) := by
      have hA := mul_le_mul_of_nonneg_right
        (show 1 / 2 + eps ≤ 1 / 2 + epsMax by linarith only [hepsHi]) huThree
      have hB := mul_le_mul_of_nonneg_right hAEpsHi hUpPos
      linarith only [hA, hB]
    have hComb : (1 / 2 + aLo * epsLo) * (-u negIdx) ≤
        (1 / 2 + epsMax) * (u 3 + extra * (u 1 + u posIdx)) := by
      have hEq : (1 / 2 + epsMax) * (u 3 + extra * (u 1 + u posIdx)) =
          (1 / 2 + epsMax) * u 3 + (1 + aHi) * epsMax * (u 1 + u posIdx) := by
        have hExMul : (1 / 2 + epsMax) * extra = (1 + aHi) * epsMax :=
          mul_div_cancel₀ _ (ne_of_gt hHalfEpsMaxPos)
        calc (1 / 2 + epsMax) * (u 3 + extra * (u 1 + u posIdx))
            = (1 / 2 + epsMax) * u 3 + ((1 / 2 + epsMax) * extra) * (u 1 + u posIdx) := by ring
          _ = (1 / 2 + epsMax) * u 3 + (1 + aHi) * epsMax * (u 1 + u posIdx) := by rw [hExMul]
      linarith only [hNegBound, hStepFirst, hStepSecond, hEq]
    have hDiv := div_le_div_of_nonneg_right hComb (le_of_lt hHalfEpsMaxPos)
    have hLhs : (1 / 2 + aLo * epsLo) * (-u negIdx) / (1 / 2 + epsMax) = lam * (-u negIdx) := by
      dsimp [lam]; ring
    have hRhs : (1 / 2 + epsMax) * (u 3 + extra * (u 1 + u posIdx)) / (1 / 2 + epsMax) =
        u 3 + extra * (u 1 + u posIdx) :=
      mul_div_cancel_left₀ _ (ne_of_gt hHalfEpsMaxPos)
    linarith only [hDiv, hLhs, hRhs]
  have hyCube := fun r => hCube yMin hyMinMem r
  have hWidExpanded :
      1 = (1 / 2 + alpha * eps) * (u 1 + u posIdx) + (1 / 2 - alpha * eps) * (-u negIdx) -
        (1 - yMin negIdx) * (-u negIdx) - u 1 * yMin 1 - u posIdx * yMin posIdx +
        u 3 * (1 - yMin 3) := by
    simp only [Fin.sum_univ_four, Fin.isValue, hc.1 3, hc.2.2 0 (by decide),
      hc.2.2 1 (by decide), hc.2.2 2 (by decide)] at hWid
    rcases hSym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith only [hWid]
  have hNegIdxNeThree : negIdx ≠ 3 := by rcases hSym with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hSupRaw := threeVsOne_hub_ymin_lower_support hc hepsPos hepsHi hEpsQuarter
    haLoNonneg halphaLo hAlphaOne hCube hChords hPolar hyMinMem hNegIdxNeThree
    hwMem hwEq hoFinNonneg hoFin
  have hSupSplit : hubLb ≤ (1 - yMin negIdx) + oFin * (yMin 1 + yMin posIdx) + yMin 3 := by
    rcases hSym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hSet : (Finset.univ.erase (3 : Fin 4)).erase 0 = {1, 2} := by decide
      rw [hSet, Finset.sum_pair (by decide)] at hSupRaw; exact hSupRaw
    · have hSet : (Finset.univ.erase (3 : Fin 4)).erase 2 = {0, 1} := by decide
      rw [hSet, Finset.sum_pair (by decide), add_comm (yMin 0) (yMin 1)] at hSupRaw
      exact hSupRaw
  have hScaledSup := mul_le_mul_of_nonneg_left hSupSplit (mul_nonneg hLamNonneg hNegNonneg)
  have hOneSubNonneg : 0 ≤ 1 - yMin negIdx := by linarith only [(hyCube negIdx).2]
  have hLamOneSub : lam * (-u negIdx) * (1 - yMin negIdx) ≤ (1 - yMin negIdx) * (-u negIdx) := by
    have hM := mul_le_mul_of_nonneg_right hLamLeOne (mul_nonneg hNegNonneg hOneSubNonneg)
    linarith only [hM]
  have hExNonneg : 0 ≤ extra * (u 1 + u posIdx) :=
    mul_nonneg (div_nonneg (mul_nonneg (by linarith only [haLoNonneg, halphaLo, halphaHi])
      (by linarith only [hepsPos, hepsHi])) (le_of_lt hHalfEpsMaxPos))
      (add_nonneg (le_of_lt huOnePos) huPos)
  have hYMinThree : lam * (-u negIdx) * yMin 3 ≤ u 3 * yMin 3 + extra * (u 1 + u posIdx) := by
    have hMFirst := mul_le_mul_of_nonneg_right hLamNegUpper (hyCube 3).1
    have hMSecond : extra * (u 1 + u posIdx) * yMin 3 ≤ extra * (u 1 + u posIdx) := by
      nlinarith only [hExNonneg, (hyCube 3).2]
    linarith only [hMFirst, hMSecond]
  have hPosCancel : lam * (-u negIdx) * oFin * yMin posIdx ≤ u posIdx * yMin posIdx := by
    have hL : lam * (-u negIdx) * oFin ≤ u posIdx := by
      have hOne : lam * (-u negIdx) * oFin ≤ lam * (-u negIdx) := by
        have hM := mul_le_mul_of_nonneg_left hoFinLeOne (mul_nonneg hLamNonneg hNegNonneg)
        linarith only [hM]
      have hTwo : lam * (-u negIdx) ≤ -u negIdx := by
        have hM := mul_le_mul_of_nonneg_right hLamLeOne hNegNonneg
        linarith only [hM]
      linarith only [hOne, hTwo, hNegPos]
    exact mul_le_mul_of_nonneg_right hL (hyCube posIdx).1
  have hAEpsHi : alpha * eps ≤ aHi * epsMax :=
    mul_le_mul halphaHi hepsHi (le_of_lt hepsPos) (le_trans haLoNonneg (le_trans halphaLo halphaHi))
  have hAEpsLo : aLo * epsLo ≤ alpha * eps :=
    mul_le_mul halphaLo hepsLo hEpsLoNonneg (le_trans haLoNonneg halphaLo)
  have hBaseWid : (1 / 2 + alpha * eps) * (u 1 + u posIdx) + (1 / 2 - alpha * eps) * (-u negIdx) ≤
      (1 / 2 + aHi * epsMax) * (u 1 + u posIdx) + (1 / 2 - aLo * epsLo) * (-u negIdx) := by
    have hA := mul_le_mul_of_nonneg_right
      (show 1 / 2 + alpha * eps ≤ 1 / 2 + aHi * epsMax by linarith only [hAEpsHi])
      (add_nonneg (le_of_lt huOnePos) huPos)
    have hB := mul_le_mul_of_nonneg_right
      (show 1 / 2 - alpha * eps ≤ 1 / 2 - aLo * epsLo by linarith only [hAEpsLo]) hNegNonneg
    linarith only [hA, hB]
  have hYMinOneDrop : 0 ≤ u 1 * yMin 1 := mul_nonneg (le_of_lt huOnePos) (hyCube 1).1
  constructor
  · have hOFinYOne : lam * (-u negIdx) * oFin * yMin 1 ≤
        oFin * u 3 + oFin * extra * (u 1 + u posIdx) := by
      have hA : lam * (-u negIdx) * yMin 1 ≤ u 3 + extra * (u 1 + u posIdx) := by
        have hMFirst := mul_le_mul_of_nonneg_right hLamNegUpper (hyCube 1).1
        have hMSecond : (u 3 + extra * (u 1 + u posIdx)) * yMin 1 ≤ u 3 + extra * (u 1 + u posIdx) := by
          nlinarith only [huThree, hExNonneg, (hyCube 1).2]
        linarith only [hMFirst, hMSecond]
      nlinarith only [hoFinNonneg, hA]
    linarith only [hWidExpanded, hBaseWid, hScaledSup, hLamOneSub, hYMinThree, hPosCancel,
      hOFinYOne, hYMinOneDrop]
  · have hOFinYOne : lam * (-u negIdx) * oFin * yMin 1 ≤ oFin * u posIdx := by
      have hL : lam * (-u negIdx) ≤ u posIdx := by
        have hM := mul_le_mul_of_nonneg_right hLamLeOne hNegNonneg
        linarith only [hM, hNegPos]
      have hLSecond : lam * (-u negIdx) * yMin 1 ≤ u posIdx := by
        have hM := mul_le_mul_of_nonneg_right hL (hyCube 1).1
        have hMSecond : u posIdx * yMin 1 ≤ u posIdx := by
          nlinarith only [huPos, (hyCube 1).2]
        linarith only [hM, hMSecond]
      have hMThird := mul_le_mul_of_nonneg_left hLSecond hoFinNonneg
      linarith only [hMThird]
    linarith only [hWidExpanded, hBaseWid, hScaledSup, hLamOneSub, hYMinThree, hPosCancel,
      hOFinYOne, hYMinOneDrop]

theorem not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_hubSupport_box
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    {epsLo epsMax aLo aHi dPFin dQFin oFin sFin : ℝ} {sched : List (ℝ × ℝ)}
    {yAFirst yASecond yAThird yAFourth yAFifth yASixth yASeventh yAEighth yANinth : ℝ}
    {yBFirst yBSecond yBThird yBFourth yBFifth yBSixth yBSeventh yBEighth yBNinth : ℝ}
    {cPos cNeg cUOne cUThree : ℝ}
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
    (hyAEighth : 0 ≤ yAEighth) (hyANinth : 0 ≤ yANinth)
    (hyASumLtOne : yAThird + yAFourth + yAFifth + yASixth + yASeventh + yAEighth + yANinth < 1)
    (hyBFirst : 0 ≤ yBFirst) (hyBSecond : 0 ≤ yBSecond)
    (hyBThird : 0 ≤ yBThird) (hyBFourth : 0 ≤ yBFourth)
    (hyBFifth : 0 ≤ yBFifth) (hyBSixth : 0 ≤ yBSixth)
    (hyBSeventh : 0 ≤ yBSeventh) (hyBEighth : 0 ≤ yBEighth) (hyBNinth : 0 ≤ yBNinth)
    (hyBSumLtOne : yBFifth + yBSixth + yBSeventh + yBEighth + yBNinth < 1)
    (hAS :
      let rMin : ℝ := (1 - 2 * epsMax) / (1 + 2 * epsMax)
      let βNeg : ℝ := min (1 - rMin * (1 - dQFin)) ((1 - aLo) / (1 + aLo) + oFin)
      let bMax : ℝ := max βNeg oFin
      let dMax : ℝ := (1 - rMin ^ 2) / rMin
      let mU : ℝ := (1 - dPFin) * (1 - dQFin) - βNeg
      (1 / 2 + aHi * epsMax) + yAFirst * (1 / 2 + aHi) - yASecond * (epsLo / 2) ≤
        yAThird * max ((1 - dQFin) ^ 2 - (1 - aLo) / (1 + aLo) -
            2 * oFin * (1 - (1 - dPFin) * (1 - dQFin)) - 3 * bMax ^ 2)
          ((1 - dPFin) * (1 - dQFin) ^ 2 - 2 * βNeg - 3 * bMax ^ 2) +
        yAFifth * (rMin / 2) + yASixth * rMin + yASeventh * (rMin ^ 2 - dMax) +
        yAEighth * (mU / 2) + yANinth * mU)
    (hAUOne :
      let rMin : ℝ := (1 - 2 * epsMax) / (1 + 2 * epsMax)
      let βNeg : ℝ := min (1 - rMin * (1 - dQFin)) ((1 - aLo) / (1 + aLo) + oFin)
      let bMax : ℝ := max βNeg oFin
      let dMax : ℝ := (1 - rMin ^ 2) / rMin
      let mU : ℝ := (1 - dPFin) * (1 - dQFin) - βNeg
      (1 / 2 + aHi * epsMax) - yAFirst * (1 - aHi) + yASecond * (1 / 2 - epsLo) ≤
        yAThird * max ((1 - dQFin) ^ 2 - (1 - aLo) / (1 + aLo) -
            2 * oFin * (1 - (1 - dPFin) * (1 - dQFin)) - 3 * bMax ^ 2)
          ((1 - dPFin) * (1 - dQFin) ^ 2 - 2 * βNeg - 3 * bMax ^ 2) +
        yAFourth * (1 - dPFin) + yAFifth * rMin + yASeventh * (rMin ^ 2 - dMax ^ 2) +
        yAEighth * mU)
    (hAUThree :
      let rMin : ℝ := (1 - 2 * epsMax) / (1 + 2 * epsMax)
      let βNeg : ℝ := min (1 - rMin * (1 - dQFin)) ((1 - aLo) / (1 + aLo) + oFin)
      let bMax : ℝ := max βNeg oFin
      1 - yASecond * (1 / 2 + epsLo) ≤
        yAThird * ((1 - dQFin) ^ 3 - 2 * bMax ^ 3 - 3 * bMax ^ 2) +
        yAFourth * (1 - dQFin) + (yAEighth + yANinth) * ((1 - dQFin) ^ 2 - bMax ^ 2))
    (hBWidthMode :
      let lam : ℝ := (1 / 2 + aLo * epsLo) / (1 / 2 + epsMax)
      let extra : ℝ := (1 + aHi) * epsMax / (1 / 2 + epsMax)
      let hubLb : ℝ := ((2 * aLo) / (1 + aLo)) * (1 / 2 - epsMax)
      (cPos = 1 / 2 + aHi * epsMax ∧ cNeg = 1 / 2 - aLo * epsLo ∧
        cUOne = 1 / 2 + aHi * epsMax ∧ cUThree = 1) ∨
      (cPos = 1 / 2 + aHi * epsMax + extra + oFin ∧ cNeg = (1 / 2 - aLo * epsLo) - lam * hubLb ∧
        cUOne = 1 / 2 + aHi * epsMax + extra ∧ cUThree = 1 ∧ oFin ≤ 1) ∨
      (cPos = 1 / 2 + aHi * epsMax + (1 + oFin) * extra ∧ cNeg = (1 / 2 - aLo * epsLo) - lam * hubLb ∧
        cUOne = 1 / 2 + aHi * epsMax + (1 + oFin) * extra ∧ cUThree = 1 + oFin ∧ oFin ≤ 1))
    (hBPos :
      let rMin : ℝ := (1 - 2 * epsMax) / (1 + 2 * epsMax)
      let βNeg : ℝ := min (1 - rMin * (1 - dQFin)) ((1 - aLo) / (1 + aLo) + oFin)
      cPos + yBFirst * (1 / 2 + aHi) - yBSecond * (epsLo / 2) +
        yBThird * ((1 + aHi) * epsMax) + yBFourth ≤
        yBFifth * ((1 - dPFin) * (1 - dQFin) - βNeg) + yBSixth * rMin + yBNinth * rMin)
    (hBNeg :
      let rMin : ℝ := (1 - 2 * epsMax) / (1 + 2 * epsMax)
      cNeg - yBFirst * (1 / 2 + aHi) + yBSecond * (epsLo / 2) -
        yBThird * (1 / 2 + aLo * epsLo) - yBFourth ≤
        -yBSixth * rMin + yBEighth * (1 - dPFin))
    (hBUOne :
      let rMin : ℝ := (1 - 2 * epsMax) / (1 + 2 * epsMax)
      let βNeg : ℝ := min (1 - rMin * (1 - dQFin)) ((1 - aLo) / (1 + aLo) + oFin)
      cUOne - yBFirst * (1 - aHi) + yBSecond * (1 / 2 - epsLo) +
        yBThird * ((1 + aHi) * epsMax) ≤
        yBFifth * ((1 - dPFin) * (1 - dQFin) - βNeg) + yBSeventh * (1 - dPFin) + yBNinth * rMin)
    (hBUThree :
      let rMin : ℝ := (1 - 2 * epsMax) / (1 + 2 * epsMax)
      let βNeg : ℝ := min (1 - rMin * (1 - dQFin)) ((1 - aLo) / (1 + aLo) + oFin)
      let bMax : ℝ := max βNeg oFin
      cUThree - yBSecond * (1 / 2 + epsLo) + yBThird * (1 / 2 + epsMax) ≤
        yBFifth * ((1 - dQFin) ^ 2 - bMax ^ 2) + yBSeventh * (1 - dQFin) - yBEighth) :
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
      dsimp [rMin]; field_simp [ne_of_gt hDenPos, ne_of_gt hNumPos]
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
    have hThreeMinor := tot_caseA_threeMinor_bounds hMaxDet hBasis
      (le_of_lt hPMinPos) (le_of_lt hQMinPos) hβNegNonneg hoFinNonneg
      hwZeroMem hwOneMem hwTwoMem huMem huZero (le_of_lt huOnePos) huTwo huThree
      ⟨(hSelfPolar wZero hwZeroMem 0).1, by linarith only [hdZ.2],
       hOffLo 0 1 (by decide) (by decide) (by decide), hoFin 0 1 (by decide) (by decide) (by decide),
       hOffLo 0 2 (by decide) (by decide) (by decide), hoFin 0 2 (by decide) (by decide) (by decide),
       by linarith only [hdZ.1], (hSelfPolar wZero hwZeroMem 3).2⟩
      ⟨hOffLo 1 0 (by decide) (by decide) (by decide), hoFin 1 0 (by decide) (by decide) (by decide),
       (hSelfPolar wOne hwOneMem 1).1, by linarith only [hdO.2],
       hOffLo 1 2 (by decide) (by decide) (by decide), hoFin 1 2 (by decide) (by decide) (by decide),
       by linarith only [hdO.1], (hSelfPolar wOne hwOneMem 3).2⟩
      ⟨hOffLo 2 0 (by decide) (by decide) (by decide), hoFin 2 0 (by decide) (by decide) (by decide),
       hOffLo 2 1 (by decide) (by decide) (by decide), hoFin 2 1 (by decide) (by decide) (by decide),
       (hSelfPolar wTwo hwTwoMem 2).1, by linarith only [hdTw.2],
       by linarith only [hdTw.1], (hSelfPolar wTwo hwTwoMem 3).2⟩
    have hEighthIneq := hThreeMinor.1
    have hNinthIneq := hThreeMinor.2
    dsimp only at hAS hAUOne hAUThree hEighthIneq hNinthIneq
    dsimp only [pMin, qMin, βNeg, ratioLo, rMin] at hDetA hWOneUMinor hFifthIneq hSixthIneq hSeventhIneq hEighthIneq hNinthIneq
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
    have hScEighth := mul_le_mul_of_nonneg_left hEighthIneq hyAEighth
    have hScNinth := mul_le_mul_of_nonneg_left hNinthIneq hyANinth
    have hTermS := mul_le_mul_of_nonneg_right hAS hSNonneg
    have hTermUOne := mul_le_mul_of_nonneg_right hAUOne (le_of_lt huOnePos)
    have hTermUThree := mul_le_mul_of_nonneg_right hAUThree huThree
    have hSId : u 0 + u 1 + u 2 = u 1 + s := by dsimp [s]; ring
    have hSIdPair : u 0 + u 2 = s := rfl
    rw [hSId] at hScThird
    rw [hSIdPair] at hScEighth hScNinth
    linarith only [hWidUnif, hSlAOne, hSlATwo, hScThird, hScFourth, hScFifth, hScSixth,
      hScSeventh, hScEighth, hScNinth, hTermS, hTermUOne, hTermUThree, hyASumLtOne]
  · let posSum : ℝ := max (u 0) 0 + max (u 2) 0
    let negSum : ℝ := max (-u 0) 0 + max (-u 2) 0
    have hPosNonneg : 0 ≤ posSum := add_nonneg (le_max_right _ _) (le_max_right _ _)
    have hNegNonneg : 0 ≤ negSum := add_nonneg (le_max_right _ _) (le_max_right _ _)
    have hDecomp : u 0 + u 2 = posSum - negSum := by
      have hDecompZ : u 0 = max (u 0) 0 - max (-u 0) 0 := by
        rcases le_total 0 (u 0) with h | h
        · rw [max_eq_left h, max_eq_right (by linarith only [h])]; ring
        · rw [max_eq_right h, max_eq_left (by linarith only [h])]; ring
      have hDecompTw : u 2 = max (u 2) 0 - max (-u 2) 0 := by
        rcases le_total 0 (u 2) with h | h
        · rw [max_eq_left h, max_eq_right (by linarith only [h])]; ring
        · rw [max_eq_right h, max_eq_left (by linarith only [h])]; ring
      dsimp [posSum, negSum]; linarith only [hDecompZ, hDecompTw]
    have hNegPos : negSum ≤ posSum := by linarith only [hSumNonneg, hDecomp]
    have hTiltB : (1 - aHi) * u 1 ≤ (1 / 2 + aHi) * (posSum - negSum) := by
      rw [← hDecomp]; exact hTiltUnif
    have hDirB : (1 / 2 + epsLo) * u 3 + (epsLo / 2) * (posSum - negSum) ≤
        (1 / 2 - epsLo) * u 1 := by
      rw [← hDecomp]; exact hDirUnif
    have hNegUnif : (1 / 2 + aLo * epsLo) * negSum ≤
        (1 / 2 + epsMax) * u 3 + (1 + aHi) * epsMax * (u 1 + posSum) := by
      have hAEpsHiPlus : (1 + alpha) * eps ≤ (1 + aHi) * epsMax :=
        mul_le_mul (by linarith only [halphaHi]) hepsHi (le_of_lt hepsPos)
          (by linarith only [haLoNonneg, halphaLo, halphaHi])
      have hUnifLo : (1 / 2 + aLo * epsLo) * negSum ≤ (1 / 2 + alpha * eps) * negSum :=
        mul_le_mul_of_nonneg_right
          (show 1 / 2 + aLo * epsLo ≤ 1 / 2 + alpha * eps by linarith only [hAEpsLo]) hNegNonneg
      have hUnifHi : (1 / 2 + eps) * u 3 + (1 + alpha) * eps * (u 1 + posSum) ≤
          (1 / 2 + epsMax) * u 3 + (1 + aHi) * epsMax * (u 1 + posSum) := by
        have hA := mul_le_mul_of_nonneg_right
          (show 1 / 2 + eps ≤ 1 / 2 + epsMax by linarith only [hepsHi]) huThree
        have hB := mul_le_mul_of_nonneg_right hAEpsHiPlus (add_nonneg (le_of_lt huOnePos) hPosNonneg)
        linarith only [hA, hB]
      dsimp [posSum, negSum] at hUnifLo hUnifHi ⊢
      linarith only [hNegBound, hUnifLo, hUnifHi]
    have hSixthB : rMin * (posSum - negSum) ≤ 1 := by rw [← hDecomp]; exact hUZeroTwo
    have hNegZeroTwoCases : (u 0 < 0 ∧ 0 ≤ u 2) ∨ (u 2 < 0 ∧ 0 ≤ u 0) := by
      rcases lt_or_ge (u 0) 0 with huZeroCase | huZeroCase
      · have huTwoCase : 0 ≤ u 2 := by linarith only [hSumNonneg, huZeroCase]
        exact Or.inl ⟨huZeroCase, huTwoCase⟩
      · have huTwoCase : u 2 < 0 := by
          by_contra hNot; exact hBoth ⟨huZeroCase, not_lt.mp hNot⟩
        exact Or.inr ⟨huTwoCase, huZeroCase⟩
    have hDetB : (pMin * qMin - βNeg) * (u 1 + posSum) +
        (qMin ^ 2 - max βNeg oFin ^ 2) * u 3 ≤ 1 := by
      rcases hNegZeroTwoCases with ⟨huZeroCase, huTwoCase⟩ | ⟨huTwoCase, huZeroCase⟩
      · have hPosEq : posSum = u 2 := by
          dsimp [posSum]; rw [max_eq_right (le_of_lt huZeroCase), max_eq_left huTwoCase]; ring
        rw [hPosEq]; exact hDetBounds.2.2 (le_of_lt huZeroCase) huTwoCase
      · have hPosEq : posSum = u 0 := by
          dsimp [posSum]; rw [max_eq_left huZeroCase, max_eq_right (le_of_lt huTwoCase)]; ring
        rw [hPosEq, add_comm (u 1) (u 0)]; exact hDetBounds.2.1 huZeroCase (le_of_lt huTwoCase)
    have hEighthB : pMin * negSum - u 3 ≤ 1 := by
      rcases hNegZeroTwoCases with ⟨huZeroCase, huTwoCase⟩ | ⟨huTwoCase, huZeroCase⟩
      · have hPosEq : negSum = -u 0 := by
          dsimp [negSum]
          rw [max_eq_left (by linarith only [huZeroCase]), max_eq_right (by linarith only [huTwoCase])]; ring
        rw [hPosEq]
        exact tot_caseB_neg_minor hMaxDet hBasis hwZeroMem huMem (i := 0) (by decide)
          (by linarith only [hdZ.1]) (hSelfPolar wZero hwZeroMem 0).1
          (le_of_lt huZeroCase) huThree
      · have hPosEq : negSum = -u 2 := by
          dsimp [negSum]
          rw [max_eq_right (by linarith only [huZeroCase]), max_eq_left (by linarith only [huTwoCase])]; ring
        rw [hPosEq]
        exact tot_caseB_neg_minor hMaxDet hBasis hwTwoMem huMem (i := 2) (by decide)
          (by linarith only [hdTw.1]) (hSelfPolar wTwo hwTwoMem 2).1
          (le_of_lt huTwoCase) huThree
    have hNinthB : rMin * (u 1 + posSum) ≤ 1 := by
      rcases hNegZeroTwoCases with ⟨huZeroCase, huTwoCase⟩ | ⟨huTwoCase, huZeroCase⟩
      · have hPosEq : posSum = u 2 := by
          dsimp [posSum]
          rw [max_eq_right (le_of_lt huZeroCase), max_eq_left huTwoCase]; ring
        rw [hPosEq]; exact hUOneTwo
      · have hPosEq : posSum = u 0 := by
          dsimp [posSum]
          rw [max_eq_left huZeroCase, max_eq_right (le_of_lt huTwoCase)]; ring
        rw [hPosEq, add_comm (u 1) (u 0)]; exact hUZeroOne
    have hNegBoundFolded : (1 / 2 + alpha * eps) * negSum ≤
        (1 / 2 + eps) * u 3 + (1 + alpha) * eps * (u 1 + posSum) := by
      dsimp [posSum, negSum]; linarith only [hNegBound]
    have hWidthB : 1 ≤ cPos * posSum + cNeg * negSum + cUOne * u 1 + cUThree * u 3 := by
      rcases hBWidthMode with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, hoLe⟩ | ⟨rfl, rfl, rfl, rfl, hoLe⟩
      · have hW : 1 ≤ (1 / 2 + aHi * epsMax) * (u 1 + posSum) +
            (1 / 2 - aLo * epsLo) * negSum + u 3 := by
          have hA := mul_le_mul_of_nonneg_right
            (show 1 / 2 + alpha * eps ≤ 1 / 2 + aHi * epsMax by linarith only [hAEpsHi])
            (add_nonneg (le_of_lt huOnePos) hPosNonneg)
          have hB := mul_le_mul_of_nonneg_right
            (show 1 / 2 - alpha * eps ≤ 1 / 2 - aLo * epsLo by linarith only [hAEpsLo]) hNegNonneg
          have hWUp : 1 ≤ (1 / 2 + alpha * eps) * (u 1 + posSum) +
              (1 / 2 - alpha * eps) * negSum + u 3 := by
            dsimp [posSum, negSum]; linarith only [hWidthUpper]
          linarith only [hWUp, hA, hB]
        linarith only [hW]
      · rcases hNegZeroTwoCases with ⟨huZeroCase, huTwoCase⟩ | ⟨huTwoCase, huZeroCase⟩
        · have hNegEq : negSum = -u 0 := by
            dsimp [negSum]
            rw [max_eq_left (by linarith only [huZeroCase]),
              max_eq_right (by linarith only [huTwoCase])]; ring
          have hPosEq : posSum = u 2 := by
            dsimp [posSum]
            rw [max_eq_right (le_of_lt huZeroCase), max_eq_left huTwoCase]; ring
          have hNB : (1 / 2 + alpha * eps) * (-u 0) ≤
              (1 / 2 + eps) * u 3 + (1 + alpha) * eps * (u 1 + u 2) := by
            have hTmp := hNegBoundFolded; rw [hNegEq, hPosEq] at hTmp; exact hTmp
          have hBst := (threeVsOne_hub_ymin_width_boost hc hepsPos hepsLo hepsHi hEpsLoNonneg
            hEpsQuarter haLoNonneg halphaLo halphaHi haHiLeOne hCube hChords hPolar hyMinMem
            (negIdx := 0) (posIdx := 2) (Or.inl ⟨rfl, rfl⟩) hwZeroMem hwZeroEq
            hoFinNonneg hoLe (fun k hkNeThree hkNeZero => by
              have hF := hoFin 0 k (by decide) hkNeThree hkNeZero; dsimp [wFam] at hF; exact hF)
            hWid huZeroCase huTwoCase huOnePos huThree (by linarith only [hNegPos, hNegEq, hPosEq])
            hNB).2
          rw [← hNegEq, ← hPosEq] at hBst; linarith only [hBst]
        · have hNegEq : negSum = -u 2 := by
            dsimp [negSum]
            rw [max_eq_right (by linarith only [huZeroCase]),
              max_eq_left (by linarith only [huTwoCase])]; ring
          have hPosEq : posSum = u 0 := by
            dsimp [posSum]
            rw [max_eq_left huZeroCase, max_eq_right (le_of_lt huTwoCase)]; ring
          have hNB : (1 / 2 + alpha * eps) * (-u 2) ≤
              (1 / 2 + eps) * u 3 + (1 + alpha) * eps * (u 1 + u 0) := by
            have hTmp := hNegBoundFolded; rw [hNegEq, hPosEq] at hTmp; exact hTmp
          have hBst := (threeVsOne_hub_ymin_width_boost hc hepsPos hepsLo hepsHi hEpsLoNonneg
            hEpsQuarter haLoNonneg halphaLo halphaHi haHiLeOne hCube hChords hPolar hyMinMem
            (negIdx := 2) (posIdx := 0) (Or.inr ⟨rfl, rfl⟩) hwTwoMem hwTwoEq
            hoFinNonneg hoLe (fun k hkNeThree hkNeTwo => by
              have hF := hoFin 2 k (by decide) hkNeThree hkNeTwo; dsimp [wFam] at hF; exact hF)
            hWid huTwoCase huZeroCase huOnePos huThree (by linarith only [hNegPos, hNegEq, hPosEq])
            hNB).2
          rw [← hNegEq, ← hPosEq] at hBst; linarith only [hBst]
      · rcases hNegZeroTwoCases with ⟨huZeroCase, huTwoCase⟩ | ⟨huTwoCase, huZeroCase⟩
        · have hNegEq : negSum = -u 0 := by
            dsimp [negSum]
            rw [max_eq_left (by linarith only [huZeroCase]),
              max_eq_right (by linarith only [huTwoCase])]; ring
          have hPosEq : posSum = u 2 := by
            dsimp [posSum]
            rw [max_eq_right (le_of_lt huZeroCase), max_eq_left huTwoCase]; ring
          have hNB : (1 / 2 + alpha * eps) * (-u 0) ≤
              (1 / 2 + eps) * u 3 + (1 + alpha) * eps * (u 1 + u 2) := by
            have hTmp := hNegBoundFolded; rw [hNegEq, hPosEq] at hTmp; exact hTmp
          have hBst := (threeVsOne_hub_ymin_width_boost hc hepsPos hepsLo hepsHi hEpsLoNonneg
            hEpsQuarter haLoNonneg halphaLo halphaHi haHiLeOne hCube hChords hPolar hyMinMem
            (negIdx := 0) (posIdx := 2) (Or.inl ⟨rfl, rfl⟩) hwZeroMem hwZeroEq
            hoFinNonneg hoLe (fun k hkNeThree hkNeZero => by
              have hF := hoFin 0 k (by decide) hkNeThree hkNeZero; dsimp [wFam] at hF; exact hF)
            hWid huZeroCase huTwoCase huOnePos huThree (by linarith only [hNegPos, hNegEq, hPosEq])
            hNB).1
          rw [← hNegEq, ← hPosEq] at hBst; linarith only [hBst]
        · have hNegEq : negSum = -u 2 := by
            dsimp [negSum]
            rw [max_eq_right (by linarith only [huZeroCase]),
              max_eq_left (by linarith only [huTwoCase])]; ring
          have hPosEq : posSum = u 0 := by
            dsimp [posSum]
            rw [max_eq_left huZeroCase, max_eq_right (le_of_lt huTwoCase)]; ring
          have hNB : (1 / 2 + alpha * eps) * (-u 2) ≤
              (1 / 2 + eps) * u 3 + (1 + alpha) * eps * (u 1 + u 0) := by
            have hTmp := hNegBoundFolded; rw [hNegEq, hPosEq] at hTmp; exact hTmp
          have hBst := (threeVsOne_hub_ymin_width_boost hc hepsPos hepsLo hepsHi hEpsLoNonneg
            hEpsQuarter haLoNonneg halphaLo halphaHi haHiLeOne hCube hChords hPolar hyMinMem
            (negIdx := 2) (posIdx := 0) (Or.inr ⟨rfl, rfl⟩) hwTwoMem hwTwoEq
            hoFinNonneg hoLe (fun k hkNeThree hkNeTwo => by
              have hF := hoFin 2 k (by decide) hkNeThree hkNeTwo; dsimp [wFam] at hF; exact hF)
            hWid huTwoCase huZeroCase huOnePos huThree (by linarith only [hNegPos, hNegEq, hPosEq])
            hNB).1
          rw [← hNegEq, ← hPosEq] at hBst; linarith only [hBst]
    dsimp only at hBPos hBNeg hBUOne hBUThree
    dsimp only [pMin, qMin, βNeg, ratioLo, rMin] at hDetB hWOneUMinor hSixthB hEighthB hNinthB
    have hSlBFirst : 0 ≤ yBFirst * ((1 / 2 + aHi) * (posSum - negSum) - (1 - aHi) * u 1) :=
      mul_nonneg hyBFirst (by linarith only [hTiltB])
    have hSlBSecond : 0 ≤ yBSecond *
        ((1 / 2 - epsLo) * u 1 - (epsLo / 2) * (posSum - negSum) - (1 / 2 + epsLo) * u 3) :=
      mul_nonneg hyBSecond (by linarith only [hDirB])
    have hSlBThird : 0 ≤ yBThird *
        ((1 / 2 + epsMax) * u 3 + (1 + aHi) * epsMax * (u 1 + posSum) -
          (1 / 2 + aLo * epsLo) * negSum) :=
      mul_nonneg hyBThird (by linarith only [hNegUnif])
    have hSlBFourth : 0 ≤ yBFourth * (posSum - negSum) :=
      mul_nonneg hyBFourth (by linarith only [hNegPos])
    have hScBFifth := mul_le_mul_of_nonneg_left hDetB hyBFifth
    have hScBSixth := mul_le_mul_of_nonneg_left hSixthB hyBSixth
    have hScBSeventh := mul_le_mul_of_nonneg_left hWOneUMinor hyBSeventh
    have hScBEighth := mul_le_mul_of_nonneg_left hEighthB hyBEighth
    have hScBNinth := mul_le_mul_of_nonneg_left hNinthB hyBNinth
    have hTermPos := mul_le_mul_of_nonneg_right hBPos hPosNonneg
    have hTermNeg := mul_le_mul_of_nonneg_right hBNeg hNegNonneg
    have hTermUOne := mul_le_mul_of_nonneg_right hBUOne (le_of_lt huOnePos)
    have hTermUThree := mul_le_mul_of_nonneg_right hBUThree huThree
    linarith only [hWidthB, hSlBFirst, hSlBSecond, hSlBThird, hSlBFourth, hScBFifth, hScBSixth, hScBSeventh, hScBEighth, hScBNinth,
      hTermPos, hTermNeg, hTermUOne, hTermUThree, hyBSumLtOne]


/-- Covering corollary (`H_4 ≤ 91`) for any `3`-vs-`1` box certified by
`not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_hubSupport_box`. -/
theorem coveredBySmallerHomothets_ninety_one_of_threeVsOne_hubSupport_box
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
    (hNotCert : ¬ HasSubcaseTwoBPolarCertificate c) :
    CoveredBySmallerHomothets K 91 :=
  coveredBySmallerHomothets_ninety_one_of_not_symmetricGroupPolarCertificate
    hcomp hconv hint hcube hMaxDet ha hLower hcMem hc.1 hcRel hcUniq hεPos hεCone
    (fun hSym => hNotCert (hasSubcaseTwoBPolarCertificate_of_symmetricGroup hSym))

private lemma refute_all_forty_second_zero
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps)
    (hepsLo : (1/44 : ℝ) ≤ eps) (hepsHi : eps ≤ (43/1848 : ℝ))
    (halphaLo : (11/30 : ℝ) ≤ alpha) (halphaHi : alpha ≤ (41/60 : ℝ)) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  refine not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_hubSupport_box hc
    (epsLo := 1/44) (epsMax := 43/1848) (aLo := 11/30) (aHi := 41/60)
    (dPFin := 77/2000) (dQFin := 83/2000) (oFin := 81/1000) (sFin := 11/50)
    (sched := [(211/1000, 691/1000), (231/2000, 289/1000), (9/100, 461/2000), (167/2000, 111/500), (163/2000, 441/2000), (81/1000, 441/2000), (81/1000, 11/50)])
    (yAFirst := 0) (yASecond := 389/1350) (yAThird := 795/1243) (yAFourth := 0) (yAFifth := 0) (yASixth := 0) (yASeventh := 0) (yAEighth := 265/748) (yANinth := 0)
    (yBFirst := 259/1178) (yBSecond := 245/363) (yBThird := 380/807) (yBFourth := 0) (yBFifth := 1613/1629) (yBSixth := 0) (yBSeventh := 0) (yBEighth := 0) (yBNinth := 0)
    hepsPos hepsLo hepsHi (by norm_num) (by norm_num) (by norm_num)
    halphaLo halphaHi (by norm_num) (by norm_num) ?_ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
    (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  exact .single _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num) (by norm_num)

private lemma refute_all_forty_second_one
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps)
    (hepsLo : (43/1848 : ℝ) ≤ eps) (hepsHi : eps ≤ (29/1232 : ℝ))
    (halphaLo : (11/30 : ℝ) ≤ alpha) (halphaHi : alpha ≤ (21/40 : ℝ)) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  refine not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_hubSupport_box hc
    (epsLo := 43/1848) (epsMax := 29/1232) (aLo := 11/30) (aHi := 21/40)
    (dPFin := 39/1000) (dQFin := 83/2000) (oFin := 41/500) (sFin := 443/2000)
    (sched := [(211/1000, 69/100), (29/250, 581/2000), (91/1000, 29/125), (21/250, 223/1000), (33/400, 443/2000), (41/500, 443/2000), (41/500, 443/2000)])
    (yAFirst := 0) (yASecond := 84/289) (yAThird := 1138/1793) (yAFourth := 0) (yAFifth := 0) (yASixth := 0) (yASeventh := 0) (yAEighth := 385/1076) (yANinth := 0)
    (yBFirst := 391/1624) (yBSecond := 88/119) (yBThird := 979/1964) (yBFourth := 0) (yBFifth := 31/32) (yBSixth := 0) (yBSeventh := 0) (yBEighth := 0) (yBNinth := 0)
    hepsPos hepsLo hepsHi (by norm_num) (by norm_num) (by norm_num)
    halphaLo halphaHi (by norm_num) (by norm_num) ?_ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
    (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  exact .single _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num) (by norm_num)

private lemma refute_all_forty_second_two
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps)
    (hepsLo : (29/1232 : ℝ) ≤ eps) (hepsHi : eps ≤ (1/42 : ℝ))
    (halphaLo : (11/30 : ℝ) ≤ alpha) (halphaHi : alpha ≤ (107/240 : ℝ)) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  refine not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_hubSupport_box hc
    (epsLo := 29/1232) (epsMax := 1/42) (aLo := 11/30) (aHi := 107/240)
    (dPFin := 79/2000) (dQFin := 21/500) (oFin := 83/1000) (sFin := 447/2000)
    (sched := [(17/80, 347/500), (59/500, 587/2000), (23/250, 469/2000), (17/200, 451/2000), (167/2000, 28/125), (83/1000, 447/2000), (83/1000, 447/2000)])
    (yAFirst := 0) (yASecond := 490/1693) (yAThird := 825/1292) (yAFourth := 0) (yAFifth := 0) (yASixth := 0) (yASeventh := 0) (yAEighth := 224/627) (yANinth := 0)
    (yBFirst := 251/994) (yBSecond := 744/959) (yBThird := 746/1449) (yBFourth := 0) (yBFifth := 1825/1904) (yBSixth := 0) (yBSeventh := 0) (yBEighth := 0) (yBNinth := 0)
    hepsPos hepsLo hepsHi (by norm_num) (by norm_num) (by norm_num)
    halphaLo halphaHi (by norm_num) (by norm_num) ?_ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
    (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  exact .single _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num) (by norm_num)

private lemma refute_all_forty_second_three
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps)
    (hepsLo : (29/1232 : ℝ) ≤ eps) (hepsHi : eps ≤ (1/42 : ℝ))
    (halphaLo : (107/240 : ℝ) ≤ alpha) (halphaHi : alpha ≤ (21/40 : ℝ)) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  refine not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_hubSupport_box hc
    (epsLo := 29/1232) (epsMax := 1/42) (aLo := 107/240) (aHi := 21/40)
    (dPFin := 7/200) (dQFin := 19/500) (oFin := 37/500) (sFin := 79/400)
    (sched := [(107/500, 1399/2000), (57/500, 69/250), (171/2000, 21/100), (77/1000, 399/2000), (3/40, 99/500), (37/500, 79/400), (37/500, 79/400)])
    (yAFirst := 0) (yASecond := 80/267) (yAThird := 563/923) (yAFourth := 0) (yAFifth := 0) (yASixth := 0) (yASeventh := 0) (yAEighth := 43/118) (yANinth := 0)
    (yBFirst := 439/1823) (yBSecond := 492/665) (yBThird := 549/1114) (yBFourth := 0) (yBFifth := 1913/1998) (yBSixth := 0) (yBSeventh := 0) (yBEighth := 0) (yBNinth := 0)
    hepsPos hepsLo hepsHi (by norm_num) (by norm_num) (by norm_num)
    halphaLo halphaHi (by norm_num) (by norm_num) ?_ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
    (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  exact .single _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num) (by norm_num)

private lemma refute_all_forty_second_four
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps)
    (hepsLo : (43/1848 : ℝ) ≤ eps) (hepsHi : eps ≤ (1/42 : ℝ))
    (halphaLo : (21/40 : ℝ) ≤ alpha) (halphaHi : alpha ≤ (41/60 : ℝ)) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  refine not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_hubSupport_box hc
    (epsLo := 43/1848) (epsMax := 1/42) (aLo := 21/40) (aHi := 41/60)
    (dPFin := 31/1000) (dQFin := 67/2000) (oFin := 13/200) (sFin := 343/2000)
    (sched := [(433/2000, 1421/2000), (221/2000, 521/2000), (157/2000, 373/2000), (69/1000, 87/500), (33/500, 43/250), (131/2000, 343/2000), (13/200, 343/2000)])
    (yAFirst := 0) (yASecond := 325/1061) (yAThird := 352/599) (yAFourth := 0) (yAFifth := 0) (yASixth := 0) (yASeventh := 0) (yAEighth := 719/1959) (yANinth := 0)
    (yBFirst := 423/1924) (yBSecond := 1333/1974) (yBThird := 721/1567) (yBFourth := 0) (yBFifth := 1436/1487) (yBSixth := 0) (yBSeventh := 0) (yBEighth := 0) (yBNinth := 0)
    hepsPos hepsLo hepsHi (by norm_num) (by norm_num) (by norm_num)
    halphaLo halphaHi (by norm_num) (by norm_num) ?_ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
    (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  exact .single _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num) (by norm_num)

private lemma refute_all_forty_second_five
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps)
    (hepsLo : (1/44 : ℝ) ≤ eps) (hepsHi : eps ≤ (1/42 : ℝ))
    (halphaLo : (41/60 : ℝ) ≤ alpha) (halphaHi : alpha ≤ (1 : ℝ)) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  refine not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_hubSupport_box hc
    (epsLo := 1/44) (epsMax := 1/42) (aLo := 41/60) (aHi := 1)
    (dPFin := 11/500) (dQFin := 3/125) (oFin := 23/500) (sFin := 47/400)
    (sched := [(443/2000, 367/500), (13/125, 23/100), (13/200, 69/500), (13/250, 243/2000), (19/400, 237/2000), (93/2000, 47/400), (23/500, 47/400)])
    (yAFirst := 0) (yASecond := 569/1599) (yAThird := 785/1638) (yAFourth := 0) (yAFifth := 0) (yASixth := 0) (yASeventh := 0) (yAEighth := 126/305) (yANinth := 0)
    (yBFirst := 352/1879) (yBSecond := 203/353) (yBThird := 495/1214) (yBFourth := 0) (yBFifth := 821/845) (yBSixth := 0) (yBSeventh := 0) (yBEighth := 0) (yBNinth := 0)
    hepsPos hepsLo hepsHi (by norm_num) (by norm_num) (by norm_num)
    halphaLo halphaHi (by norm_num) (by norm_num) ?_ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
    (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  exact .single _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num) (by norm_num)

private lemma refute_seven_twelfths_thirty_sixth_zero
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps)
    (hepsLo : (1/42 : ℝ) ≤ eps) (hepsHi : eps ≤ (1/36 : ℝ))
    (halphaLo : (7/12 : ℝ) ≤ alpha) (halphaHi : alpha ≤ (19/24 : ℝ)) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  refine not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_hubSupport_box hc
    (epsLo := 1/42) (epsMax := 1/36) (aLo := 7/12) (aHi := 19/24)
    (dPFin := 7/200) (dQFin := 77/2000) (oFin := 37/500) (sFin := 373/2000)
    (sched := [(523/2000, 1747/2000), (287/2000, 41/125), (199/2000, 27/125), (83/1000, 77/400), (77/1000, 3/16), (3/40, 373/2000), (37/500, 373/2000)])
    (yAFirst := 0) (yASecond := 495/1721) (yAThird := 841/1316) (yAFourth := 0) (yAFifth := 0) (yASixth := 0) (yASeventh := 0) (yAEighth := 658/1847) (yANinth := 0)
    (yBFirst := 106/1669) (yBSecond := 335/966) (yBThird := 196/1447) (yBFourth := 0) (yBFifth := 477/485) (yBSixth := 0) (yBSeventh := 0) (yBEighth := 0) (yBNinth := 0)
    hepsPos hepsLo hepsHi (by norm_num) (by norm_num) (by norm_num)
    halphaLo halphaHi (by norm_num) (by norm_num) ?_ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
    (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, by norm_num⟩))
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  exact .single _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num) (by norm_num)

private lemma refute_seven_twelfths_thirty_sixth_one
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps)
    (hepsLo : (1/42 : ℝ) ≤ eps) (hepsHi : eps ≤ (1/36 : ℝ))
    (halphaLo : (19/24 : ℝ) ≤ alpha) (halphaHi : alpha ≤ (1 : ℝ)) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  refine not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_hubSupport_box hc
    (epsLo := 1/42) (epsMax := 1/36) (aLo := 19/24) (aHi := 1)
    (dPFin := 39/2000) (dQFin := 43/2000) (oFin := 41/1000) (sFin := 12/125)
    (sched := [(133/500, 1791/2000), (67/500, 7/25), (157/2000, 69/500), (13/250, 211/2000), (9/200, 49/500), (21/500, 193/2000), (41/1000, 12/125)])
    (yAFirst := 0) (yASecond := 674/1645) (yAThird := 39/59) (yAFourth := 175/858) (yAFifth := 0) (yASixth := 0) (yASeventh := 0) (yAEighth := 0) (yANinth := 0)
    (yBFirst := 164/897) (yBSecond := 168/299) (yBThird := 424/1029) (yBFourth := 0) (yBFifth := 1737/1772) (yBSixth := 0) (yBSeventh := 0) (yBEighth := 0) (yBNinth := 0)
    hepsPos hepsLo hepsHi (by norm_num) (by norm_num) (by norm_num)
    halphaLo halphaHi (by norm_num) (by norm_num) ?_ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
    (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  exact .single _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num) (by norm_num)

private lemma refute_upper_third_thirty_first_zero
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps)
    (hepsLo : (1/34 : ℝ) ≤ eps) (hepsHi : eps ≤ (65/2108 : ℝ))
    (halphaLo : (2/3 : ℝ) ≤ alpha) (halphaHi : alpha ≤ (5/6 : ℝ)) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  refine not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_hubSupport_box hc
    (epsLo := 1/34) (epsMax := 65/2108) (aLo := 2/3) (aHi := 5/6)
    (dPFin := 69/2000) (dQFin := 77/2000) (oFin := 147/2000) (sFin := 87/500)
    (sched := [(37/125, 2011/2000), (339/2000, 377/1000), (57/500, 447/2000), (89/1000, 373/2000), (159/2000, 177/1000), (151/2000, 349/2000), (147/2000, 87/500)])
    (yAFirst := 0) (yASecond := 198/601) (yAThird := 470/841) (yAFourth := 0) (yAFifth := 0) (yASixth := 0) (yASeventh := 0) (yAEighth := 263/640) (yANinth := 0)
    (yBFirst := 18/371) (yBSecond := 447/1483) (yBThird := 27/265) (yBFourth := 0) (yBFifth := 1117/1126) (yBSixth := 0) (yBSeventh := 0) (yBEighth := 0) (yBNinth := 0)
    hepsPos hepsLo hepsHi (by norm_num) (by norm_num) (by norm_num)
    halphaLo halphaHi (by norm_num) (by norm_num) ?_ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
    (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, by norm_num⟩))
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  exact .single _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num) (by norm_num)

private lemma refute_upper_third_thirty_first_one
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps)
    (hepsLo : (65/2108 : ℝ) ≤ eps) (hepsHi : eps ≤ (133/4216 : ℝ))
    (halphaLo : (2/3 : ℝ) ≤ alpha) (halphaHi : alpha ≤ (3/4 : ℝ)) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  refine not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_hubSupport_box hc
    (epsLo := 65/2108) (epsMax := 133/4216) (aLo := 2/3) (aHi := 3/4)
    (dPFin := 71/2000) (dQFin := 79/2000) (oFin := 19/250) (sFin := 357/2000)
    (sched := [(603/2000, 2049/2000), (351/2000, 39/100), (119/1000, 463/2000), (37/400, 24/125), (33/400, 91/500), (39/500, 359/2000), (19/250, 357/2000)])
    (yAFirst := 0) (yASecond := 439/1329) (yAThird := 1052/1879) (yAFourth := 0) (yAFifth := 0) (yASixth := 0) (yASeventh := 0) (yAEighth := 449/1084) (yANinth := 0)
    (yBFirst := 73/1471) (yBSecond := 502/1617) (yBThird := 208/1955) (yBFourth := 0) (yBFifth := 380/383) (yBSixth := 0) (yBSeventh := 0) (yBEighth := 0) (yBNinth := 0)
    hepsPos hepsLo hepsHi (by norm_num) (by norm_num) (by norm_num)
    halphaLo halphaHi (by norm_num) (by norm_num) ?_ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
    (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, by norm_num⟩))
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  exact .single _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num) (by norm_num)

private lemma refute_upper_third_thirty_first_two
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps)
    (hepsLo : (133/4216 : ℝ) ≤ eps) (hepsHi : eps ≤ (1/31 : ℝ))
    (halphaLo : (2/3 : ℝ) ≤ alpha) (halphaHi : alpha ≤ (17/24 : ℝ)) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  refine not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_hubSupport_box hc
    (epsLo := 133/4216) (epsMax := 1/31) (aLo := 2/3) (aHi := 17/24)
    (dPFin := 73/2000) (dQFin := 81/2000) (oFin := 39/500) (sFin := 367/2000)
    (sched := [(617/2000, 2099/2000), (73/400, 811/2000), (249/2000, 481/2000), (193/2000, 397/2000), (43/500, 3/16), (163/2000, 369/2000), (159/2000, 23/125), (157/2000, 367/2000), (39/500, 367/2000)])
    (yAFirst := 0) (yASecond := 211/640) (yAThird := 511/906) (yAFourth := 0) (yAFifth := 0) (yASixth := 0) (yASeventh := 0) (yAEighth := 230/553) (yANinth := 0)
    (yBFirst := 195/1991) (yBSecond := 635/1829) (yBThird := 0) (yBFourth := 0) (yBFifth := 705/724) (yBSixth := 0) (yBSeventh := 39/1772) (yBEighth := 0) (yBNinth := 0)
    hepsPos hepsLo hepsHi (by norm_num) (by norm_num) (by norm_num)
    halphaLo halphaHi (by norm_num) (by norm_num) ?_ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
    (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, by norm_num⟩))
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  exact .single _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num) (by norm_num)

private lemma refute_upper_third_thirty_first_three
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps)
    (hepsLo : (133/4216 : ℝ) ≤ eps) (hepsHi : eps ≤ (1/31 : ℝ))
    (halphaLo : (17/24 : ℝ) ≤ alpha) (halphaHi : alpha ≤ (3/4 : ℝ)) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  refine not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_hubSupport_box hc
    (epsLo := 133/4216) (epsMax := 1/31) (aLo := 17/24) (aHi := 3/4)
    (dPFin := 33/1000) (dQFin := 37/1000) (oFin := 71/1000) (sFin := 81/500)
    (sched := [(619/2000, 2111/2000), (181/1000, 99/250), (241/2000, 223/1000), (177/2000, 89/500), (39/500, 83/500), (73/1000, 163/1000), (71/1000, 81/500)])
    (yAFirst := 0) (yASecond := 675/1934) (yAThird := 647/1250) (yAFourth := 0) (yAFifth := 0) (yASixth := 0) (yASeventh := 0) (yAEighth := 453/1042) (yANinth := 0)
    (yBFirst := 83/1721) (yBSecond := 558/1885) (yBThird := 16/201) (yBFourth := 0) (yBFifth := 1721/1757) (yBSixth := 0) (yBSeventh := 0) (yBEighth := 0) (yBNinth := 0)
    hepsPos hepsLo hepsHi (by norm_num) (by norm_num) (by norm_num)
    halphaLo halphaHi (by norm_num) (by norm_num) ?_ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
    (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, by norm_num⟩))
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  exact .single _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num) (by norm_num)

private lemma refute_upper_third_thirty_first_four
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps)
    (hepsLo : (65/2108 : ℝ) ≤ eps) (hepsHi : eps ≤ (1/31 : ℝ))
    (halphaLo : (3/4 : ℝ) ≤ alpha) (halphaHi : alpha ≤ (5/6 : ℝ)) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  refine not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_hubSupport_box hc
    (epsLo := 65/2108) (epsMax := 1/31) (aLo := 3/4) (aHi := 5/6)
    (dPFin := 29/1000) (dQFin := 13/400) (oFin := 1/16) (sFin := 7/50)
    (sched := [(5/16, 267/250), (181/1000, 389/1000), (117/1000, 413/2000), (161/2000, 63/400), (69/1000, 289/2000), (129/2000, 141/1000), (1/16, 7/50)])
    (yAFirst := 0) (yASecond := 627/1601) (yAThird := 103/142) (yAFourth := 369/1888) (yAFifth := 0) (yASixth := 0) (yASeventh := 0) (yAEighth := 0) (yANinth := 0)
    (yBFirst := 84/1805) (yBSecond := 163/597) (yBThird := 73/1516) (yBFourth := 0) (yBFifth := 1265/1312) (yBSixth := 0) (yBSeventh := 0) (yBEighth := 0) (yBNinth := 0)
    hepsPos hepsLo hepsHi (by norm_num) (by norm_num) (by norm_num)
    halphaLo halphaHi (by norm_num) (by norm_num) ?_ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
    (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, by norm_num⟩))
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  exact .single _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num) (by norm_num)

private lemma refute_upper_third_thirty_first_five
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps)
    (hepsLo : (1/34 : ℝ) ≤ eps) (hepsHi : eps ≤ (1/31 : ℝ))
    (halphaLo : (5/6 : ℝ) ≤ alpha) (halphaHi : alpha ≤ (1 : ℝ)) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  refine not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_hubSupport_box hc
    (epsLo := 1/34) (epsMax := 1/31) (aLo := 5/6) (aHi := 1)
    (dPFin := 41/2000) (dQFin := 47/2000) (oFin := 11/250) (sFin := 191/2000)
    (sched := [(159/500, 2187/2000), (361/2000, 753/2000), (221/2000, 173/1000), (8/125, 233/2000), (1/20, 101/1000), (23/500, 97/1000), (11/250, 191/2000)])
    (yAFirst := 0) (yASecond := 815/1921) (yAThird := 1096/1675) (yAFourth := 169/804) (yAFifth := 0) (yASixth := 0) (yASeventh := 0) (yAEighth := 0) (yANinth := 0)
    (yBFirst := 271/1527) (yBSecond := 435/793) (yBThird := 382/921) (yBFourth := 0) (yBFifth := 1939/1949) (yBSixth := 0) (yBSeventh := 0) (yBEighth := 0) (yBNinth := 0)
    hepsPos hepsLo hepsHi (by norm_num) (by norm_num) (by norm_num)
    halphaLo halphaHi (by norm_num) (by norm_num) ?_ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
    (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  exact .single _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num) (by norm_num)

private lemma refute_three_quarters_twenty_ninth_zero
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps)
    (hepsLo : (1/31 : ℝ) ≤ eps) (hepsHi : eps ≤ (30/899 : ℝ))
    (halphaLo : (3/4 : ℝ) ≤ alpha) (halphaHi : alpha ≤ (7/8 : ℝ)) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  refine not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_hubSupport_box hc
    (epsLo := 1/31) (epsMax := 30/899) (aLo := 3/4) (aHi := 7/8)
    (dPFin := 31/1000) (dQFin := 7/200) (oFin := 67/1000) (sFin := 37/250)
    (sched := [(327/1000, 9/8), (39/200, 169/400), (257/2000, 449/2000), (11/125, 169/1000), (149/2000, 307/2000), (139/2000, 299/2000), (67/1000, 37/250)])
    (yAFirst := 0) (yASecond := 616/1583) (yAThird := 501/677) (yAFourth := 376/1935) (yAFifth := 0) (yASixth := 0) (yASeventh := 0) (yAEighth := 0) (yANinth := 0)
    (yBFirst := 15/377) (yBSecond := 194/741) (yBThird := 99/1600) (yBFourth := 0) (yBFifth := 1704/1729) (yBSixth := 0) (yBSeventh := 0) (yBEighth := 0) (yBNinth := 0)
    hepsPos hepsLo hepsHi (by norm_num) (by norm_num) (by norm_num)
    halphaLo halphaHi (by norm_num) (by norm_num) ?_ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
    (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, by norm_num⟩))
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  exact .single _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num) (by norm_num)

private lemma refute_three_quarters_twenty_ninth_one
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps)
    (hepsLo : (30/899 : ℝ) ≤ eps) (hepsHi : eps ≤ (1/29 : ℝ))
    (halphaLo : (3/4 : ℝ) ≤ alpha) (halphaHi : alpha ≤ (13/16 : ℝ)) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  refine not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_hubSupport_box hc
    (epsLo := 30/899) (epsMax := 1/29) (aLo := 3/4) (aHi := 13/16)
    (dPFin := 13/400) (dQFin := 73/2000) (oFin := 139/2000) (sFin := 309/2000)
    (sched := [(169/500, 2331/2000), (207/1000, 899/2000), (277/2000, 6/25), (189/2000, 179/1000), (79/1000, 323/2000), (37/500, 313/2000), (143/2000, 31/200), (7/100, 309/2000), (139/2000, 309/2000)])
    (yAFirst := 0) (yASecond := 289/740) (yAThird := 1157/1549) (yAFourth := 175/897) (yAFifth := 0) (yASixth := 0) (yASeventh := 0) (yAEighth := 0) (yANinth := 0)
    (yBFirst := 50/1281) (yBSecond := 439/1657) (yBThird := 19/274) (yBFourth := 0) (yBFifth := 1788/1801) (yBSixth := 0) (yBSeventh := 0) (yBEighth := 0) (yBNinth := 0)
    hepsPos hepsLo hepsHi (by norm_num) (by norm_num) (by norm_num)
    halphaLo halphaHi (by norm_num) (by norm_num) ?_ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
    (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, by norm_num⟩))
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  exact .single _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num) (by norm_num)

private lemma refute_three_quarters_twenty_ninth_two
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps)
    (hepsLo : (30/899 : ℝ) ≤ eps) (hepsHi : eps ≤ (1/29 : ℝ))
    (halphaLo : (13/16 : ℝ) ≤ alpha) (halphaHi : alpha ≤ (7/8 : ℝ)) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  refine not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_hubSupport_box hc
    (epsLo := 30/899) (epsMax := 1/29) (aLo := 13/16) (aHi := 7/8)
    (dPFin := 13/500) (dQFin := 59/2000) (oFin := 7/125) (sFin := 47/400)
    (sched := [(17/50, 2353/2000), (411/2000, 109/250), (133/1000, 423/2000), (161/2000, 289/2000), (63/1000, 1/8), (29/500, 239/2000), (7/125, 47/400)])
    (yAFirst := 0) (yASecond := 13/31) (yAThird := 1128/1639) (yAFourth := 401/1927) (yAFifth := 0) (yASixth := 0) (yASeventh := 0) (yAEighth := 0) (yANinth := 0)
    (yBFirst := 53/1319) (yBSecond := 453/1883) (yBThird := 31/1595) (yBFourth := 0) (yBFifth := 1831/1905) (yBSixth := 0) (yBSeventh := 0) (yBEighth := 0) (yBNinth := 0)
    hepsPos hepsLo hepsHi (by norm_num) (by norm_num) (by norm_num)
    halphaLo halphaHi (by norm_num) (by norm_num) ?_ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
    (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, by norm_num⟩))
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  exact .single _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num) (by norm_num)

private lemma refute_three_quarters_twenty_ninth_three
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps)
    (hepsLo : (1/31 : ℝ) ≤ eps) (hepsHi : eps ≤ (1/29 : ℝ))
    (halphaLo : (7/8 : ℝ) ≤ alpha) (halphaHi : alpha ≤ (1 : ℝ)) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  refine not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_hubSupport_box hc
    (epsLo := 1/31) (epsMax := 1/29) (aLo := 7/8) (aHi := 1)
    (dPFin := 37/2000) (dQFin := 21/1000) (oFin := 79/2000) (sFin := 2/25)
    (sched := [(69/200, 1199/1000), (413/2000, 107/250), (257/2000, 371/2000), (67/1000, 221/2000), (47/1000, 177/2000), (41/1000, 41/500), (79/2000, 2/25)])
    (yAFirst := 0) (yASecond := 547/1252) (yAThird := 1169/1894) (yAFourth := 14/65) (yAFifth := 0) (yASixth := 0) (yASeventh := 0) (yAEighth := 0) (yANinth := 0)
    (yBFirst := 293/1619) (yBSecond := 1117/1991) (yBThird := 678/1709) (yBFourth := 0) (yBFifth := 1689/1751) (yBSixth := 0) (yBSeventh := 0) (yBEighth := 0) (yBNinth := 0)
    hepsPos hepsLo hepsHi (by norm_num) (by norm_num) (by norm_num)
    halphaLo halphaHi (by norm_num) (by norm_num) ?_ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
    (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  exact .single _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num) (by norm_num)

private lemma refute_high_alpha_twenty_second_zero
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps)
    (hepsLo : (1/29 : ℝ) ≤ eps) (hepsHi : eps ≤ (51/1276 : ℝ))
    (halphaLo : (7/8 : ℝ) ≤ alpha) (halphaHi : alpha ≤ (15/16 : ℝ)) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  refine not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_hubSupport_box hc
    (epsLo := 1/29) (epsMax := 51/1276) (aLo := 7/8) (aHi := 15/16)
    (dPFin := 49/2000) (dQFin := 57/2000) (oFin := 107/2000) (sFin := 41/400)
    (sched := [(207/500, 2937/2000), (577/2000, 1237/2000), (407/2000, 73/250), (223/2000, 21/125), (29/400, 247/2000), (117/2000, 27/250), (107/2000, 41/400)])
    (yAFirst := 0) (yASecond := 148/339) (yAThird := 1108/1731) (yAFourth := 253/1171) (yAFifth := 0) (yASixth := 0) (yASeventh := 0) (yAEighth := 0) (yANinth := 0)
    (yBFirst := 139/766) (yBSecond := 53/94) (yBThird := 109/264) (yBFourth := 0) (yBFifth := 1822/1837) (yBSixth := 0) (yBSeventh := 0) (yBEighth := 0) (yBNinth := 0)
    hepsPos hepsLo hepsHi (by norm_num) (by norm_num) (by norm_num)
    halphaLo halphaHi (by norm_num) (by norm_num) ?_ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
    (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  exact .single _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num) (by norm_num)

private lemma refute_high_alpha_twenty_second_one
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps)
    (hepsLo : (51/1276 : ℝ) ≤ eps) (hepsHi : eps ≤ (109/2552 : ℝ))
    (halphaLo : (7/8 : ℝ) ≤ alpha) (halphaHi : alpha ≤ (29/32 : ℝ)) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  refine not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_hubSupport_box hc
    (epsLo := 51/1276) (epsMax := 109/2552) (aLo := 7/8) (aHi := 29/32)
    (dPFin := 57/2000) (dQFin := 67/2000) (oFin := 63/1000) (sFin := 233/2000)
    (sched := [(179/400, 1609/1000), (667/2000, 733/1000), (499/2000, 91/250), (143/1000, 419/2000), (91/1000, 297/2000), (141/2000, 1/8), (63/1000, 233/2000)])
    (yAFirst := 0) (yASecond := 170/389) (yAThird := 754/1151) (yAFourth := 122/565) (yAFifth := 0) (yASixth := 0) (yASeventh := 0) (yAEighth := 0) (yANinth := 0)
    (yBFirst := 40/1451) (yBSecond := 5/23) (yBThird := 37/1962) (yBFourth := 0) (yBFifth := 1399/1437) (yBSixth := 0) (yBSeventh := 0) (yBEighth := 0) (yBNinth := 0)
    hepsPos hepsLo hepsHi (by norm_num) (by norm_num) (by norm_num)
    halphaLo halphaHi (by norm_num) (by norm_num) ?_ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
    (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, by norm_num⟩))
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  exact .single _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num) (by norm_num)

private lemma refute_high_alpha_twenty_second_two
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps)
    (hepsLo : (109/2552 : ℝ) ≤ eps) (hepsHi : eps ≤ (1/22 : ℝ))
    (halphaLo : (7/8 : ℝ) ≤ alpha) (halphaHi : alpha ≤ (57/64 : ℝ)) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  refine not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_hubSupport_box hc
    (epsLo := 109/2552) (epsMax := 1/22) (aLo := 7/8) (aHi := 57/64)
    (dPFin := 31/1000) (dQFin := 73/2000) (oFin := 17/250) (sFin := 63/500)
    (sched := [(121/250, 141/80), (193/500, 1739/2000), (123/400, 457/1000), (187/1000, 133/500), (117/1000, 73/400), (87/1000, 37/250), (3/40, 67/500), (7/100, 16/125), (17/250, 63/500)])
    (yAFirst := 0) (yASecond := 850/1949) (yAThird := 225/338) (yAFourth := 81/376) (yAFifth := 0) (yASixth := 0) (yASeventh := 0) (yAEighth := 0) (yANinth := 0)
    (yBFirst := 34/1567) (yBSecond := 263/1252) (yBThird := 71/1989) (yBFourth := 0) (yBFifth := 200/201) (yBSixth := 0) (yBSeventh := 0) (yBEighth := 0) (yBNinth := 0)
    hepsPos hepsLo hepsHi (by norm_num) (by norm_num) (by norm_num)
    halphaLo halphaHi (by norm_num) (by norm_num) ?_ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
    (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, by norm_num⟩))
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  exact .single _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num) (by norm_num)

private lemma refute_high_alpha_twenty_second_three
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps)
    (hepsLo : (109/2552 : ℝ) ≤ eps) (hepsHi : eps ≤ (1/22 : ℝ))
    (halphaLo : (57/64 : ℝ) ≤ alpha) (halphaHi : alpha ≤ (29/32 : ℝ)) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  refine not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_hubSupport_box hc
    (epsLo := 109/2552) (epsMax := 1/22) (aLo := 57/64) (aHi := 29/32)
    (dPFin := 61/2000) (dQFin := 9/250) (oFin := 27/400) (sFin := 119/1000)
    (sched := [(971/2000, 3537/2000), (31/80, 1739/2000), (77/250, 901/2000), (183/1000, 509/2000), (111/1000, 169/1000), (2/25, 267/2000), (27/400, 119/1000)])
    (yAFirst := 0) (yASecond := 608/1379) (yAThird := 319/489) (yAFourth := 101/464) (yAFifth := 0) (yASixth := 0) (yASeventh := 0) (yAEighth := 0) (yANinth := 0)
    (yBFirst := 8/361) (yBSecond := 209/993) (yBThird := 21/865) (yBFourth := 0) (yBFifth := 1064/1081) (yBSixth := 0) (yBSeventh := 0) (yBEighth := 0) (yBNinth := 0)
    hepsPos hepsLo hepsHi (by norm_num) (by norm_num) (by norm_num)
    halphaLo halphaHi (by norm_num) (by norm_num) ?_ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
    (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, by norm_num⟩))
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  exact .single _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num) (by norm_num)

private lemma refute_high_alpha_twenty_second_four
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps)
    (hepsLo : (51/1276 : ℝ) ≤ eps) (hepsHi : eps ≤ (1/22 : ℝ))
    (halphaLo : (29/32 : ℝ) ≤ alpha) (halphaHi : alpha ≤ (15/16 : ℝ)) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  refine not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_hubSupport_box hc
    (epsLo := 51/1276) (epsMax := 1/22) (aLo := 29/32) (aHi := 15/16)
    (dPFin := 11/400) (dQFin := 4/125) (oFin := 3/50) (sFin := 13/125)
    (sched := [(489/1000, 891/500), (49/125, 1751/2000), (5/16, 179/400), (181/1000, 49/200), (211/2000, 313/2000), (147/2000, 239/2000), (3/50, 13/125)])
    (yAFirst := 0) (yASecond := 541/1220) (yAThird := 1186/1877) (yAFourth := 160/731) (yAFifth := 0) (yASixth := 0) (yASeventh := 0) (yAEighth := 0) (yANinth := 0)
    (yBFirst := 168/935) (yBSecond := 516/919) (yBThird := 627/1550) (yBFourth := 0) (yBFifth := 370/373) (yBSixth := 0) (yBSeventh := 0) (yBEighth := 0) (yBNinth := 0)
    hepsPos hepsLo hepsHi (by norm_num) (by norm_num) (by norm_num)
    halphaLo halphaHi (by norm_num) (by norm_num) ?_ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
    (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  exact .single _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num) (by norm_num)

private lemma refute_high_alpha_twenty_second_five
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps)
    (hepsLo : (1/29 : ℝ) ≤ eps) (hepsHi : eps ≤ (1/22 : ℝ))
    (halphaLo : (15/16 : ℝ) ≤ alpha) (halphaHi : alpha ≤ (1 : ℝ)) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  refine not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_hubSupport_box hc
    (epsLo := 1/29) (epsMax := 1/22) (aLo := 15/16) (aHi := 1)
    (dPFin := 41/2000) (dQFin := 3/125) (oFin := 9/200) (sFin := 149/2000)
    (sched := [(993/2000, 3619/2000), (201/500, 889/1000), (161/500, 887/2000), (71/400, 91/400), (191/2000, 263/2000), (119/2000, 91/1000), (9/200, 149/2000)])
    (yAFirst := 0) (yASecond := 537/1199) (yAThird := 1040/1737) (yAFourth := 364/1649) (yAFifth := 0) (yASixth := 0) (yASeventh := 0) (yAEighth := 0) (yANinth := 0)
    (yBFirst := 121/666) (yBSecond := 35/62) (yBThird := 324/841) (yBFourth := 0) (yBFifth := 1746/1819) (yBSixth := 0) (yBSeventh := 0) (yBEighth := 0) (yBNinth := 0)
    hepsPos hepsLo hepsHi (by norm_num) (by norm_num) (by norm_num)
    halphaLo halphaHi (by norm_num) (by norm_num) ?_ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
    (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  exact .single _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num) (by norm_num)

private lemma refute_top_alpha_nineteenth_zero
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps)
    (hepsLo : (1/26 : ℝ) ≤ eps) (hepsHi : eps ≤ (1/19 : ℝ))
    (halphaLo : (15/16 : ℝ) ≤ alpha) (halphaHi : alpha ≤ (1 : ℝ)) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  refine not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_hubSupport_box hc
    (epsLo := 1/26) (epsMax := 1/19) (aLo := 15/16) (aHi := 1)
    (dPFin := 57/2000) (dQFin := 17/500) (oFin := 63/1000) (sFin := 1/10)
    (sched := [(1219/2000, 4599/2000), (3/5, 2869/2000), (589/1000, 73/80), (867/2000, 1121/2000), (131/500, 169/500), (4/25, 427/2000), (21/200, 297/2000), (77/1000, 29/250), (63/1000, 1/10)])
    (yAFirst := 0) (yASecond := 4/9) (yAThird := 1237/1968) (yAFourth := 355/1614) (yAFifth := 0) (yASixth := 0) (yASeventh := 0) (yAEighth := 0) (yANinth := 0)
    (yBFirst := 32/1633) (yBSecond := 231/1202) (yBThird := 69/2000) (yBFourth := 0) (yBFifth := 331/334) (yBSixth := 0) (yBSeventh := 0) (yBEighth := 0) (yBNinth := 0)
    hepsPos hepsLo hepsHi (by norm_num) (by norm_num) (by norm_num)
    halphaLo halphaHi (by norm_num) (by norm_num) ?_ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
    (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, by norm_num⟩))
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  exact .single _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num) (by norm_num)

private lemma refute_near_top_eighteenth_zero
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps)
    (hepsLo : (1/21 : ℝ) ≤ eps) (hepsHi : eps ≤ (1/18 : ℝ))
    (halphaLo : (31/32 : ℝ) ≤ alpha) (halphaHi : alpha ≤ (1 : ℝ)) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  refine not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_hubSupport_box hc
    (epsLo := 1/21) (epsMax := 1/18) (aLo := 31/32) (aHi := 1)
    (dPFin := 13/500) (dQFin := 4/125) (oFin := 59/1000) (sFin := 41/500)
    (sched := [(261/400, 201/80), (261/400, 3377/2000), (261/400, 229/200), (589/1000, 153/200), (377/1000, 237/500), (459/2000, 57/200), (69/500, 349/2000), (173/2000, 57/500), (59/1000, 41/500)])
    (yAFirst := 0) (yASecond := 421/934) (yAThird := 977/1609) (yAFourth := 225/1021) (yAFifth := 0) (yASixth := 0) (yASeventh := 0) (yAEighth := 0) (yANinth := 0)
    (yBFirst := 341/1954) (yBSecond := 1078/1961) (yBThird := 437/1162) (yBFourth := 0) (yBFifth := 1791/1837) (yBSixth := 0) (yBSeventh := 0) (yBEighth := 0) (yBNinth := 0)
    hepsPos hepsLo hepsHi (by norm_num) (by norm_num) (by norm_num)
    halphaLo halphaHi (by norm_num) (by norm_num) ?_ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
    (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num) (by dsimp only; norm_num)
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  refine .cons _ _ _ _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) ?_
  exact .single _ _ _ _ _ _ (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDQ, totRowCap]) (by norm_num [totExactDP, totExactDAll, totRowCap]) (by norm_num [totExactDP, totRowCap]) (by norm_num [totExactDQ, totRowCap]) (by norm_num) (by norm_num)


/-! ## Section 2: Seven-Tier Hub-Support `DG3` Staircase up to `eps ≤ 1 / 42`..`1 / 18` -/

/-- **Universal `1 / 42` Polar Refutation**:
Refutes `HasSubcaseTwoBPolarCertificate c` across `0 < eps ≤ 1 / 42`, `11 / 30 ≤ alpha ≤ 1`
(complemented by `alpha * (3 - 12 * eps) < 1` for `0 ≤ alpha < 11 / 30`). -/
theorem not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_le_forty_second_above_cut
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps) (hepsHi : eps ≤ (1 / 42 : ℝ))
    (halphaLo : (11 / 30 : ℝ) ≤ alpha) (halphaHi : alpha ≤ 1) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  by_cases hFE : eps ≤ (1 / 48 : ℝ)
  · exact not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_le_forty_eighth hc
      hepsPos hFE (by linarith only [halphaLo]) halphaHi
  · by_cases hFFi : eps ≤ (1 / 45 : ℝ)
    · exact not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_forty_eighth_to_forty_fifth hc
        (le_of_not_ge hFE) hFFi (by linarith only [halphaLo]) halphaHi
    · by_cases hFFo : eps ≤ (1 / 44 : ℝ)
      · exact not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_forty_fifth_to_forty_fourth hc
          (le_of_not_ge hFFi) hFFo (by linarith only [halphaLo]) halphaHi
      · have hGe : (1 / 44 : ℝ) ≤ eps := le_of_not_ge hFFo
        by_cases hAHiSplit : (41 / 60 : ℝ) ≤ alpha
        · exact refute_all_forty_second_five hc hepsPos hGe hepsHi hAHiSplit halphaHi
        · have hAHiLe : alpha ≤ (41 / 60 : ℝ) := le_of_not_ge hAHiSplit
          by_cases hEFirst : eps ≤ (43 / 1848 : ℝ)
          · exact refute_all_forty_second_zero hc hepsPos hGe hEFirst halphaLo hAHiLe
          · have hEFirstGe : (43 / 1848 : ℝ) ≤ eps := le_of_not_ge hEFirst
            by_cases hAMidSplit : (21 / 40 : ℝ) ≤ alpha
            · exact refute_all_forty_second_four hc hepsPos hEFirstGe hepsHi hAMidSplit hAHiLe
            · have hAMidLe : alpha ≤ (21 / 40 : ℝ) := le_of_not_ge hAMidSplit
              by_cases hESecond : eps ≤ (29 / 1232 : ℝ)
              · exact refute_all_forty_second_one hc hepsPos hEFirstGe hESecond halphaLo hAMidLe
              · have hESecondGe : (29 / 1232 : ℝ) ≤ eps := le_of_not_ge hESecond
                by_cases hALowSplit : alpha ≤ (107 / 240 : ℝ)
                · exact refute_all_forty_second_two hc hepsPos hESecondGe hepsHi halphaLo hALowSplit
                · exact refute_all_forty_second_three hc hepsPos hESecondGe hepsHi
                    (le_of_not_ge hALowSplit) hAMidLe

/-- Unconditional `H_4 ≤ 91` on `0 < eps ≤ 1 / 42` across all `0 ≤ alpha ≤ 1`. -/
theorem coveredBySmallerHomothets_ninety_one_of_threeVsOne_le_forty_second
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
    (hepsPos : 0 < eps) (hepsHi : eps ≤ (1 / 42 : ℝ))
    (halphaLo : 0 ≤ alpha) (halphaHi : alpha ≤ 1) :
    CoveredBySmallerHomothets K 91 := by
  by_cases hFF : eps ≤ (1 / 44 : ℝ)
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_le_forty_fourth
      hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc
      hepsPos hFF halphaLo halphaHi
  · have hGe : (1 / 44 : ℝ) ≤ eps := le_of_not_ge hFF
    by_cases hCut : alpha < (11 / 30 : ℝ)
    · have hDF : alpha * (3 - 12 * eps) < 1 := by
        have hSpanPos : 0 ≤ 3 - 12 * eps := by linarith only [hepsHi]
        have hSpanLe : 3 - 12 * eps ≤ (30 / 11 : ℝ) := by linarith only [hGe]
        nlinarith only [halphaLo, hCut, hSpanPos, hSpanLe]
      exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_outside_window
        hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc
        hepsPos (by linarith only [hepsHi]) halphaLo halphaHi (Or.inr (Or.inr (Or.inl hDF)))
    · exact coveredBySmallerHomothets_ninety_one_of_not_symmetricGroupPolarCertificate
        hcomp hconv hint hcube hMaxDet ha hLower hcMem hc.1 hcRel hcUniq hεPos hεCone
        (fun hSym => not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_le_forty_second_above_cut hc
          hepsPos hepsHi (le_of_not_gt hCut) halphaHi
          (hasSubcaseTwoBPolarCertificate_of_symmetricGroup hSym))

/-- Polar refutation on `0 < eps ≤ 1 / 36` across `7 / 12 ≤ alpha ≤ 1`. -/
theorem not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_seven_twelfths_thirty_sixth
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps) (hepsHi : eps ≤ (1 / 36 : ℝ))
    (halphaLo : (7 / 12 : ℝ) ≤ alpha) (halphaHi : alpha ≤ 1) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  by_cases hFT : eps ≤ (1 / 42 : ℝ)
  · exact not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_le_forty_second_above_cut hc
      hepsPos hFT (by linarith only [halphaLo]) halphaHi
  · have hGe : (1 / 42 : ℝ) ≤ eps := le_of_not_ge hFT
    by_cases hAMid : alpha ≤ (19 / 24 : ℝ)
    · exact refute_seven_twelfths_thirty_sixth_zero hc hepsPos hGe hepsHi halphaLo hAMid
    · exact refute_seven_twelfths_thirty_sixth_one hc hepsPos hGe hepsHi
        (le_of_not_ge hAMid) halphaHi

/-- Unconditional `H_4 ≤ 91` on `0 < eps ≤ 1 / 36` across `7 / 12 ≤ alpha ≤ 1`. -/
theorem coveredBySmallerHomothets_ninety_one_of_threeVsOne_seven_twelfths_thirty_sixth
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
    (halphaLo : (7 / 12 : ℝ) ≤ alpha) (halphaHi : alpha ≤ 1) :
    CoveredBySmallerHomothets K 91 :=
  coveredBySmallerHomothets_ninety_one_of_not_symmetricGroupPolarCertificate
    hcomp hconv hint hcube hMaxDet ha hLower hcMem hc.1 hcRel hcUniq hεPos hεCone
    (fun hSym => not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_seven_twelfths_thirty_sixth hc
      hepsPos hepsHi halphaLo halphaHi
      (hasSubcaseTwoBPolarCertificate_of_symmetricGroup hSym))

/-- Polar refutation on `0 < eps ≤ 1 / 31` across `2 / 3 ≤ alpha ≤ 1`. -/
theorem not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_upper_third_thirty_first
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps) (hepsHi : eps ≤ (1 / 31 : ℝ))
    (halphaLo : (2 / 3 : ℝ) ≤ alpha) (halphaHi : alpha ≤ 1) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  by_cases hTF : eps ≤ (1 / 34 : ℝ)
  · exact not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_upper_third_thirty_fourth hc
      hepsPos hTF halphaLo halphaHi
  · have hGe : (1 / 34 : ℝ) ≤ eps := le_of_not_ge hTF
    by_cases hAHiSplit : (5 / 6 : ℝ) ≤ alpha
    · exact refute_upper_third_thirty_first_five hc hepsPos hGe hepsHi hAHiSplit halphaHi
    · have hAHiLe : alpha ≤ (5 / 6 : ℝ) := le_of_not_ge hAHiSplit
      by_cases hEFirst : eps ≤ (65 / 2108 : ℝ)
      · exact refute_upper_third_thirty_first_zero hc hepsPos hGe hEFirst halphaLo hAHiLe
      · have hEFirstGe : (65 / 2108 : ℝ) ≤ eps := le_of_not_ge hEFirst
        by_cases hAMidSplit : (3 / 4 : ℝ) ≤ alpha
        · exact refute_upper_third_thirty_first_four hc hepsPos hEFirstGe hepsHi hAMidSplit hAHiLe
        · have hAMidLe : alpha ≤ (3 / 4 : ℝ) := le_of_not_ge hAMidSplit
          by_cases hESecond : eps ≤ (133 / 4216 : ℝ)
          · exact refute_upper_third_thirty_first_one hc hepsPos hEFirstGe hESecond halphaLo hAMidLe
          · have hESecondGe : (133 / 4216 : ℝ) ≤ eps := le_of_not_ge hESecond
            by_cases hALowSplit : alpha ≤ (17 / 24 : ℝ)
            · exact refute_upper_third_thirty_first_two hc hepsPos hESecondGe hepsHi halphaLo hALowSplit
            · exact refute_upper_third_thirty_first_three hc hepsPos hESecondGe hepsHi
                (le_of_not_ge hALowSplit) hAMidLe

/-- Unconditional `H_4 ≤ 91` on `0 < eps ≤ 1 / 31` across `2 / 3 ≤ alpha ≤ 1`. -/
theorem coveredBySmallerHomothets_ninety_one_of_threeVsOne_upper_third_thirty_first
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
    (hepsPos : 0 < eps) (hepsHi : eps ≤ (1 / 31 : ℝ))
    (halphaLo : (2 / 3 : ℝ) ≤ alpha) (halphaHi : alpha ≤ 1) :
    CoveredBySmallerHomothets K 91 :=
  coveredBySmallerHomothets_ninety_one_of_not_symmetricGroupPolarCertificate
    hcomp hconv hint hcube hMaxDet ha hLower hcMem hc.1 hcRel hcUniq hεPos hεCone
    (fun hSym => not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_upper_third_thirty_first hc
      hepsPos hepsHi halphaLo halphaHi
      (hasSubcaseTwoBPolarCertificate_of_symmetricGroup hSym))

/-- Polar refutation on `0 < eps ≤ 1 / 29` across `3 / 4 ≤ alpha ≤ 1`. -/
theorem not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_three_quarters_twenty_ninth
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps) (hepsHi : eps ≤ (1 / 29 : ℝ))
    (halphaLo : (3 / 4 : ℝ) ≤ alpha) (halphaHi : alpha ≤ 1) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  by_cases hTO : eps ≤ (1 / 31 : ℝ)
  · exact not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_upper_third_thirty_first hc
      hepsPos hTO (by linarith only [halphaLo]) halphaHi
  · have hGe : (1 / 31 : ℝ) ≤ eps := le_of_not_ge hTO
    by_cases hAHiSplit : (7 / 8 : ℝ) ≤ alpha
    · exact refute_three_quarters_twenty_ninth_three hc hepsPos hGe hepsHi hAHiSplit halphaHi
    · have hAHiLe : alpha ≤ (7 / 8 : ℝ) := le_of_not_ge hAHiSplit
      by_cases hEFirst : eps ≤ (30 / 899 : ℝ)
      · exact refute_three_quarters_twenty_ninth_zero hc hepsPos hGe hEFirst halphaLo hAHiLe
      · have hEFirstGe : (30 / 899 : ℝ) ≤ eps := le_of_not_ge hEFirst
        by_cases hAMid : alpha ≤ (13 / 16 : ℝ)
        · exact refute_three_quarters_twenty_ninth_one hc hepsPos hEFirstGe hepsHi halphaLo hAMid
        · exact refute_three_quarters_twenty_ninth_two hc hepsPos hEFirstGe hepsHi
            (le_of_not_ge hAMid) hAHiLe

/-- Unconditional `H_4 ≤ 91` on `0 < eps ≤ 1 / 29` across `3 / 4 ≤ alpha ≤ 1`. -/
theorem coveredBySmallerHomothets_ninety_one_of_threeVsOne_three_quarters_twenty_ninth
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
    (halphaLo : (3 / 4 : ℝ) ≤ alpha) (halphaHi : alpha ≤ 1) :
    CoveredBySmallerHomothets K 91 :=
  coveredBySmallerHomothets_ninety_one_of_not_symmetricGroupPolarCertificate
    hcomp hconv hint hcube hMaxDet ha hLower hcMem hc.1 hcRel hcUniq hεPos hεCone
    (fun hSym => not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_three_quarters_twenty_ninth hc
      hepsPos hepsHi halphaLo halphaHi
      (hasSubcaseTwoBPolarCertificate_of_symmetricGroup hSym))

/-- Polar refutation on `0 < eps ≤ 1 / 22` across `7 / 8 ≤ alpha ≤ 1`. -/
theorem not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_high_alpha_twenty_second
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps) (hepsHi : eps ≤ (1 / 22 : ℝ))
    (halphaLo : (7 / 8 : ℝ) ≤ alpha) (halphaHi : alpha ≤ 1) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  by_cases hTN : eps ≤ (1 / 29 : ℝ)
  · exact not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_three_quarters_twenty_ninth hc
      hepsPos hTN (by linarith only [halphaLo]) halphaHi
  · have hGe : (1 / 29 : ℝ) ≤ eps := le_of_not_ge hTN
    by_cases hAHiSplit : (15 / 16 : ℝ) ≤ alpha
    · exact refute_high_alpha_twenty_second_five hc hepsPos hGe hepsHi hAHiSplit halphaHi
    · have hAHiLe : alpha ≤ (15 / 16 : ℝ) := le_of_not_ge hAHiSplit
      by_cases hEFirst : eps ≤ (51 / 1276 : ℝ)
      · exact refute_high_alpha_twenty_second_zero hc hepsPos hGe hEFirst halphaLo hAHiLe
      · have hEFirstGe : (51 / 1276 : ℝ) ≤ eps := le_of_not_ge hEFirst
        by_cases hAMidSplit : (29 / 32 : ℝ) ≤ alpha
        · exact refute_high_alpha_twenty_second_four hc hepsPos hEFirstGe hepsHi hAMidSplit hAHiLe
        · have hAMidLe : alpha ≤ (29 / 32 : ℝ) := le_of_not_ge hAMidSplit
          by_cases hESecond : eps ≤ (109 / 2552 : ℝ)
          · exact refute_high_alpha_twenty_second_one hc hepsPos hEFirstGe hESecond halphaLo hAMidLe
          · have hESecondGe : (109 / 2552 : ℝ) ≤ eps := le_of_not_ge hESecond
            by_cases hALowSplit : alpha ≤ (57 / 64 : ℝ)
            · exact refute_high_alpha_twenty_second_two hc hepsPos hESecondGe hepsHi halphaLo hALowSplit
            · exact refute_high_alpha_twenty_second_three hc hepsPos hESecondGe hepsHi
                (le_of_not_ge hALowSplit) hAMidLe

/-- Unconditional `H_4 ≤ 91` on `0 < eps ≤ 1 / 22` across `7 / 8 ≤ alpha ≤ 1`. -/
theorem coveredBySmallerHomothets_ninety_one_of_threeVsOne_high_alpha_twenty_second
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
    (hepsPos : 0 < eps) (hepsHi : eps ≤ (1 / 22 : ℝ))
    (halphaLo : (7 / 8 : ℝ) ≤ alpha) (halphaHi : alpha ≤ 1) :
    CoveredBySmallerHomothets K 91 :=
  coveredBySmallerHomothets_ninety_one_of_not_symmetricGroupPolarCertificate
    hcomp hconv hint hcube hMaxDet ha hLower hcMem hc.1 hcRel hcUniq hεPos hεCone
    (fun hSym => not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_high_alpha_twenty_second hc
      hepsPos hepsHi halphaLo halphaHi
      (hasSubcaseTwoBPolarCertificate_of_symmetricGroup hSym))

/-- Polar refutation on `0 < eps ≤ 1 / 19` across `15 / 16 ≤ alpha ≤ 1`. -/
theorem not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_top_alpha_nineteenth
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps) (hepsHi : eps ≤ (1 / 19 : ℝ))
    (halphaLo : (15 / 16 : ℝ) ≤ alpha) (halphaHi : alpha ≤ 1) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  by_cases hTS : eps ≤ (1 / 26 : ℝ)
  · exact not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_top_alpha_twenty_sixth hc
      hepsPos hTS halphaLo halphaHi
  · exact refute_top_alpha_nineteenth_zero hc hepsPos (le_of_not_ge hTS) hepsHi halphaLo halphaHi

/-- Unconditional `H_4 ≤ 91` on `0 < eps ≤ 1 / 19` across `15 / 16 ≤ alpha ≤ 1`. -/
theorem coveredBySmallerHomothets_ninety_one_of_threeVsOne_top_alpha_nineteenth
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
    (hepsPos : 0 < eps) (hepsHi : eps ≤ (1 / 19 : ℝ))
    (halphaLo : (15 / 16 : ℝ) ≤ alpha) (halphaHi : alpha ≤ 1) :
    CoveredBySmallerHomothets K 91 :=
  coveredBySmallerHomothets_ninety_one_of_not_symmetricGroupPolarCertificate
    hcomp hconv hint hcube hMaxDet ha hLower hcMem hc.1 hcRel hcUniq hεPos hεCone
    (fun hSym => not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_top_alpha_nineteenth hc
      hepsPos hepsHi halphaLo halphaHi
      (hasSubcaseTwoBPolarCertificate_of_symmetricGroup hSym))

/-- Polar refutation on `0 < eps ≤ 1 / 18` across `31 / 32 ≤ alpha ≤ 1`. -/
theorem not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_near_top_eighteenth
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsPos : 0 < eps) (hepsHi : eps ≤ (1 / 18 : ℝ))
    (halphaLo : (31 / 32 : ℝ) ≤ alpha) (halphaHi : alpha ≤ 1) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  by_cases hTO : eps ≤ (1 / 21 : ℝ)
  · exact not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_near_top_twenty_first hc
      hepsPos hTO halphaLo halphaHi
  · exact refute_near_top_eighteenth_zero hc hepsPos (le_of_not_ge hTO) hepsHi halphaLo halphaHi

/-- Unconditional `H_4 ≤ 91` on `0 < eps ≤ 1 / 18` across `31 / 32 ≤ alpha ≤ 1`. -/
theorem coveredBySmallerHomothets_ninety_one_of_threeVsOne_near_top_eighteenth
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
    (hepsPos : 0 < eps) (hepsHi : eps ≤ (1 / 18 : ℝ))
    (halphaLo : (31 / 32 : ℝ) ≤ alpha) (halphaHi : alpha ≤ 1) :
    CoveredBySmallerHomothets K 91 :=
  coveredBySmallerHomothets_ninety_one_of_not_symmetricGroupPolarCertificate
    hcomp hconv hint hcube hMaxDet ha hLower hcMem hc.1 hcRel hcUniq hεPos hεCone
    (fun hSym => not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_near_top_eighteenth hc
      hepsPos hepsHi halphaLo halphaHi
      (hasSubcaseTwoBPolarCertificate_of_symmetricGroup hSym))


/-! ## Section 3: Extended Two-Dimensional Interior Critical `diagFace` Strip (`127 / 1024 ≤ eps ≤ 1 / 8`) -/

private lemma ext_diagFace_band_near_rigid_ray
    {PointPool : Set (Fin 4 → ℝ)} {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsLo : (127 / 1024 : ℝ) ≤ eps) (hepsHi : eps ≤ (1 / 8 : ℝ))
    (hBandLo : 1 ≤ alpha * (3 - 12 * eps))
    (hBandHi : alpha * (3 - 12 * eps) ≤ 1 + (1 / 16384 : ℝ))
    (hCube : ∀ x ∈ PointPool, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    (hChords : ∀ k : Fin 4, c k ∈ PointPool ∧ c k - stdBasis k ∈ PointPool)
    {u yMin : Fin 4 → ℝ} (huAbs : ∀ r : Fin 4, |u r| ≤ 1)
    (hyMinMem : yMin ∈ PointPool)
    (hSup : ∀ y ∈ PointPool, (∑ k : Fin 4, u k * y k) ≤ ∑ k : Fin 4, u k * c 0 k)
    (hDir : 0 ≤ ∑ k : Fin 4, u k * contactQuarterDir c diagFaceSourceZeroBoxIndex k)
    (hWid : (∑ k : Fin 4, u k * (c 0 k - yMin k)) = 1) :
    (5672 / 10000 : ℝ) ≤ u 0 ∧
    |u 1 - u 0| + |u 2 - u 0| + |u 3| ≤ (2 / 129 : ℝ) * u 0 + (1 / 800 : ℝ) := by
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
  have huZeroHi : u 0 ≤ 1 := (abs_le.mp (huAbs 0)).2
  have hUOneDiffNonneg : 0 ≤ u 0 - u 1 := by nlinarith only [hCOne, hepsLo]
  have hUTwoDiffNonneg : 0 ≤ u 0 - u 2 := by nlinarith only [hCTwo, hepsLo]
  have hAlphaLower : (256 / 387 : ℝ) ≤ alpha := by
    have hUpperDen : 3 - 12 * eps ≤ (387 / 256 : ℝ) := by linarith only [hepsLo]
    have hAlphaNonneg : 0 ≤ alpha := by
      have hPos : 0 < 3 - 12 * eps := by linarith only [hepsHi]
      exact nonneg_of_mul_nonneg_left (by linarith only [hBandLo]) hPos
    nlinarith only [hBandLo, hUpperDen, hAlphaNonneg]
  have hAlphaUpper : alpha ≤ (16385 / 24576 : ℝ) := by
    have hLowerDen : (3 / 2 : ℝ) ≤ 3 - 12 * eps := by linarith only [hepsHi]
    have hAlphaNonneg : 0 ≤ alpha := by linarith only [hAlphaLower]
    nlinarith only [hBandHi, hLowerDen, hAlphaNonneg]
  have hSubThree :
      0 ≤ (u 0 * 1 + u 1 * (1 / 2 - eps) + u 2 * (1 / 2 - eps) + u 3 * (1 / 2 - eps)) -
        (u 0 * (1 / 2 + alpha * eps) + u 1 * (1 / 2 + alpha * eps) +
          u 2 * (1 / 2 + alpha * eps) + u 3 * (1 - 1)) := by
    linarith only [hBThree]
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
  have hPolyLe :
      (alpha * eps * (1 - 4 * eps) - 2 * eps ^ 2) * (u 0 - u 1) +
      (1 - 3 * eps + alpha * eps * (1 - 4 * eps)) * (u 0 - u 2) ≤
      eps * (1 / 16384 : ℝ) := by
    have hTauLe : (alpha * (3 - 12 * eps) - 1) * u 0 ≤ (1 / 16384 : ℝ) := by
      have hTauHi : alpha * (3 - 12 * eps) - 1 ≤ (1 / 16384 : ℝ) := by linarith only [hBandHi]
      calc (alpha * (3 - 12 * eps) - 1) * u 0 ≤ (1 / 16384 : ℝ) * 1 :=
            mul_le_mul hTauHi huZeroHi huZeroNonneg (by norm_num)
        _ = (1 / 16384 : ℝ) := mul_one _
    have hScaledTau := mul_le_mul_of_nonneg_left hTauLe (show 0 ≤ eps by linarith only [hepsLo])
    nlinarith only [hComb, hScaledTau, hSubThree, hDir, hepsLo, hepsHi]
  have hCoeffOneGe : (1 / 12 : ℝ) * eps ≤ alpha * eps * (1 - 4 * eps) - 2 * eps ^ 2 := by
    have hThird : (1 / 3 : ℝ) ≤ alpha * (1 - 4 * eps) := by linarith only [hBandLo]
    have hThirdEps := mul_le_mul_of_nonneg_right hThird (show 0 ≤ eps by linarith only [hepsLo])
    nlinarith only [hThirdEps, hepsLo, hepsHi]
  have hCoeffTwoGe : (5 / 8 : ℝ) ≤ 1 - 3 * eps + alpha * eps * (1 - 4 * eps) := by
    nlinarith only [hCoeffOneGe, hepsLo, hepsHi]
  have hDiffOneHi : u 0 - u 1 ≤ (3 / 4096 : ℝ) := by
    have hTermTwoNonneg : 0 ≤ (1 - 3 * eps + alpha * eps * (1 - 4 * eps)) * (u 0 - u 2) :=
      mul_nonneg (by linarith only [hCoeffTwoGe]) hUTwoDiffNonneg
    have hTermOneLe : ((1 / 12 : ℝ) * eps) * (u 0 - u 1) ≤ eps * (1 / 16384 : ℝ) := by
      have hM := mul_le_mul_of_nonneg_right hCoeffOneGe hUOneDiffNonneg
      linarith only [hPolyLe, hTermTwoNonneg, hM]
    have hEpsPos : 0 < eps := by linarith only [hepsLo]
    have hCanc : eps * ((1 / 12 : ℝ) * (u 0 - u 1)) ≤ eps * (1 / 16384 : ℝ) := by
      linarith only [hTermOneLe]
    have hDiv := le_of_mul_le_mul_left hCanc hEpsPos
    linarith only [hDiv]
  have hDiffTwoHi : u 0 - u 2 ≤ (1 / 81920 : ℝ) := by
    have hTermOneNonneg : 0 ≤ (alpha * eps * (1 - 4 * eps) - 2 * eps ^ 2) * (u 0 - u 1) :=
      mul_nonneg (by linarith only [hCoeffOneGe, hepsLo]) hUOneDiffNonneg
    have hTermTwoLe : (5 / 8 : ℝ) * (u 0 - u 2) ≤ eps * (1 / 16384 : ℝ) := by
      have hM := mul_le_mul_of_nonneg_right hCoeffTwoGe hUTwoDiffNonneg
      linarith only [hPolyLe, hTermOneNonneg, hM]
    linarith only [hTermTwoLe, hepsHi]
  have hThreeUpper : u 3 ≤ (1 / 8192 : ℝ) := by
    have hDirId :
        2 * (u 0 * (-(1 + (1 - alpha) * eps) / 2) + u 1 * (alpha * eps / 2) +
          u 2 * ((1 - (1 - alpha) * eps) / 2) + u 3 * (-eps / 2)) =
        eps * ((3 * alpha - 2) * u 0 - u 3) - alpha * eps * (u 0 - u 1) -
        (1 - (1 - alpha) * eps) * (u 0 - u 2) := by ring
    have hSubFirst : 0 ≤ alpha * eps * (u 0 - u 1) :=
      mul_nonneg (mul_nonneg (by linarith only [hAlphaLower]) (by linarith only [hepsLo]))
        hUOneDiffNonneg
    have hSubSecond : 0 ≤ (1 - (1 - alpha) * eps) * (u 0 - u 2) :=
      mul_nonneg (by nlinarith only [hAlphaLower, hAlphaUpper, hepsLo, hepsHi]) hUTwoDiffNonneg
    have hEpsPos : 0 < eps := by linarith only [hepsLo]
    have hRaw : u 3 ≤ (3 * alpha - 2) * u 0 := by
      have hProdNonneg : 0 ≤ eps * ((3 * alpha - 2) * u 0 - u 3) := by
        linarith only [hDir, hDirId, hSubFirst, hSubSecond]
      have hDiffNonneg := nonneg_of_mul_nonneg_right hProdNonneg hEpsPos
      linarith only [hDiffNonneg]
    have hSlopeUpper : 3 * alpha - 2 ≤ (1 / 8192 : ℝ) := by linarith only [hAlphaUpper]
    by_cases hSlopeSign : 0 ≤ 3 * alpha - 2
    · calc u 3 ≤ (3 * alpha - 2) * u 0 := hRaw
        _ ≤ (1 / 8192 : ℝ) * 1 := mul_le_mul hSlopeUpper huZeroHi huZeroNonneg (by norm_num)
        _ = (1 / 8192 : ℝ) := mul_one _
    · have hNonpos : (3 * alpha - 2) * u 0 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (le_of_lt (not_le.mp hSlopeSign)) huZeroNonneg
      linarith only [hRaw, hNonpos]
  have hThreeLower : -((2 / 129 : ℝ) * u 0 + (1 / 2000 : ℝ)) ≤ u 3 := by
    have hSubId :
        (u 0 * 1 + u 1 * (1 / 2 - eps) + u 2 * (1 / 2 - eps) + u 3 * (1 / 2 - eps)) -
        (u 0 * (1 / 2 + alpha * eps) + u 1 * (1 / 2 + alpha * eps) +
          u 2 * (1 / 2 + alpha * eps) + u 3 * 0) =
        (1 / 2 - eps) * (u 3 - (3 * alpha - 2) * u 0) +
        (1 / 2 : ℝ) * (alpha * (3 - 12 * eps) - 1) * u 0 +
        (1 + alpha) * eps * ((u 0 - u 1) + (u 0 - u 2)) := by ring
    have hTauHalfLe : (1 / 2 : ℝ) * (alpha * (3 - 12 * eps) - 1) * u 0 ≤ (1 / 32768 : ℝ) := by
      have hTauHi : alpha * (3 - 12 * eps) - 1 ≤ (1 / 16384 : ℝ) := by linarith only [hBandHi]
      nlinarith only [hBandLo, hTauHi, huZeroNonneg, huZeroHi]
    have hDiffTermLe : (1 + alpha) * eps * ((u 0 - u 1) + (u 0 - u 2)) ≤
        (2498621 / 16106127360 : ℝ) := by
      have hFacHi : (1 + alpha) * eps ≤ (40961 / 196608 : ℝ) := by
        nlinarith only [hAlphaLower, hAlphaUpper, hepsLo, hepsHi]
      have hSumNonneg : 0 ≤ (u 0 - u 1) + (u 0 - u 2) := add_nonneg hUOneDiffNonneg hUTwoDiffNonneg
      have hSumHi : (u 0 - u 1) + (u 0 - u 2) ≤ (61 / 81920 : ℝ) := by
        linarith only [hDiffOneHi, hDiffTwoHi]
      have hProd := mul_le_mul hFacHi hSumHi hSumNonneg (by norm_num)
      linarith only [hProd]
    have hGapLe : (3 * alpha - 2) * u 0 - u 3 ≤ (1 / 2000 : ℝ) := by
      have hScaledGap : (1 / 2 - eps) * ((3 * alpha - 2) * u 0 - u 3) ≤
          (2990141 / 16106127360 : ℝ) := by
        linarith only [hSubThree, hSubId, hTauHalfLe, hDiffTermLe]
      have hDenGe : (3 / 8 : ℝ) ≤ 1 / 2 - eps := by linarith only [hepsHi]
      by_cases hGapNonneg : 0 ≤ (3 * alpha - 2) * u 0 - u 3
      · have hM := mul_le_mul_of_nonneg_right hDenGe hGapNonneg
        linarith only [hM, hScaledGap]
      · linarith only [not_le.mp hGapNonneg]
    have hSlopeLo : -(2 / 129 : ℝ) * u 0 ≤ (3 * alpha - 2) * u 0 :=
      mul_le_mul_of_nonneg_right (by linarith only [hAlphaLower]) huZeroNonneg
    linarith only [hGapLe, hSlopeLo]
  have hAbsThree : |u 3| ≤ (2 / 129 : ℝ) * u 0 + (1 / 2000 : ℝ) :=
    abs_le.mpr ⟨hThreeLower, by linarith only [hThreeUpper, huZeroNonneg]⟩
  have hTotalErr : |u 1 - u 0| + |u 2 - u 0| + |u 3| ≤ (2 / 129 : ℝ) * u 0 + (1 / 800 : ℝ) := by
    have hAbsOne : |u 1 - u 0| = u 0 - u 1 := by
      rw [abs_sub_comm, abs_of_nonneg hUOneDiffNonneg]
    have hAbsTwo : |u 2 - u 0| = u 0 - u 2 := by
      rw [abs_sub_comm, abs_of_nonneg hUTwoDiffNonneg]
    linarith only [hAbsOne, hAbsTwo, hDiffOneHi, hDiffTwoHi, hAbsThree]
  have hyZ := (hCube yMin hyMinMem 0).1
  have hyO := (hCube yMin hyMinMem 1).1
  have hyOHi := (hCube yMin hyMinMem 1).2
  have hyTw := (hCube yMin hyMinMem 2).1
  have hyTwHi := (hCube yMin hyMinMem 2).2
  have hyTh := (hCube yMin hyMinMem 3).1
  have hyThHi := (hCube yMin hyMinMem 3).2
  simp only [Fin.sum_univ_four, Fin.isValue, hc.1 0,
    hc.2.1 0 1 (by decide) (by decide), hc.2.1 0 2 (by decide) (by decide),
    hc.2.1 0 3 (by decide) (by decide)] at hWid
  have hWidDecomp :
      u 0 * (1 - yMin 0) + u 1 * (1 / 2 - eps - yMin 1) +
        u 2 * (1 / 2 - eps - yMin 2) + u 3 * (1 / 2 - eps - yMin 3) =
      u 0 * ((1 - yMin 0) + (1 / 2 - eps - yMin 1) + (1 / 2 - eps - yMin 2)) -
      (u 0 - u 1) * (1 / 2 - eps - yMin 1) -
      (u 0 - u 2) * (1 / 2 - eps - yMin 2) +
      u 3 * (1 / 2 - eps - yMin 3) := by ring
  have hMainCoeffLe :
      u 0 * ((1 - yMin 0) + (1 / 2 - eps - yMin 1) + (1 / 2 - eps - yMin 2)) ≤
      (897 / 512 : ℝ) * u 0 := by
    have hCoeff : (1 - yMin 0) + (1 / 2 - eps - yMin 1) + (1 / 2 - eps - yMin 2) ≤
        (897 / 512 : ℝ) := by
      linarith only [hyZ, hyO, hyTw, hepsLo]
    have hM := mul_le_mul_of_nonneg_right hCoeff huZeroNonneg
    linarith only [hM]
  have hErrOne : -(u 0 - u 1) * (1 / 2 - eps - yMin 1) ≤ (15 / 32768 : ℝ) := by
    have hYLo : -(5 / 8 : ℝ) ≤ 1 / 2 - eps - yMin 1 := by linarith only [hepsHi, hyOHi]
    nlinarith only [hUOneDiffNonneg, hDiffOneHi, hYLo]
  have hErrTwo : -(u 0 - u 2) * (1 / 2 - eps - yMin 2) ≤ (5 / 655360 : ℝ) := by
    have hYLo : -(5 / 8 : ℝ) ≤ 1 / 2 - eps - yMin 2 := by linarith only [hepsHi, hyTwHi]
    nlinarith only [hUTwoDiffNonneg, hDiffTwoHi, hYLo]
  have hErrThree : u 3 * (1 / 2 - eps - yMin 3) ≤
      (5 / 516 : ℝ) * u 0 + (5 / 16000 : ℝ) := by
    have hAbsY : |1 / 2 - eps - yMin 3| ≤ (5 / 8 : ℝ) :=
      abs_le.mpr ⟨by linarith only [hepsHi, hyThHi], by linarith only [hepsLo, hyTh]⟩
    have hProd := mul_le_mul hAbsThree hAbsY (abs_nonneg _) (by linarith only [huZeroNonneg])
    have hRaw : u 3 * (1 / 2 - eps - yMin 3) ≤ |u 3| * |1 / 2 - eps - yMin 3| := by
      rw [← abs_mul]; exact le_abs_self _
    linarith only [hRaw, hProd]
  have huZeroGe : (5672 / 10000 : ℝ) ≤ u 0 := by
    linarith only [hWid, hWidDecomp, hMainCoeffLe, hErrOne, hErrTwo, hErrThree]
  exact ⟨huZeroGe, hTotalErr⟩

private lemma ext_diagFace_band_hub_bounds
    {PointPool PolarPool : Set (Fin 4 → ℝ)} {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsLo : (127 / 1024 : ℝ) ≤ eps) (hepsHi : eps ≤ (1 / 8 : ℝ))
    (hBandLo : 1 ≤ alpha * (3 - 12 * eps))
    (hBandHi : alpha * (3 - 12 * eps) ≤ 1 + (1 / 16384 : ℝ))
    (hChords : ∀ k : Fin 4, c k ∈ PointPool ∧ c k - stdBasis k ∈ PointPool)
    (hPolar : ∀ w ∈ PolarPool, ∀ x ∈ PointPool, ∀ y ∈ PointPool,
      |∑ k : Fin 4, w k * (x k - y k)| ≤ 1)
    {i pIdx qIdx : Fin 4}
    (hTriple : (i = 0 ∧ pIdx = 1 ∧ qIdx = 2) ∨
      (i = 1 ∧ pIdx = 2 ∧ qIdx = 0) ∨
      (i = 2 ∧ pIdx = 0 ∧ qIdx = 1))
    {w : Fin 4 → ℝ} (hwMem : w ∈ PolarPool)
    (hwEq : (∑ k : Fin 4, w k * (c 3 k - c i k)) = 1) :
    (533 / 1000 : ℝ) ≤ w 3 ∧ w 3 ≤ 1 ∧
    0 ≤ w pIdx - w i ∧ w pIdx - w i ≤ (1024 / 639 : ℝ) ∧
    0 ≤ w qIdx - w i ∧ w qIdx - w i ≤ (1024 / 639 : ℝ) ∧
    (24 / 5 : ℝ) - (601 / 200 : ℝ) * w 3 ≤ (w pIdx - w i) + (w qIdx - w i) := by
  have hwAbs : ∀ r : Fin 4, |w r| ≤ 1 := polar_coord_abs_le_one hChords hPolar hwMem
  have hP := (abs_le.mp (hwAbs 3)).2
  have hQLo := (abs_le.mp (hwAbs i)).1
  have hQHi := (abs_le.mp (hwAbs i)).2
  let tauVal : ℝ := alpha * (3 - 12 * eps) - 1
  have hTauNonneg : 0 ≤ tauVal := by dsimp [tauVal]; linarith only [hBandLo]
  have hTauHi : tauVal ≤ (1 / 16384 : ℝ) := by dsimp [tauVal]; linarith only [hBandHi]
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
  have hXNumLe : w pIdx - w i ≤ (1024 / 639 : ℝ) := by
    refine le_trans hXLe ?_
    rw [div_le_iff₀ (by linarith only [hepsLo])]; linarith only [hepsLo]
  have hYNumLe : w qIdx - w i ≤ (1024 / 639 : ℝ) := by
    refine le_trans hYLe ?_
    rw [div_le_iff₀ (by linarith only [hepsLo])]; linarith only [hepsLo]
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
  have hQDropNonneg : 0 ≤ (3 / 2 : ℝ) * (1 - 2 * eps) * (1 - 8 * eps) * (1 + w i) :=
    mul_nonneg (by nlinarith only [hepsLo, hepsHi]) (by linarith only [hQLo])
  have hScaledSum :
      (3 / 2 : ℝ) * (1 + 2 * eps - 16 * eps ^ 2) * (1 - w 3) +
      6 * eps * (1 - 2 * eps) * w 3 -
      (3965 / 10469376 : ℝ) * eps ≤
      4 * eps * (1 - 3 * eps) * ((w pIdx - w i) + (w qIdx - w i)) := by
    have hExact :
        4 * eps * (1 - 3 * eps) * ((w pIdx - w i) + (w qIdx - w i)) =
        (3 / 2 : ℝ) * (1 + 2 * eps - 16 * eps ^ 2) * (1 - w 3) +
        6 * eps * (1 - 2 * eps) * w 3 +
        (3 / 2 : ℝ) * (1 - 2 * eps) * (1 - 8 * eps) * (1 + w i) -
        3 * eps * tauVal * w i -
        eps * tauVal * ((w pIdx - w i) + (w qIdx - w i)) := by
      have hScaled := congr_arg (fun z => (3 - 12 * eps) * z) hPairId
      dsimp [tauVal]
      linarith [show (3 - 12 * eps) *
          ((1 + alpha) * eps * ((w pIdx - w i) + (w qIdx - w i)) +
            (1 / 2 + eps) * w 3 - w i * (1 / 2 - (2 + 3 * alpha) * eps)) -
          (3 - 12 * eps) * 1 =
          4 * eps * (1 - 3 * eps) * ((w pIdx - w i) + (w qIdx - w i)) -
          ((3 / 2 : ℝ) * (1 + 2 * eps - 16 * eps ^ 2) * (1 - w 3) +
            6 * eps * (1 - 2 * eps) * w 3 +
            (3 / 2 : ℝ) * (1 - 2 * eps) * (1 - 8 * eps) * (1 + w i) -
            3 * eps * (alpha * (3 - 12 * eps) - 1) * w i -
            eps * (alpha * (3 - 12 * eps) - 1) * ((w pIdx - w i) + (w qIdx - w i))) by ring,
        hScaled]
    have hErrFirst : 3 * eps * tauVal * w i ≤ (3 / 16384 : ℝ) * eps := by
      have hEpsNonneg : 0 ≤ eps := by linarith only [hepsLo]
      have hTauW : tauVal * w i ≤ (1 / 16384 : ℝ) := by
        nlinarith only [hTauNonneg, hTauHi, hQLo, hQHi]
      nlinarith only [hEpsNonneg, hTauW]
    have hErrSecond : eps * tauVal * ((w pIdx - w i) + (w qIdx - w i)) ≤
        (1 / 5112 : ℝ) * eps := by
      have hEpsNonneg : 0 ≤ eps := by linarith only [hepsLo]
      have hSumHi : (w pIdx - w i) + (w qIdx - w i) ≤ (2048 / 639 : ℝ) := by
        linarith only [hXNumLe, hYNumLe]
      have hTauS : tauVal * ((w pIdx - w i) + (w qIdx - w i)) ≤ (1 / 5112 : ℝ) := by
        nlinarith only [hTauNonneg, hTauHi, hSumHi]
      nlinarith only [hEpsNonneg, hTauS]
    linarith only [hExact, hQDropNonneg, hErrFirst, hErrSecond]
  have hPGe : (533 / 1000 : ℝ) ≤ w 3 := by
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
    have hLeadPos : 0 < (3 / 4 : ℝ) * (1 + 2 * eps) ^ 2 * (1 - 4 * eps) := by
      have hSqPos : 0 < (1 + 2 * eps) ^ 2 := sq_pos_of_pos (by linarith only [hepsLo])
      nlinarith only [hSqPos, hepsHi]
    have hDiffP :
        0 ≤ ((3 / 4 : ℝ) * (1 + 2 * eps) ^ 2 * (1 - 4 * eps)) * (w 3 - (533 / 1000 : ℝ)) := by
      have hPoly :
          8 * eps * (1 - 3 * eps) -
          (((3 / 2 : ℝ) * (1 + 2 * eps - 16 * eps ^ 2) * (1 - w 3) +
            6 * eps * (1 - 2 * eps) * w 3 -
            (3965 / 10469376 : ℝ) * eps) * (1 / 2 + eps)) =
          ((3 / 4 : ℝ) * (1 + 2 * eps) ^ 2 * (1 - 4 * eps)) * (w 3 - (533 / 1000 : ℝ)) -
          ((1 / 20 : ℝ) * (1 - 8 * eps) * (7 - 44 * eps + 44 * eps ^ 2) +
            (1 / 4000 : ℝ) * (1 + 2 * eps) ^ 2 * (1 - 4 * eps) -
            (3965 / 10469376 : ℝ) * eps * (1 / 2 + eps)) := by ring
      have hRemNonneg :
          0 ≤ (1 / 20 : ℝ) * (1 - 8 * eps) * (7 - 44 * eps + 44 * eps ^ 2) +
            (1 / 4000 : ℝ) * (1 + 2 * eps) ^ 2 * (1 - 4 * eps) -
            (3965 / 10469376 : ℝ) * eps * (1 / 2 + eps) := by
        have hFirst : 0 ≤ (1 / 20 : ℝ) * (1 - 8 * eps) * (7 - 44 * eps + 44 * eps ^ 2) := by
          nlinarith only [hepsLo, hepsHi]
        have hSecond : (3965 / 10469376 : ℝ) * eps * (1 / 2 + eps) ≤
            (1 / 4000 : ℝ) * (1 + 2 * eps) ^ 2 * (1 - 4 * eps) := by
          have hLo : (1 / 8000 : ℝ) ≤ (1 / 4000 : ℝ) * (1 + 2 * eps) ^ 2 * (1 - 4 * eps) := by
            have hA : (1 : ℝ) ≤ (1 + 2 * eps) ^ 2 := by nlinarith only [hepsLo]
            have hB : (1 / 2 : ℝ) ≤ 1 - 4 * eps := by linarith only [hepsHi]
            nlinarith only [hA, hB]
          have hHi : (3965 / 10469376 : ℝ) * eps * (1 / 2 + eps) ≤ (1 / 8000 : ℝ) := by
            nlinarith only [hepsLo, hepsHi]
          linarith only [hLo, hHi]
        linarith only [hFirst, hSecond]
      linarith only [hCombLower, hCombUpper, hPoly, hRemNonneg]
    nlinarith only [hDiffP, hLeadPos]
  have hOneMinusTerm :
      4 * eps * (1 - 3 * eps) * ((24 / 5 : ℝ) * (1 - w 3)) ≤
      (3 / 2 : ℝ) * (1 + 2 * eps - 16 * eps ^ 2) * (1 - w 3) := by
    have hFac : 0 ≤ (3 / 2 : ℝ) * (1 + 2 * eps - 16 * eps ^ 2) -
        4 * eps * (1 - 3 * eps) * (24 / 5 : ℝ) := by
      have hFact : (3 / 2 : ℝ) * (1 + 2 * eps - 16 * eps ^ 2) -
          4 * eps * (1 - 3 * eps) * (24 / 5 : ℝ) =
          (3 / 10 : ℝ) * (1 - 8 * eps) * (5 - 14 * eps) := by ring
      nlinarith only [hFact, hepsLo, hepsHi]
    nlinarith only [hFac, hP]
  have hPTerm :
      4 * eps * (1 - 3 * eps) * ((359 / 200 : ℝ) * w 3) ≤
      6 * eps * (1 - 2 * eps) * w 3 - (3965 / 10469376 : ℝ) * eps := by
    have hMain : (163 / 51200 : ℝ) * eps * w 3 ≤
        (6 * eps * (1 - 2 * eps) - 4 * eps * (1 - 3 * eps) * (359 / 200 : ℝ)) * w 3 := by
      have hC : (163 / 51200 : ℝ) * eps ≤
          6 * eps * (1 - 2 * eps) - 4 * eps * (1 - 3 * eps) * (359 / 200 : ℝ) := by
        have hFact : (6 * eps * (1 - 2 * eps) - 4 * eps * (1 - 3 * eps) * (359 / 200 : ℝ)) -
            (163 / 51200 : ℝ) * eps =
            eps * ((477 / 50 : ℝ) * (eps - (127 / 1024 : ℝ))) := by ring
        have hProd : 0 ≤ eps * ((477 / 50 : ℝ) * (eps - (127 / 1024 : ℝ))) :=
          mul_nonneg (by linarith only [hepsLo]) (by linarith only [hepsLo])
        linarith only [hFact, hProd]
      exact mul_le_mul_of_nonneg_right hC (by linarith only [hPGe])
    have hSub : (3965 / 10469376 : ℝ) * eps ≤ (163 / 51200 : ℝ) * eps * w 3 := by
      have hEpsNonneg : 0 ≤ eps := by linarith only [hepsLo]
      nlinarith only [hEpsNonneg, hPGe]
    linarith [show (6 * eps * (1 - 2 * eps) - 4 * eps * (1 - 3 * eps) * (359 / 200 : ℝ)) * w 3 =
      6 * eps * (1 - 2 * eps) * w 3 - 4 * eps * (1 - 3 * eps) * ((359 / 200 : ℝ) * w 3) by ring,
      hMain, hSub]
  have hSumClean :
      (24 / 5 : ℝ) - (601 / 200 : ℝ) * w 3 ≤ (w pIdx - w i) + (w qIdx - w i) := by
    have hFacPos : 0 < 4 * eps * (1 - 3 * eps) := by nlinarith only [hepsLo, hepsHi]
    have hCombined :
        4 * eps * (1 - 3 * eps) * ((24 / 5 : ℝ) - (601 / 200 : ℝ) * w 3) ≤
        4 * eps * (1 - 3 * eps) * ((w pIdx - w i) + (w qIdx - w i)) := by
      have hLin : (24 / 5 : ℝ) * (1 - w 3) + (359 / 200 : ℝ) * w 3 =
          (24 / 5 : ℝ) - (601 / 200 : ℝ) * w 3 := by ring
      nlinarith only [hScaledSum, hOneMinusTerm, hPTerm, hLin]
    exact le_of_mul_le_mul_left hCombined hFacPos
  exact ⟨hPGe, hP,
    by linarith only [hSumClean, hP, hYNumLe], hXNumLe,
    by linarith only [hSumClean, hP, hXNumLe], hYNumLe,
    hSumClean⟩

private lemma ext_diagFace_band_det_decomp {wZero wOne wTwo uDF : Fin 4 → ℝ} :
    (let idDF : Fin 4 → ℝ := fun k => (![(1 : ℝ), 1, 1, 0] : Fin 4 → ℝ) k * uDF 0;
    (Matrix.of ![wZero, wOne, uDF, stdBasis 2]).det =
      (Matrix.of ![wZero, wOne, idDF, stdBasis 2]).det +
      (uDF 1 - uDF 0) * (Matrix.of ![wZero, wOne, stdBasis 1, stdBasis 2]).det +
      (uDF 2 - uDF 0) * (Matrix.of ![wZero, wOne, stdBasis 2, stdBasis 2]).det +
      uDF 3 * (Matrix.of ![wZero, wOne, stdBasis 3, stdBasis 2]).det ∧
    (Matrix.of ![wOne, wTwo, uDF, stdBasis 0]).det =
      (Matrix.of ![wOne, wTwo, idDF, stdBasis 0]).det +
      (uDF 1 - uDF 0) * (Matrix.of ![wOne, wTwo, stdBasis 1, stdBasis 0]).det +
      (uDF 2 - uDF 0) * (Matrix.of ![wOne, wTwo, stdBasis 2, stdBasis 0]).det +
      uDF 3 * (Matrix.of ![wOne, wTwo, stdBasis 3, stdBasis 0]).det ∧
    (Matrix.of ![wTwo, wZero, uDF, stdBasis 1]).det =
      (Matrix.of ![wTwo, wZero, idDF, stdBasis 1]).det +
      (uDF 1 - uDF 0) * (Matrix.of ![wTwo, wZero, stdBasis 1, stdBasis 1]).det +
      (uDF 2 - uDF 0) * (Matrix.of ![wTwo, wZero, stdBasis 2, stdBasis 1]).det +
      uDF 3 * (Matrix.of ![wTwo, wZero, stdBasis 3, stdBasis 1]).det ∧
    (Matrix.of ![wZero, wOne, wTwo, uDF]).det =
      (Matrix.of ![wZero, wOne, wTwo, idDF]).det +
      (uDF 1 - uDF 0) * (Matrix.of ![wZero, wOne, wTwo, stdBasis 1]).det +
      (uDF 2 - uDF 0) * (Matrix.of ![wZero, wOne, wTwo, stdBasis 2]).det +
      uDF 3 * (Matrix.of ![wZero, wOne, wTwo, stdBasis 3]).det) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    { simp only [apex_det_four_rows_eq, apexDetThreeCols, stdBasis, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
      ring }

private lemma quad_factor_linear_sum_lb {a b c d U LFirst LSecond : ℝ}
    (hU : 0 ≤ U) (haHi : a ≤ U) (hbHi : b ≤ U) (hcHi : c ≤ U) (hdLo : 0 ≤ d) (hdHi : d ≤ U)
    (hSumAC : LFirst ≤ a + c) (hSumBD : LSecond ≤ b + d) :
    U * (LFirst + LSecond) - 3 * U ^ 2 ≤ a * b - a * d + c * d := by
  have hId : (a * b - a * d + c * d) - (U * ((a + c) + (b + d)) - 3 * U ^ 2) =
      (U - a) * d + (U - d) * (2 * U - c) + (U - a) * (U - b) := by ring
  have hTOne : 0 ≤ (U - a) * d := mul_nonneg (by linarith only [haHi]) hdLo
  have hTTwo : 0 ≤ (U - d) * (2 * U - c) :=
    mul_nonneg (by linarith only [hdHi]) (by linarith only [hU, hcHi])
  have hTThree : 0 ≤ (U - a) * (U - b) :=
    mul_nonneg (by linarith only [haHi]) (by linarith only [hbHi])
  have hUSum := mul_le_mul_of_nonneg_left (add_le_add hSumAC hSumBD) hU
  linarith only [hId, hTOne, hTTwo, hTThree, hUSum]

private lemma multilinear_ext_band_allSmall_pos {pA pB pC : ℝ}
    (hALo : (533 / 1000 : ℝ) ≤ pA) (hAHi : pA ≤ (139 / 200 : ℝ))
    (hBLo : (533 / 1000 : ℝ) ≤ pB) (hBHi : pB ≤ (139 / 200 : ℝ))
    (hCLo : (533 / 1000 : ℝ) ≤ pC) (hCHi : pC ≤ (139 / 200 : ℝ)) :
    (17808 / 10000 : ℝ) <
      pA * ((1024 / 639 : ℝ) * (((24 / 5 : ℝ) - (601 / 200 : ℝ) * pB) +
          ((24 / 5 : ℝ) - (601 / 200 : ℝ) * pC)) - 3 * (1024 / 639 : ℝ) ^ 2) +
      pB * ((1024 / 639 : ℝ) * (((24 / 5 : ℝ) - (601 / 200 : ℝ) * pC) +
          ((24 / 5 : ℝ) - (601 / 200 : ℝ) * pA)) - 3 * (1024 / 639 : ℝ) ^ 2) +
      pC * ((1024 / 639 : ℝ) * (((24 / 5 : ℝ) - (601 / 200 : ℝ) * pA) +
          ((24 / 5 : ℝ) - (601 / 200 : ℝ) * pB)) - 3 * (1024 / 639 : ℝ) ^ 2) := by
  let lA : ℝ := (pA - 533 / 1000) / (81 / 500)
  let rA : ℝ := (139 / 200 - pA) / (81 / 500)
  let lB : ℝ := (pB - 533 / 1000) / (81 / 500)
  let rB : ℝ := (139 / 200 - pB) / (81 / 500)
  let lC : ℝ := (pC - 533 / 1000) / (81 / 500)
  let rC : ℝ := (139 / 200 - pC) / (81 / 500)
  have hId :
      (pA * ((1024 / 639 : ℝ) * (((24 / 5 : ℝ) - (601 / 200 : ℝ) * pB) +
          ((24 / 5 : ℝ) - (601 / 200 : ℝ) * pC)) - 3 * (1024 / 639 : ℝ) ^ 2) +
       pB * ((1024 / 639 : ℝ) * (((24 / 5 : ℝ) - (601 / 200 : ℝ) * pC) +
          ((24 / 5 : ℝ) - (601 / 200 : ℝ) * pA)) - 3 * (1024 / 639 : ℝ) ^ 2) +
       pC * ((1024 / 639 : ℝ) * (((24 / 5 : ℝ) - (601 / 200 : ℝ) * pA) +
          ((24 / 5 : ℝ) - (601 / 200 : ℝ) * pB)) - 3 * (1024 / 639 : ℝ) ^ 2)) -
      (17808 / 10000 : ℝ) =
      (40606408747 / 17722265625 : ℝ) * (rA * rB * rC) +
      (33179927419 / 17722265625 : ℝ) * (rA * rB * lC) +
      (33179927419 / 17722265625 : ℝ) * (rA * lB * rC) +
      (4254803039 / 3544453125 : ℝ) * (rA * lB * lC) +
      (33179927419 / 17722265625 : ℝ) * (lA * rB * rC) +
      (4254803039 / 3544453125 : ℝ) * (lA * rB * lC) +
      (4254803039 / 3544453125 : ℝ) * (lA * lB * rC) +
      (195546883 / 708890625 : ℝ) * (lA * lB * lC) := by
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

private lemma multilinear_ext_band_large_pos {pA pB pC : ℝ}
    (hALo : (139 / 200 : ℝ) ≤ pA) (hAHi : pA ≤ 1)
    (hBLo : (533 / 1000 : ℝ) ≤ pB) (hBHi : pB ≤ 1)
    (hCLo : (533 / 1000 : ℝ) ≤ pC) (hCHi : pC ≤ 1) :
    (17808 / 10000 : ℝ) * (pA + pB + pC) <
      pB * pC * ((24 / 5 : ℝ) - (601 / 200 : ℝ) * pA) +
      pC * pA * ((24 / 5 : ℝ) - (601 / 200 : ℝ) * pB) +
      pA * pB * ((24 / 5 : ℝ) - (601 / 200 : ℝ) * pC) := by
  let lA : ℝ := (pA - 139 / 200) / (61 / 200)
  let rA : ℝ := (1 - pA) / (61 / 200)
  let lB : ℝ := (pB - 533 / 1000) / (467 / 1000)
  let rB : ℝ := (1 - pB) / (467 / 1000)
  let lC : ℝ := (pC - 533 / 1000) / (467 / 1000)
  let rC : ℝ := (1 - pC) / (467 / 1000)
  have hId :
      (pB * pC * ((24 / 5 : ℝ) - (601 / 200 : ℝ) * pA) +
       pC * pA * ((24 / 5 : ℝ) - (601 / 200 : ℝ) * pB) +
       pA * pB * ((24 / 5 : ℝ) - (601 / 200 : ℝ) * pC)) -
      (17808 / 10000 : ℝ) * (pA + pB + pC) =
      (155043087 / 40000000000 : ℝ) * (rA * rB * rC) +
      (14615763 / 40000000 : ℝ) * (rA * rB * lC) +
      (14615763 / 40000000 : ℝ) * (rA * lB * rC) +
      (407319 / 1000000 : ℝ) * (rA * lB * lC) +
      (48046413 / 200000000 : ℝ) * (lA * rB * rC) +
      (3005193 / 5000000 : ℝ) * (lA * rB * lC) +
      (3005193 / 5000000 : ℝ) * (lA * lB * rC) +
      (213 / 5000 : ℝ) * (lA * lB * lC) := by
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

/-- **Extended Two-Dimensional Interior Critical `diagFace` Strip Refutation (`64×` Wider)**:
Refutes `HasSubcaseTwoBPolarCertificate c` across the entire `2`-dimensional strip
`127 / 1024 ≤ eps ≤ 1 / 8`, `1 ≤ alpha * (3 - 12 * eps) ≤ 1 + 1 / 16384`. -/
theorem not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_extended_diagFace_band
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha)
    (hepsLo : (127 / 1024 : ℝ) ≤ eps) (hepsHi : eps ≤ (1 / 8 : ℝ))
    (hBandLo : 1 ≤ alpha * (3 - 12 * eps))
    (hBandHi : alpha * (3 - 12 * eps) ≤ 1 + (1 / 16384 : ℝ)) :
    ¬ HasSubcaseTwoBPolarCertificate c := by
  rintro ⟨_, _, _, PointPool, PolarPool, hCube, hChords, hPolar, hMaxDet, hBasis,
    hPairs, hBlocks⟩
  obtain ⟨uDF, huDFMem, yMin, hyMinMem, hSupDF, hDirDF, hWidDF⟩ :=
    hBlocks 0 diagFaceSourceZeroBoxIndex
  have huDFAbs : ∀ r : Fin 4, |uDF r| ≤ 1 := polar_coord_abs_le_one hChords hPolar huDFMem
  obtain ⟨huDFLo, hTotalErr⟩ := ext_diagFace_band_near_rigid_ray hc
    hepsLo hepsHi hBandLo hBandHi hCube hChords huDFAbs hyMinMem hSupDF hDirDF hWidDF
  have huDFPos : 0 < uDF 0 := by linarith only [huDFLo]
  obtain ⟨wZero, hwZeroMem, hwZeroEq⟩ := hPairs 3 0 (by decide)
  obtain ⟨wOne, hwOneMem, hwOneEq⟩ := hPairs 3 1 (by decide)
  obtain ⟨wTwo, hwTwoMem, hwTwoEq⟩ := hPairs 3 2 (by decide)
  obtain ⟨hpZLo, hpZHi, hXZLo, hXZHi, hYZLo, hYZHi, hSumZ⟩ :=
    ext_diagFace_band_hub_bounds hc hepsLo hepsHi hBandLo hBandHi hChords hPolar
      (i := 0) (pIdx := 1) (qIdx := 2) (Or.inl ⟨rfl, rfl, rfl⟩) hwZeroMem hwZeroEq
  obtain ⟨hpOLo, hpOHi, hXOLo, hXOHi, hYOLo, hYOHi, hSumO⟩ :=
    ext_diagFace_band_hub_bounds hc hepsLo hepsHi hBandLo hBandHi hChords hPolar
      (i := 1) (pIdx := 2) (qIdx := 0) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) hwOneMem hwOneEq
  obtain ⟨hpTwLo, hpTwHi, hXTwLo, hXTwHi, hYTwLo, hYTwHi, hSumTw⟩ :=
    ext_diagFace_band_hub_bounds hc hepsLo hepsHi hBandLo hBandHi hChords hPolar
      (i := 2) (pIdx := 0) (qIdx := 1) (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) hwTwoMem hwTwoEq
  obtain ⟨hDecZO, hDecOTw, hDecTwZ, hDecFour⟩ :=
    ext_diagFace_band_det_decomp (wZero := wZero) (wOne := wOne) (wTwo := wTwo) (uDF := uDF)
  obtain ⟨hIdZO, hIdOTw, hIdTwZ, hIdFour⟩ :=
    apex_ideal_det_identities (wZero := wZero) (wOne := wOne) (wTwo := wTwo) (uLead := uDF 0)
  have hDetOne : ∀ {rA rB rC rD : Fin 4 → ℝ},
      rA ∈ PolarPool → rB ∈ PolarPool → rC ∈ PolarPool → rD ∈ PolarPool →
      |(Matrix.of ![rA, rB, rC, rD]).det| ≤ 1 := fun hA hB hC hD =>
    hMaxDet _ fun idx =>
      match idx with
      | ⟨0, _⟩ => hA | ⟨1, _⟩ => hB | ⟨2, _⟩ => hC | ⟨3, _⟩ => hD
  have hTripleErr : ∀ {dFirst dSecond dThird : ℝ},
      |dFirst| ≤ 1 → |dSecond| ≤ 1 → |dThird| ≤ 1 →
      1 + (uDF 1 - uDF 0) * dFirst + (uDF 2 - uDF 0) * dSecond + uDF 3 * dThird ≤
        (17808 / 10000 : ℝ) * uDF 0 := by
    intro dFirst dSecond dThird hF hS hT
    have hA : (uDF 1 - uDF 0) * dFirst ≤ |uDF 1 - uDF 0| := by
      calc (uDF 1 - uDF 0) * dFirst ≤ |(uDF 1 - uDF 0) * dFirst| := le_abs_self _
        _ = |uDF 1 - uDF 0| * |dFirst| := abs_mul _ _
        _ ≤ |uDF 1 - uDF 0| * 1 := mul_le_mul_of_nonneg_left hF (abs_nonneg _)
        _ = |uDF 1 - uDF 0| := mul_one _
    have hB : (uDF 2 - uDF 0) * dSecond ≤ |uDF 2 - uDF 0| := by
      calc (uDF 2 - uDF 0) * dSecond ≤ |(uDF 2 - uDF 0) * dSecond| := le_abs_self _
        _ = |uDF 2 - uDF 0| * |dSecond| := abs_mul _ _
        _ ≤ |uDF 2 - uDF 0| * 1 := mul_le_mul_of_nonneg_left hS (abs_nonneg _)
        _ = |uDF 2 - uDF 0| := mul_one _
    have hC : uDF 3 * dThird ≤ |uDF 3| := by
      calc uDF 3 * dThird ≤ |uDF 3 * dThird| := le_abs_self _
        _ = |uDF 3| * |dThird| := abs_mul _ _
        _ ≤ |uDF 3| * 1 := mul_le_mul_of_nonneg_left hT (abs_nonneg _)
        _ = |uDF 3| := mul_one _
    linarith only [hA, hB, hC, hTotalErr, huDFLo]
  have hBZ := hBasis 0
  have hBO := hBasis 1
  have hBTw := hBasis 2
  have hBTh := hBasis 3
  have hDetZORatio :
      wOne 3 * (wZero 1 - wZero 0) + wZero 3 * (wOne 0 - wOne 1) ≤ (17808 / 10000 : ℝ) := by
    have hRaw := (abs_le.mp (hDetOne hwZeroMem hwOneMem huDFMem hBTw)).1
    have hErr := hTripleErr (hDetOne hwZeroMem hwOneMem hBO hBTw)
      (hDetOne hwZeroMem hwOneMem hBTw hBTw) (hDetOne hwZeroMem hwOneMem hBTh hBTw)
    have hScaled : uDF 0 * (wOne 3 * (wZero 1 - wZero 0) + wZero 3 * (wOne 0 - wOne 1)) ≤
        uDF 0 * (17808 / 10000 : ℝ) := by
      linarith only [hRaw, hDecZO, hIdZO, hErr]
    exact le_of_mul_le_mul_left hScaled huDFPos
  have hDetOTwRatio :
      wTwo 3 * (wOne 2 - wOne 1) + wOne 3 * (wTwo 1 - wTwo 2) ≤ (17808 / 10000 : ℝ) := by
    have hRaw := (abs_le.mp (hDetOne hwOneMem hwTwoMem huDFMem hBZ)).1
    have hErr := hTripleErr (hDetOne hwOneMem hwTwoMem hBO hBZ)
      (hDetOne hwOneMem hwTwoMem hBTw hBZ) (hDetOne hwOneMem hwTwoMem hBTh hBZ)
    have hScaled : uDF 0 * (wTwo 3 * (wOne 2 - wOne 1) + wOne 3 * (wTwo 1 - wTwo 2)) ≤
        uDF 0 * (17808 / 10000 : ℝ) := by
      linarith only [hRaw, hDecOTw, hIdOTw, hErr]
    exact le_of_mul_le_mul_left hScaled huDFPos
  have hDetTwZRatio :
      wZero 3 * (wTwo 0 - wTwo 2) + wTwo 3 * (wZero 2 - wZero 0) ≤ (17808 / 10000 : ℝ) := by
    have hRaw := (abs_le.mp (hDetOne hwTwoMem hwZeroMem huDFMem hBO)).1
    have hErr := hTripleErr (hDetOne hwTwoMem hwZeroMem hBO hBO)
      (hDetOne hwTwoMem hwZeroMem hBTw hBO) (hDetOne hwTwoMem hwZeroMem hBTh hBO)
    have hScaled : uDF 0 * (wZero 3 * (wTwo 0 - wTwo 2) + wTwo 3 * (wZero 2 - wZero 0)) ≤
        uDF 0 * (17808 / 10000 : ℝ) := by
      linarith only [hRaw, hDecTwZ, hIdTwZ, hErr]
    exact le_of_mul_le_mul_left hScaled huDFPos
  have hDetFourRatio :
      wZero 3 * ((wOne 2 - wOne 1) * (wTwo 0 - wTwo 2) -
          (wOne 2 - wOne 1) * (wTwo 1 - wTwo 2) + (wOne 0 - wOne 1) * (wTwo 1 - wTwo 2)) +
        wOne 3 * ((wTwo 0 - wTwo 2) * (wZero 1 - wZero 0) -
          (wTwo 0 - wTwo 2) * (wZero 2 - wZero 0) + (wTwo 1 - wTwo 2) * (wZero 2 - wZero 0)) +
        wTwo 3 * ((wZero 1 - wZero 0) * (wOne 2 - wOne 1) -
          (wZero 1 - wZero 0) * (wOne 0 - wOne 1) + (wZero 2 - wZero 0) * (wOne 0 - wOne 1)) ≤
        (17808 / 10000 : ℝ) := by
    have hRaw := (abs_le.mp (hDetOne hwZeroMem hwOneMem hwTwoMem huDFMem)).1
    have hErr := hTripleErr (hDetOne hwZeroMem hwOneMem hwTwoMem hBO)
      (hDetOne hwZeroMem hwOneMem hwTwoMem hBTw) (hDetOne hwZeroMem hwOneMem hwTwoMem hBTh)
    have hScaled : uDF 0 *
        (wZero 3 * ((wOne 2 - wOne 1) * (wTwo 0 - wTwo 2) -
            (wOne 2 - wOne 1) * (wTwo 1 - wTwo 2) + (wOne 0 - wOne 1) * (wTwo 1 - wTwo 2)) +
          wOne 3 * ((wTwo 0 - wTwo 2) * (wZero 1 - wZero 0) -
            (wTwo 0 - wTwo 2) * (wZero 2 - wZero 0) + (wTwo 1 - wTwo 2) * (wZero 2 - wZero 0)) +
          wTwo 3 * ((wZero 1 - wZero 0) * (wOne 2 - wOne 1) -
            (wZero 1 - wZero 0) * (wOne 0 - wOne 1) + (wZero 2 - wZero 0) * (wOne 0 - wOne 1))) ≤
        uDF 0 * (17808 / 10000 : ℝ) := by
      linarith only [hRaw, hDecFour, hIdFour, hErr]
    exact le_of_mul_le_mul_left hScaled huDFPos
  by_cases hAllSmall :
      wZero 3 ≤ (139 / 200 : ℝ) ∧ wOne 3 ≤ (139 / 200 : ℝ) ∧ wTwo 3 ≤ (139 / 200 : ℝ)
  · obtain ⟨hZS, hOS, hTwS⟩ := hAllSmall
    have hQZero := quad_factor_linear_sum_lb (U := 1024 / 639) (by norm_num)
      hXOHi hXTwHi hYOHi hYTwLo hYTwHi hSumO hSumTw
    have hQOne := quad_factor_linear_sum_lb (U := 1024 / 639) (by norm_num)
      hXTwHi hXZHi hYTwHi hYZLo hYZHi hSumTw hSumZ
    have hQTwo := quad_factor_linear_sum_lb (U := 1024 / 639) (by norm_num)
      hXZHi hXOHi hYZHi hYOLo hYOHi hSumZ hSumO
    have hMZero := mul_le_mul_of_nonneg_left hQZero (by linarith only [hpZLo])
    have hMOne := mul_le_mul_of_nonneg_left hQOne (by linarith only [hpOLo])
    have hMTwo := mul_le_mul_of_nonneg_left hQTwo (by linarith only [hpTwLo])
    have hGt := multilinear_ext_band_allSmall_pos hpZLo hZS hpOLo hOS hpTwLo hTwS
    linarith only [hDetFourRatio, hMZero, hMOne, hMTwo, hGt]
  · have hWeightedLe :
        wOne 3 * wTwo 3 * ((24 / 5 : ℝ) - (601 / 200 : ℝ) * wZero 3) +
        wTwo 3 * wZero 3 * ((24 / 5 : ℝ) - (601 / 200 : ℝ) * wOne 3) +
        wZero 3 * wOne 3 * ((24 / 5 : ℝ) - (601 / 200 : ℝ) * wTwo 3) ≤
          (17808 / 10000 : ℝ) * (wZero 3 + wOne 3 + wTwo 3) := by
      have hWFirst := mul_le_mul_of_nonneg_left hDetZORatio (by linarith only [hpTwLo])
      have hWSecond := mul_le_mul_of_nonneg_left hDetOTwRatio (by linarith only [hpZLo])
      have hWThird := mul_le_mul_of_nonneg_left hDetTwZRatio (by linarith only [hpOLo])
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
        (17808 / 10000 : ℝ) * (wZero 3 + wOne 3 + wTwo 3) <
          wOne 3 * wTwo 3 * ((24 / 5 : ℝ) - (601 / 200 : ℝ) * wZero 3) +
          wTwo 3 * wZero 3 * ((24 / 5 : ℝ) - (601 / 200 : ℝ) * wOne 3) +
          wZero 3 * wOne 3 * ((24 / 5 : ℝ) - (601 / 200 : ℝ) * wTwo 3) := by
      by_cases hZGe : (139 / 200 : ℝ) ≤ wZero 3
      · exact multilinear_ext_band_large_pos hZGe hpZHi hpOLo hpOHi hpTwLo hpTwHi
      · by_cases hOGe : (139 / 200 : ℝ) ≤ wOne 3
        · have hCyc := multilinear_ext_band_large_pos hOGe hpOHi hpTwLo hpTwHi hpZLo hpZHi
          linarith only [hCyc]
        · have hTwGe : (139 / 200 : ℝ) ≤ wTwo 3 := by
            by_contra hTwNot
            exact hAllSmall ⟨le_of_lt (not_le.mp hZGe), le_of_lt (not_le.mp hOGe),
              le_of_lt (not_le.mp hTwNot)⟩
          have hCyc := multilinear_ext_band_large_pos hTwGe hpTwHi hpZLo hpZHi hpOLo hpOHi
          linarith only [hCyc]
    linarith only [hWeightedLe, hWeightedGt]

/-- Unconditional `H_4 ≤ 91` across the extended `2`-dimensional interior critical `diagFace` strip
`127 / 1024 ≤ eps ≤ 1 / 8`, `1 ≤ alpha * (3 - 12 * eps) ≤ 1 + 1 / 16384`. -/
theorem coveredBySmallerHomothets_ninety_one_of_threeVsOne_extended_diagFace_band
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
    (hepsLo : (127 / 1024 : ℝ) ≤ eps) (hepsHi : eps ≤ (1 / 8 : ℝ))
    (hBandLo : 1 ≤ alpha * (3 - 12 * eps))
    (hBandHi : alpha * (3 - 12 * eps) ≤ 1 + (1 / 16384 : ℝ)) :
    CoveredBySmallerHomothets K 91 :=
  coveredBySmallerHomothets_ninety_one_of_not_symmetricGroupPolarCertificate
    hcomp hconv hint hcube hMaxDet ha hLower hcMem hc.1 hcRel hcUniq hεPos hεCone
    (fun hSym => not_hasSubcaseTwoBPolarCertificate_of_threeVsOne_extended_diagFace_band
      hc hepsLo hepsHi hBandLo hBandHi
      (hasSubcaseTwoBPolarCertificate_of_symmetricGroup hSym))


/-! ## Section 4: Off-Cone `(2, 2)` Contact Matrices, `3`-vs-`1` Upper-Curve Open Balls, and Unified Master Theorem -/

/-- Explicit off-cone `(2, 2)` two-cluster contact matrix `twoVsTwoContactMatrix u v`:
clusters `{0, 1}` and `{2, 3}` have intra-cluster retreat `1 / 2 - u`, while inter-cluster entries
are `1 / 2 - v` from `{0, 1}` to `{2, 3}` and `1 / 2 + v` from `{2, 3}` to `{0, 1}`. -/
def twoVsTwoContactMatrix (u v : ℝ) (i j : Fin 4) : ℝ :=
  if i = j then 1
  else if (i.val < 2) = (j.val < 2) then 1 / 2 - u
  else if i.val < 2 then 1 / 2 - v
  else 1 / 2 + v

theorem twoVsTwoContactMatrix_diag (u v : ℝ) (j : Fin 4) :
    twoVsTwoContactMatrix u v j j = 1 := by
  dsimp [twoVsTwoContactMatrix]; simp

/-- Explicit canonical `3`-vs-`1` contact matrix `threeVsOneContactMatrix eps alpha`. -/
def threeVsOneContactMatrix (eps alpha : ℝ) (i j : Fin 4) : ℝ :=
  if i = j then 1
  else if i ≠ 3 then 1 / 2 - eps
  else 1 / 2 + alpha * eps

theorem threeVsOneContactMatrix_diag (eps alpha : ℝ) (j : Fin 4) :
    threeVsOneContactMatrix eps alpha j j = 1 := by
  dsimp [threeVsOneContactMatrix]; simp

theorem isThreeVsOneContactMatrix_threeVsOneContactMatrix (eps alpha : ℝ) :
    IsThreeVsOneContactMatrix (threeVsOneContactMatrix eps alpha) eps alpha := by
  refine ⟨threeVsOneContactMatrix_diag eps alpha, fun i j hij hi => ?_, fun j hj => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [threeVsOneContactMatrix]
  · fin_cases j <;> simp_all [threeVsOneContactMatrix]

/-- Closed-form direction of `(Equiv.swap 1 2, diagFaceUpperThreeIndex)` on `twoVsTwoContactMatrix u v`:
`[-u / 2, -u / 2, 1 / 2 - v, -(1 / 2 + v)]`. -/
theorem twoVsTwo_permutedQuarterDir_swapOneTwo_diagFaceUpperThree (u v : ℝ) :
    permutedQuarterDir (Equiv.swap (1 : Fin 4) 2) (twoVsTwoContactMatrix u v)
        diagFaceUpperThreeIndex 0 = -u / 2 ∧
    permutedQuarterDir (Equiv.swap (1 : Fin 4) 2) (twoVsTwoContactMatrix u v)
        diagFaceUpperThreeIndex 1 = -u / 2 ∧
    permutedQuarterDir (Equiv.swap (1 : Fin 4) 2) (twoVsTwoContactMatrix u v)
        diagFaceUpperThreeIndex 2 = 1 / 2 - v ∧
    permutedQuarterDir (Equiv.swap (1 : Fin 4) 2) (twoVsTwoContactMatrix u v)
        diagFaceUpperThreeIndex 3 = -(1 / 2 + v) := by
  dsimp [permutedQuarterDir]
  simp only [coordPermLinearEquiv_symm_apply, Equiv.symm_swap]
  have hSwZ : Equiv.swap (1 : Fin 4) 2 0 = 0 := by decide
  have hSwO : Equiv.swap (1 : Fin 4) 2 1 = 2 := by decide
  have hSwTw : Equiv.swap (1 : Fin 4) 2 2 = 1 := by decide
  have hSwTh : Equiv.swap (1 : Fin 4) 2 3 = 3 := by decide
  rw [hSwZ, hSwO, hSwTw, hSwTh]
  dsimp [contactQuarterDir, permutedContactMatrix, diagFaceUpperThreeIndex,
    symmetricQuarterBox, twoVsTwoContactMatrix]
  rw [fin88ToIndex_indexToFin88]
  simp only [Fin.sum_univ_four, Fin.isValue, QBox.width, QBox.center, quarterBox,
    cyclicOffset, endPtSeg, stdBasis, hSwZ, hSwO, hSwTw, hSwTh]
  norm_num
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- Closed-form direction of `adjFaceSourceZeroBoxIndex` on `twoVsTwoContactMatrix u v`. -/
theorem twoVsTwo_contactQuarterDir_adjFaceSourceZero (u v : ℝ) :
    contactQuarterDir (twoVsTwoContactMatrix u v) adjFaceSourceZeroBoxIndex 0 =
      -(1 / 2 + u / 2 - v / 2) ∧
    contactQuarterDir (twoVsTwoContactMatrix u v) adjFaceSourceZeroBoxIndex 1 = v / 2 ∧
    contactQuarterDir (twoVsTwoContactMatrix u v) adjFaceSourceZeroBoxIndex 2 = 1 / 4 - v / 2 ∧
    contactQuarterDir (twoVsTwoContactMatrix u v) adjFaceSourceZeroBoxIndex 3 =
      1 / 2 - u / 2 - v / 2 := by
  dsimp [contactQuarterDir, adjFaceSourceZeroBoxIndex, symmetricQuarterBox, twoVsTwoContactMatrix]
  rw [fin88ToIndex_indexToFin88]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    { simp only [Fin.sum_univ_four, Fin.isValue, QBox.width, QBox.center, quarterBox,
        cyclicOffset, halfSeg, endPtSeg, stdBasis]
      norm_num
      ring }

/-- Closed-form direction of corner box `1 : Fin 88` (`[3 / 4, 1] × [0, 1 / 4]^3`) on any
`3`-vs-`1` contact matrix `c`. -/
theorem threeVsOne_contactQuarterDir_cornerOne
    {c : Fin 4 → (Fin 4 → ℝ)} {eps alpha : ℝ}
    (hc : IsThreeVsOneContactMatrix c eps alpha) :
    contactQuarterDir c 1 0 = -3 / 8 - eps / 2 + alpha * eps / 4 ∧
    contactQuarterDir c 1 1 = 3 / 8 - eps / 2 + alpha * eps / 4 ∧
    contactQuarterDir c 1 2 = 3 / 8 - eps / 2 + alpha * eps / 4 ∧
    contactQuarterDir c 1 3 = 3 / 8 - 3 * eps / 4 := by
  have hIdx : fin88ToIndex (1 : Fin 88) = .corner true false false false := by decide +kernel
  dsimp [contactQuarterDir, symmetricQuarterBox]
  rw [hIdx]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    { simp only [Fin.sum_univ_four, Fin.isValue, QBox.width, QBox.center, quarterBox,
        cornerSeg, stdBasis, hc.1 0, hc.1 1, hc.1 2, hc.1 3,
        hc.2.1 0 1 (by decide) (by decide), hc.2.1 0 2 (by decide) (by decide),
        hc.2.1 0 3 (by decide) (by decide), hc.2.1 1 0 (by decide) (by decide),
        hc.2.1 1 2 (by decide) (by decide), hc.2.1 1 3 (by decide) (by decide),
        hc.2.1 2 0 (by decide) (by decide), hc.2.1 2 1 (by decide) (by decide),
        hc.2.1 2 3 (by decide) (by decide), hc.2.2 0 (by decide), hc.2.2 1 (by decide),
        hc.2.2 2 (by decide)]
      norm_num
      ring }

/-- Covering wrapper deducing strict open-orthotope entry directly from a positive lower bound
`0 < radLb ≤ orthotopeEntryBallRadius cRef σ i m γ η`. -/
theorem coveredBySmallerHomothets_ninety_one_of_orthotope_entry_radius_lb
    {K : Set (Fin 4 → ℝ)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hcube : ∀ x ∈ K, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    (hMaxDet : ∀ w : Fin 4 → (Fin 4 → ℝ), (∀ r, w r ∈ DiffPolar K) → |(Matrix.of w).det| ≤ 1)
    {a : Fin 4 → (Fin 4 → ℝ)} (ha : ∀ k : Fin 4, a k ∈ K ∧ a k + stdBasis k ∈ K)
    (hLower : ∀ k : Fin 4, ¬ IsExceptionalFacet K (fun _ => 1) k 0)
    {c cRef : Fin 4 → (Fin 4 → ℝ)} {ε : Fin 4 → ℝ}
    {τ σ : Equiv.Perm (Fin 4)} {i : Fin 4} {m : Fin 88}
    {γ : Fin 4 → ℝ} {η radLb : ℝ}
    (hcMem : ∀ j : Fin 4, c j ∈ K)
    (hcTop : ∀ j : Fin 4, c j j = 1)
    (hcRel : ∀ j : Fin 4, ∀ k : Fin 4, k ≠ j → 0 < c j k ∧ c j k < 1)
    (hcUniq : ∀ j : Fin 4, ∀ y ∈ K, y j = 1 → y = c j)
    (hεPos : ∀ j : Fin 4, 0 < ε j)
    (hεCone : ∀ j : Fin 4, ∀ y ∈ K, ε j * ‖y - c j‖ ≤ |y j - 1|)
    (hcRefTop : ∀ j : Fin 4, cRef j j = 1)
    (hγNonneg : ∀ k : Fin 4, 0 ≤ γ k) (hγSum : (∑ k : Fin 4, γ k) = 1) (hηPos : 0 < η)
    (hRadPos : 0 < radLb)
    (hRadLb : radLb ≤ orthotopeEntryBallRadius cRef σ i m γ η)
    (hBall : ∀ j k : Fin 4, k ≠ j → |c (τ j) (τ k) - cRef j k| < radLb) :
    CoveredBySmallerHomothets K 91 := by
  have hRadStrict : 0 < orthotopeEntryBallRadius cRef σ i m γ η := lt_of_lt_of_le hRadPos hRadLb
  have hMinPos : 0 < orthotopeEntryMinSlack cRef σ i m γ η := by
    dsimp [orthotopeEntryBallRadius] at hRadStrict
    have hDenPos : 0 < 2 + η := by linarith only [hηPos]
    exact (div_pos_iff_of_pos_right hDenPos).mp hRadStrict
  have hOpenRef : ∀ r : Fin 4,
      weightedContactSum cRef γ r - γ r < cRef (σ i) r + η * permutedQuarterDir σ cRef m r ∧
      cRef (σ i) r + η * permutedQuarterDir σ cRef m r < weightedContactSum cRef γ r := by
    intro r
    have hCoordPos : 0 < orthotopeEntryCoordSlack cRef σ i m γ η r := by
      dsimp [orthotopeEntryMinSlack] at hMinPos
      fin_cases r
      · exact lt_of_lt_of_le hMinPos (le_trans (min_le_left _ _) (min_le_left _ _))
      · exact lt_of_lt_of_le hMinPos (le_trans (min_le_left _ _) (min_le_right _ _))
      · exact lt_of_lt_of_le hMinPos (le_trans (min_le_right _ _) (min_le_left _ _))
      · exact lt_of_lt_of_le hMinPos (le_trans (min_le_right _ _) (min_le_right _ _))
    dsimp [orthotopeEntryCoordSlack] at hCoordPos
    exact ⟨by linarith only [lt_of_lt_of_le hCoordPos (min_le_left _ _)],
           by linarith only [lt_of_lt_of_le hCoordPos (min_le_right _ _)]⟩
  exact coveredBySmallerHomothets_ninety_one_of_orthotope_entry_ball
    hcomp hconv hint hcube hMaxDet ha hLower hcMem hcTop hcRel hcUniq hεPos hεCone
    hcRefTop hγNonneg hγSum hηPos hOpenRef
    (fun j k hkj => lt_of_lt_of_le (hBall j k hkj) hRadLb)


theorem orthotopeEntryBallRadius_twoVsTwo_zero_twentieth_eq :
    orthotopeEntryBallRadius (twoVsTwoContactMatrix 0 (1 / 20)) (Equiv.swap (1 : Fin 4) 2) 3 diagFaceUpperThreeIndex
      (![1 / 20, 1 / 20, 17 / 20, 1 / 20] : Fin 4 → ℝ) (11 / 12 : ℝ) = (9 / 3500 : ℝ) := by
  obtain ⟨dZ, dO, dTw, dTh⟩ := twoVsTwo_permutedQuarterDir_swapOneTwo_diagFaceUpperThree 0 (1 / 20)
  dsimp [orthotopeEntryBallRadius, orthotopeEntryMinSlack, orthotopeEntryCoordSlack,
    weightedContactSum]
  rw [dZ, dO, dTw, dTh]
  have hSwTh : (Equiv.swap (1 : Fin 4) 2) 3 = 3 := by decide
  rw [hSwTh]
  simp only [Fin.sum_univ_four, Fin.isValue, twoVsTwoContactMatrix]
  norm_num

/-- Explicit `24`-ball `12`-dimensional `S_4`-orbit open `ℓ_∞`-neighborhood covering theorem
(`H_4 ≤ 91`) of radius `9 / 3500` around `twoVsTwoContactMatrix 0 (1 / 20)`. -/
theorem coveredBySmallerHomothets_ninety_one_of_twoVsTwo_zero_twentieth_ball
    {K : Set (Fin 4 → ℝ)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hcube : ∀ x ∈ K, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    (hMaxDet : ∀ w : Fin 4 → (Fin 4 → ℝ), (∀ r, w r ∈ DiffPolar K) → |(Matrix.of w).det| ≤ 1)
    {a : Fin 4 → (Fin 4 → ℝ)} (ha : ∀ k : Fin 4, a k ∈ K ∧ a k + stdBasis k ∈ K)
    (hLower : ∀ k : Fin 4, ¬ IsExceptionalFacet K (fun _ => 1) k 0)
    {c : Fin 4 → (Fin 4 → ℝ)} {ε : Fin 4 → ℝ} {τ : Equiv.Perm (Fin 4)}
    (hcMem : ∀ j : Fin 4, c j ∈ K)
    (hcTop : ∀ j : Fin 4, c j j = 1)
    (hcRel : ∀ j : Fin 4, ∀ k : Fin 4, k ≠ j → 0 < c j k ∧ c j k < 1)
    (hcUniq : ∀ j : Fin 4, ∀ y ∈ K, y j = 1 → y = c j)
    (hεPos : ∀ j : Fin 4, 0 < ε j)
    (hεCone : ∀ j : Fin 4, ∀ y ∈ K, ε j * ‖y - c j‖ ≤ |y j - 1|)
    (hBall : ∀ j k : Fin 4, k ≠ j → |c (τ j) (τ k) - (twoVsTwoContactMatrix 0 (1 / 20)) j k| < (9 / 3500 : ℝ)) :
    CoveredBySmallerHomothets K 91 :=
  coveredBySmallerHomothets_ninety_one_of_orthotope_entry_radius_lb
    hcomp hconv hint hcube hMaxDet ha hLower hcMem hcTop hcRel hcUniq hεPos hεCone
    (twoVsTwoContactMatrix_diag 0 (1 / 20))
    (γ := (![1 / 20, 1 / 20, 17 / 20, 1 / 20] : Fin 4 → ℝ)) (η := (11 / 12 : ℝ))
    (fun k => by fin_cases k <;> norm_num)
    (by simp only [Fin.sum_univ_four, Fin.isValue]; norm_num)
    (by norm_num) (by norm_num)
    (le_of_eq orthotopeEntryBallRadius_twoVsTwo_zero_twentieth_eq.symm)
    hBall

theorem orthotopeEntryBallRadius_twoVsTwo_tenth_three_twentieths_eq :
    orthotopeEntryBallRadius (twoVsTwoContactMatrix (1 / 10) (3 / 20)) (Equiv.swap (1 : Fin 4) 2) 3 diagFaceUpperThreeIndex
      (![2 / 17, 2 / 17, 11 / 17, 2 / 17] : Fin 4 → ℝ) (12 / 13 : ℝ) = (59 / 3230 : ℝ) := by
  obtain ⟨dZ, dO, dTw, dTh⟩ := twoVsTwo_permutedQuarterDir_swapOneTwo_diagFaceUpperThree (1 / 10) (3 / 20)
  dsimp [orthotopeEntryBallRadius, orthotopeEntryMinSlack, orthotopeEntryCoordSlack,
    weightedContactSum]
  rw [dZ, dO, dTw, dTh]
  have hSwTh : (Equiv.swap (1 : Fin 4) 2) 3 = 3 := by decide
  rw [hSwTh]
  simp only [Fin.sum_univ_four, Fin.isValue, twoVsTwoContactMatrix]
  norm_num

/-- Explicit `24`-ball `12`-dimensional `S_4`-orbit open `ℓ_∞`-neighborhood covering theorem
(`H_4 ≤ 91`) of radius `59 / 3230` around `twoVsTwoContactMatrix (1 / 10) (3 / 20)`. -/
theorem coveredBySmallerHomothets_ninety_one_of_twoVsTwo_tenth_three_twentieths_ball
    {K : Set (Fin 4 → ℝ)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hcube : ∀ x ∈ K, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    (hMaxDet : ∀ w : Fin 4 → (Fin 4 → ℝ), (∀ r, w r ∈ DiffPolar K) → |(Matrix.of w).det| ≤ 1)
    {a : Fin 4 → (Fin 4 → ℝ)} (ha : ∀ k : Fin 4, a k ∈ K ∧ a k + stdBasis k ∈ K)
    (hLower : ∀ k : Fin 4, ¬ IsExceptionalFacet K (fun _ => 1) k 0)
    {c : Fin 4 → (Fin 4 → ℝ)} {ε : Fin 4 → ℝ} {τ : Equiv.Perm (Fin 4)}
    (hcMem : ∀ j : Fin 4, c j ∈ K)
    (hcTop : ∀ j : Fin 4, c j j = 1)
    (hcRel : ∀ j : Fin 4, ∀ k : Fin 4, k ≠ j → 0 < c j k ∧ c j k < 1)
    (hcUniq : ∀ j : Fin 4, ∀ y ∈ K, y j = 1 → y = c j)
    (hεPos : ∀ j : Fin 4, 0 < ε j)
    (hεCone : ∀ j : Fin 4, ∀ y ∈ K, ε j * ‖y - c j‖ ≤ |y j - 1|)
    (hBall : ∀ j k : Fin 4, k ≠ j → |c (τ j) (τ k) - (twoVsTwoContactMatrix (1 / 10) (3 / 20)) j k| < (59 / 3230 : ℝ)) :
    CoveredBySmallerHomothets K 91 :=
  coveredBySmallerHomothets_ninety_one_of_orthotope_entry_radius_lb
    hcomp hconv hint hcube hMaxDet ha hLower hcMem hcTop hcRel hcUniq hεPos hεCone
    (twoVsTwoContactMatrix_diag (1 / 10) (3 / 20))
    (γ := (![2 / 17, 2 / 17, 11 / 17, 2 / 17] : Fin 4 → ℝ)) (η := (12 / 13 : ℝ))
    (fun k => by fin_cases k <;> norm_num)
    (by simp only [Fin.sum_univ_four, Fin.isValue]; norm_num)
    (by norm_num) (by norm_num)
    (le_of_eq orthotopeEntryBallRadius_twoVsTwo_tenth_three_twentieths_eq.symm)
    hBall

theorem orthotopeEntryBallRadius_twoVsTwo_fifth_quarter_eq :
    orthotopeEntryBallRadius (twoVsTwoContactMatrix (1 / 5) (1 / 4)) (Equiv.swap (1 : Fin 4) 2) 3 diagFaceUpperThreeIndex
      (![2 / 15, 2 / 15, 134 / 285, 5 / 19] : Fin 4 → ℝ) (19 / 20 : ℝ) = (13 / 590 : ℝ) := by
  obtain ⟨dZ, dO, dTw, dTh⟩ := twoVsTwo_permutedQuarterDir_swapOneTwo_diagFaceUpperThree (1 / 5) (1 / 4)
  dsimp [orthotopeEntryBallRadius, orthotopeEntryMinSlack, orthotopeEntryCoordSlack,
    weightedContactSum]
  rw [dZ, dO, dTw, dTh]
  have hSwTh : (Equiv.swap (1 : Fin 4) 2) 3 = 3 := by decide
  rw [hSwTh]
  simp only [Fin.sum_univ_four, Fin.isValue, twoVsTwoContactMatrix]
  norm_num

/-- Explicit `24`-ball `12`-dimensional `S_4`-orbit open `ℓ_∞`-neighborhood covering theorem
(`H_4 ≤ 91`) of radius `13 / 590` around `twoVsTwoContactMatrix (1 / 5) (1 / 4)`. -/
theorem coveredBySmallerHomothets_ninety_one_of_twoVsTwo_fifth_quarter_ball
    {K : Set (Fin 4 → ℝ)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hcube : ∀ x ∈ K, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    (hMaxDet : ∀ w : Fin 4 → (Fin 4 → ℝ), (∀ r, w r ∈ DiffPolar K) → |(Matrix.of w).det| ≤ 1)
    {a : Fin 4 → (Fin 4 → ℝ)} (ha : ∀ k : Fin 4, a k ∈ K ∧ a k + stdBasis k ∈ K)
    (hLower : ∀ k : Fin 4, ¬ IsExceptionalFacet K (fun _ => 1) k 0)
    {c : Fin 4 → (Fin 4 → ℝ)} {ε : Fin 4 → ℝ} {τ : Equiv.Perm (Fin 4)}
    (hcMem : ∀ j : Fin 4, c j ∈ K)
    (hcTop : ∀ j : Fin 4, c j j = 1)
    (hcRel : ∀ j : Fin 4, ∀ k : Fin 4, k ≠ j → 0 < c j k ∧ c j k < 1)
    (hcUniq : ∀ j : Fin 4, ∀ y ∈ K, y j = 1 → y = c j)
    (hεPos : ∀ j : Fin 4, 0 < ε j)
    (hεCone : ∀ j : Fin 4, ∀ y ∈ K, ε j * ‖y - c j‖ ≤ |y j - 1|)
    (hBall : ∀ j k : Fin 4, k ≠ j → |c (τ j) (τ k) - (twoVsTwoContactMatrix (1 / 5) (1 / 4)) j k| < (13 / 590 : ℝ)) :
    CoveredBySmallerHomothets K 91 :=
  coveredBySmallerHomothets_ninety_one_of_orthotope_entry_radius_lb
    hcomp hconv hint hcube hMaxDet ha hLower hcMem hcTop hcRel hcUniq hεPos hεCone
    (twoVsTwoContactMatrix_diag (1 / 5) (1 / 4))
    (γ := (![2 / 15, 2 / 15, 134 / 285, 5 / 19] : Fin 4 → ℝ)) (η := (19 / 20 : ℝ))
    (fun k => by fin_cases k <;> norm_num)
    (by simp only [Fin.sum_univ_four, Fin.isValue]; norm_num)
    (by norm_num) (by norm_num)
    (le_of_eq orthotopeEntryBallRadius_twoVsTwo_fifth_quarter_eq.symm)
    hBall

theorem orthotopeEntryBallRadius_twoVsTwo_three_tenths_quarter_eq :
    orthotopeEntryBallRadius (twoVsTwoContactMatrix (3 / 10) (1 / 4)) (Equiv.swap (1 : Fin 4) 2) 3 diagFaceUpperThreeIndex
      (![2 / 11, 2 / 11, 75 / 187, 4 / 17] : Fin 4 → ℝ) (1 : ℝ) = (59 / 2244 : ℝ) := by
  obtain ⟨dZ, dO, dTw, dTh⟩ := twoVsTwo_permutedQuarterDir_swapOneTwo_diagFaceUpperThree (3 / 10) (1 / 4)
  dsimp [orthotopeEntryBallRadius, orthotopeEntryMinSlack, orthotopeEntryCoordSlack,
    weightedContactSum]
  rw [dZ, dO, dTw, dTh]
  have hSwTh : (Equiv.swap (1 : Fin 4) 2) 3 = 3 := by decide
  rw [hSwTh]
  simp only [Fin.sum_univ_four, Fin.isValue, twoVsTwoContactMatrix]
  norm_num

/-- Explicit `24`-ball `12`-dimensional `S_4`-orbit open `ℓ_∞`-neighborhood covering theorem
(`H_4 ≤ 91`) of radius `59 / 2244` around `twoVsTwoContactMatrix (3 / 10) (1 / 4)`. -/
theorem coveredBySmallerHomothets_ninety_one_of_twoVsTwo_three_tenths_quarter_ball
    {K : Set (Fin 4 → ℝ)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hcube : ∀ x ∈ K, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    (hMaxDet : ∀ w : Fin 4 → (Fin 4 → ℝ), (∀ r, w r ∈ DiffPolar K) → |(Matrix.of w).det| ≤ 1)
    {a : Fin 4 → (Fin 4 → ℝ)} (ha : ∀ k : Fin 4, a k ∈ K ∧ a k + stdBasis k ∈ K)
    (hLower : ∀ k : Fin 4, ¬ IsExceptionalFacet K (fun _ => 1) k 0)
    {c : Fin 4 → (Fin 4 → ℝ)} {ε : Fin 4 → ℝ} {τ : Equiv.Perm (Fin 4)}
    (hcMem : ∀ j : Fin 4, c j ∈ K)
    (hcTop : ∀ j : Fin 4, c j j = 1)
    (hcRel : ∀ j : Fin 4, ∀ k : Fin 4, k ≠ j → 0 < c j k ∧ c j k < 1)
    (hcUniq : ∀ j : Fin 4, ∀ y ∈ K, y j = 1 → y = c j)
    (hεPos : ∀ j : Fin 4, 0 < ε j)
    (hεCone : ∀ j : Fin 4, ∀ y ∈ K, ε j * ‖y - c j‖ ≤ |y j - 1|)
    (hBall : ∀ j k : Fin 4, k ≠ j → |c (τ j) (τ k) - (twoVsTwoContactMatrix (3 / 10) (1 / 4)) j k| < (59 / 2244 : ℝ)) :
    CoveredBySmallerHomothets K 91 :=
  coveredBySmallerHomothets_ninety_one_of_orthotope_entry_radius_lb
    hcomp hconv hint hcube hMaxDet ha hLower hcMem hcTop hcRel hcUniq hεPos hεCone
    (twoVsTwoContactMatrix_diag (3 / 10) (1 / 4))
    (γ := (![2 / 11, 2 / 11, 75 / 187, 4 / 17] : Fin 4 → ℝ)) (η := (1 : ℝ))
    (fun k => by fin_cases k <;> norm_num)
    (by simp only [Fin.sum_univ_four, Fin.isValue]; norm_num)
    (by norm_num) (by norm_num)
    (le_of_eq orthotopeEntryBallRadius_twoVsTwo_three_tenths_quarter_eq.symm)
    hBall

theorem orthotopeEntryBallRadius_twoVsTwo_zero_three_twentieths_eq :
    orthotopeEntryBallRadius (twoVsTwoContactMatrix 0 (3 / 20)) (Equiv.refl (Fin 4)) 0 adjFaceSourceZeroBoxIndex
      (![1 / 14, 1 / 6, 3 / 19, 241 / 399] : Fin 4 → ℝ) (10 / 11 : ℝ) = (2627 / 255360 : ℝ) := by
  obtain ⟨dZ, dO, dTw, dTh⟩ := twoVsTwo_contactQuarterDir_adjFaceSourceZero 0 (3 / 20)
  have hPermEq : permutedQuarterDir (Equiv.refl (Fin 4)) (twoVsTwoContactMatrix 0 (3 / 20)) adjFaceSourceZeroBoxIndex =
      contactQuarterDir (twoVsTwoContactMatrix 0 (3 / 20)) adjFaceSourceZeroBoxIndex := rfl
  dsimp [orthotopeEntryBallRadius, orthotopeEntryMinSlack, orthotopeEntryCoordSlack,
    weightedContactSum]
  rw [hPermEq, dZ, dO, dTw, dTh]
  simp only [Fin.sum_univ_four, Fin.isValue, twoVsTwoContactMatrix]
  norm_num

/-- Explicit `24`-ball `12`-dimensional `S_4`-orbit open `ℓ_∞`-neighborhood covering theorem
(`H_4 ≤ 91`) of radius `2627 / 255360` around `twoVsTwoContactMatrix 0 (3 / 20)`. -/
theorem coveredBySmallerHomothets_ninety_one_of_twoVsTwo_zero_three_twentieths_ball
    {K : Set (Fin 4 → ℝ)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hcube : ∀ x ∈ K, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    (hMaxDet : ∀ w : Fin 4 → (Fin 4 → ℝ), (∀ r, w r ∈ DiffPolar K) → |(Matrix.of w).det| ≤ 1)
    {a : Fin 4 → (Fin 4 → ℝ)} (ha : ∀ k : Fin 4, a k ∈ K ∧ a k + stdBasis k ∈ K)
    (hLower : ∀ k : Fin 4, ¬ IsExceptionalFacet K (fun _ => 1) k 0)
    {c : Fin 4 → (Fin 4 → ℝ)} {ε : Fin 4 → ℝ} {τ : Equiv.Perm (Fin 4)}
    (hcMem : ∀ j : Fin 4, c j ∈ K)
    (hcTop : ∀ j : Fin 4, c j j = 1)
    (hcRel : ∀ j : Fin 4, ∀ k : Fin 4, k ≠ j → 0 < c j k ∧ c j k < 1)
    (hcUniq : ∀ j : Fin 4, ∀ y ∈ K, y j = 1 → y = c j)
    (hεPos : ∀ j : Fin 4, 0 < ε j)
    (hεCone : ∀ j : Fin 4, ∀ y ∈ K, ε j * ‖y - c j‖ ≤ |y j - 1|)
    (hBall : ∀ j k : Fin 4, k ≠ j → |c (τ j) (τ k) - (twoVsTwoContactMatrix 0 (3 / 20)) j k| < (2627 / 255360 : ℝ)) :
    CoveredBySmallerHomothets K 91 :=
  coveredBySmallerHomothets_ninety_one_of_orthotope_entry_radius_lb
    hcomp hconv hint hcube hMaxDet ha hLower hcMem hcTop hcRel hcUniq hεPos hεCone
    (twoVsTwoContactMatrix_diag 0 (3 / 20))
    (γ := (![1 / 14, 1 / 6, 3 / 19, 241 / 399] : Fin 4 → ℝ)) (η := (10 / 11 : ℝ))
    (fun k => by fin_cases k <;> norm_num)
    (by simp only [Fin.sum_univ_four, Fin.isValue]; norm_num)
    (by norm_num) (by norm_num)
    (le_of_eq orthotopeEntryBallRadius_twoVsTwo_zero_three_twentieths_eq.symm)
    hBall

theorem orthotopeEntryBallRadius_threeVsOne_upper_three_twenty_fifths_eq :
    orthotopeEntryBallRadius (threeVsOneContactMatrix (3 / 25) 1) (Equiv.refl (Fin 4)) 0 adjFaceSourceZeroBoxIndex
      (![2 / 883, 151 / 340, 31 / 544, 1192791 / 2401760] : Fin 4 → ℝ) (331 / 410 : ℝ) = (5570497 / 13822128800 : ℝ) := by
  obtain ⟨dZ, dO, dTw, dTh⟩ := threeVsOne_contactQuarterDir_adjFaceSourceZero
    (isThreeVsOneContactMatrix_threeVsOneContactMatrix (3 / 25) 1)
  have hPermEq : permutedQuarterDir (Equiv.refl (Fin 4)) (threeVsOneContactMatrix (3 / 25) 1) adjFaceSourceZeroBoxIndex =
      contactQuarterDir (threeVsOneContactMatrix (3 / 25) 1) adjFaceSourceZeroBoxIndex := rfl
  dsimp [orthotopeEntryBallRadius, orthotopeEntryMinSlack, orthotopeEntryCoordSlack,
    weightedContactSum]
  rw [hPermEq, dZ, dO, dTw, dTh]
  simp only [Fin.sum_univ_four, Fin.isValue, threeVsOneContactMatrix]
  norm_num

/-- Explicit `24`-ball `12`-dimensional `S_4`-orbit open `ℓ_∞`-neighborhood covering theorem
(`H_4 ≤ 91`) of radius `5570497 / 13822128800` around `threeVsOneContactMatrix (3 / 25) 1`. -/
theorem coveredBySmallerHomothets_ninety_one_of_threeVsOne_upper_three_twenty_fifths_ball
    {K : Set (Fin 4 → ℝ)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hcube : ∀ x ∈ K, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    (hMaxDet : ∀ w : Fin 4 → (Fin 4 → ℝ), (∀ r, w r ∈ DiffPolar K) → |(Matrix.of w).det| ≤ 1)
    {a : Fin 4 → (Fin 4 → ℝ)} (ha : ∀ k : Fin 4, a k ∈ K ∧ a k + stdBasis k ∈ K)
    (hLower : ∀ k : Fin 4, ¬ IsExceptionalFacet K (fun _ => 1) k 0)
    {c : Fin 4 → (Fin 4 → ℝ)} {ε : Fin 4 → ℝ} {τ : Equiv.Perm (Fin 4)}
    (hcMem : ∀ j : Fin 4, c j ∈ K)
    (hcTop : ∀ j : Fin 4, c j j = 1)
    (hcRel : ∀ j : Fin 4, ∀ k : Fin 4, k ≠ j → 0 < c j k ∧ c j k < 1)
    (hcUniq : ∀ j : Fin 4, ∀ y ∈ K, y j = 1 → y = c j)
    (hεPos : ∀ j : Fin 4, 0 < ε j)
    (hεCone : ∀ j : Fin 4, ∀ y ∈ K, ε j * ‖y - c j‖ ≤ |y j - 1|)
    (hBall : ∀ j k : Fin 4, k ≠ j → |c (τ j) (τ k) - (threeVsOneContactMatrix (3 / 25) 1) j k| < (5570497 / 13822128800 : ℝ)) :
    CoveredBySmallerHomothets K 91 :=
  coveredBySmallerHomothets_ninety_one_of_orthotope_entry_radius_lb
    hcomp hconv hint hcube hMaxDet ha hLower hcMem hcTop hcRel hcUniq hεPos hεCone
    (threeVsOneContactMatrix_diag (3 / 25) 1)
    (γ := (![2 / 883, 151 / 340, 31 / 544, 1192791 / 2401760] : Fin 4 → ℝ)) (η := (331 / 410 : ℝ))
    (fun k => by fin_cases k <;> norm_num)
    (by simp only [Fin.sum_univ_four, Fin.isValue]; norm_num)
    (by norm_num) (by norm_num)
    (le_of_eq orthotopeEntryBallRadius_threeVsOne_upper_three_twenty_fifths_eq.symm)
    hBall

theorem orthotopeEntryBallRadius_threeVsOne_upper_twenty_seven_two_hundredths_eq :
    orthotopeEntryBallRadius (threeVsOneContactMatrix (27 / 200) 1) (Equiv.refl (Fin 4)) 0 adjFaceSourceZeroBoxIndex
      (![1 / 200, 99 / 200, 3 / 83, 77 / 166] : Fin 4 → ℝ) (81 / 101 : ℝ) = (436041 / 939560000 : ℝ) := by
  obtain ⟨dZ, dO, dTw, dTh⟩ := threeVsOne_contactQuarterDir_adjFaceSourceZero
    (isThreeVsOneContactMatrix_threeVsOneContactMatrix (27 / 200) 1)
  have hPermEq : permutedQuarterDir (Equiv.refl (Fin 4)) (threeVsOneContactMatrix (27 / 200) 1) adjFaceSourceZeroBoxIndex =
      contactQuarterDir (threeVsOneContactMatrix (27 / 200) 1) adjFaceSourceZeroBoxIndex := rfl
  dsimp [orthotopeEntryBallRadius, orthotopeEntryMinSlack, orthotopeEntryCoordSlack,
    weightedContactSum]
  rw [hPermEq, dZ, dO, dTw, dTh]
  simp only [Fin.sum_univ_four, Fin.isValue, threeVsOneContactMatrix]
  norm_num

/-- Explicit `24`-ball `12`-dimensional `S_4`-orbit open `ℓ_∞`-neighborhood covering theorem
(`H_4 ≤ 91`) of radius `436041 / 939560000` around `threeVsOneContactMatrix (27 / 200) 1`. -/
theorem coveredBySmallerHomothets_ninety_one_of_threeVsOne_upper_twenty_seven_two_hundredths_ball
    {K : Set (Fin 4 → ℝ)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hcube : ∀ x ∈ K, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    (hMaxDet : ∀ w : Fin 4 → (Fin 4 → ℝ), (∀ r, w r ∈ DiffPolar K) → |(Matrix.of w).det| ≤ 1)
    {a : Fin 4 → (Fin 4 → ℝ)} (ha : ∀ k : Fin 4, a k ∈ K ∧ a k + stdBasis k ∈ K)
    (hLower : ∀ k : Fin 4, ¬ IsExceptionalFacet K (fun _ => 1) k 0)
    {c : Fin 4 → (Fin 4 → ℝ)} {ε : Fin 4 → ℝ} {τ : Equiv.Perm (Fin 4)}
    (hcMem : ∀ j : Fin 4, c j ∈ K)
    (hcTop : ∀ j : Fin 4, c j j = 1)
    (hcRel : ∀ j : Fin 4, ∀ k : Fin 4, k ≠ j → 0 < c j k ∧ c j k < 1)
    (hcUniq : ∀ j : Fin 4, ∀ y ∈ K, y j = 1 → y = c j)
    (hεPos : ∀ j : Fin 4, 0 < ε j)
    (hεCone : ∀ j : Fin 4, ∀ y ∈ K, ε j * ‖y - c j‖ ≤ |y j - 1|)
    (hBall : ∀ j k : Fin 4, k ≠ j → |c (τ j) (τ k) - (threeVsOneContactMatrix (27 / 200) 1) j k| < (436041 / 939560000 : ℝ)) :
    CoveredBySmallerHomothets K 91 :=
  coveredBySmallerHomothets_ninety_one_of_orthotope_entry_radius_lb
    hcomp hconv hint hcube hMaxDet ha hLower hcMem hcTop hcRel hcUniq hεPos hεCone
    (threeVsOneContactMatrix_diag (27 / 200) 1)
    (γ := (![1 / 200, 99 / 200, 3 / 83, 77 / 166] : Fin 4 → ℝ)) (η := (81 / 101 : ℝ))
    (fun k => by fin_cases k <;> norm_num)
    (by simp only [Fin.sum_univ_four, Fin.isValue]; norm_num)
    (by norm_num) (by norm_num)
    (le_of_eq orthotopeEntryBallRadius_threeVsOne_upper_twenty_seven_two_hundredths_eq.symm)
    hBall

theorem orthotopeEntryBallRadius_threeVsOne_upper_eighty_three_five_hundredths_eq :
    orthotopeEntryBallRadius (threeVsOneContactMatrix (83 / 500) 1) (Equiv.refl (Fin 4)) 0 1
      (![1 / 20, 1 / 20, 1 / 20, 17 / 20] : Fin 4 → ℝ) (8 / 9 : ℝ) = (343 / 52000 : ℝ) := by
  obtain ⟨dZ, dO, dTw, dTh⟩ := threeVsOne_contactQuarterDir_cornerOne
    (isThreeVsOneContactMatrix_threeVsOneContactMatrix (83 / 500) 1)
  have hPermEq : permutedQuarterDir (Equiv.refl (Fin 4)) (threeVsOneContactMatrix (83 / 500) 1) 1 =
      contactQuarterDir (threeVsOneContactMatrix (83 / 500) 1) 1 := rfl
  dsimp [orthotopeEntryBallRadius, orthotopeEntryMinSlack, orthotopeEntryCoordSlack,
    weightedContactSum]
  rw [hPermEq, dZ, dO, dTw, dTh]
  simp only [Fin.sum_univ_four, Fin.isValue, threeVsOneContactMatrix]
  norm_num

/-- Explicit `24`-ball `12`-dimensional `S_4`-orbit open `ℓ_∞`-neighborhood covering theorem
(`H_4 ≤ 91`) of radius `343 / 52000` around `threeVsOneContactMatrix (83 / 500) 1`. -/
theorem coveredBySmallerHomothets_ninety_one_of_threeVsOne_upper_eighty_three_five_hundredths_ball
    {K : Set (Fin 4 → ℝ)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hcube : ∀ x ∈ K, ∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ 1)
    (hMaxDet : ∀ w : Fin 4 → (Fin 4 → ℝ), (∀ r, w r ∈ DiffPolar K) → |(Matrix.of w).det| ≤ 1)
    {a : Fin 4 → (Fin 4 → ℝ)} (ha : ∀ k : Fin 4, a k ∈ K ∧ a k + stdBasis k ∈ K)
    (hLower : ∀ k : Fin 4, ¬ IsExceptionalFacet K (fun _ => 1) k 0)
    {c : Fin 4 → (Fin 4 → ℝ)} {ε : Fin 4 → ℝ} {τ : Equiv.Perm (Fin 4)}
    (hcMem : ∀ j : Fin 4, c j ∈ K)
    (hcTop : ∀ j : Fin 4, c j j = 1)
    (hcRel : ∀ j : Fin 4, ∀ k : Fin 4, k ≠ j → 0 < c j k ∧ c j k < 1)
    (hcUniq : ∀ j : Fin 4, ∀ y ∈ K, y j = 1 → y = c j)
    (hεPos : ∀ j : Fin 4, 0 < ε j)
    (hεCone : ∀ j : Fin 4, ∀ y ∈ K, ε j * ‖y - c j‖ ≤ |y j - 1|)
    (hBall : ∀ j k : Fin 4, k ≠ j → |c (τ j) (τ k) - (threeVsOneContactMatrix (83 / 500) 1) j k| < (343 / 52000 : ℝ)) :
    CoveredBySmallerHomothets K 91 :=
  coveredBySmallerHomothets_ninety_one_of_orthotope_entry_radius_lb
    hcomp hconv hint hcube hMaxDet ha hLower hcMem hcTop hcRel hcUniq hεPos hεCone
    (threeVsOneContactMatrix_diag (83 / 500) 1)
    (γ := (![1 / 20, 1 / 20, 1 / 20, 17 / 20] : Fin 4 → ℝ)) (η := (8 / 9 : ℝ))
    (fun k => by fin_cases k <;> norm_num)
    (by simp only [Fin.sum_univ_four, Fin.isValue]; norm_num)
    (by norm_num) (by norm_num)
    (le_of_eq orthotopeEntryBallRadius_threeVsOne_upper_eighty_three_five_hundredths_eq.symm)
    hBall


/-- **Unified Hub-Support Nine-Tier `3`-vs-`1` Staircase & Extended Critical-Strip Master Theorem**:
Establishes `CoveredBySmallerHomothets K 91` across all nine expanded staircase tiers
(`0 < eps ≤ 1 / 42` across all `alpha ∈ [0, 1]`, `1 / 36` on `[7 / 12, 1]`, `1 / 31` on
`[2 / 3, 1]`, `1 / 29` on `[3 / 4, 1]`, `1 / 22` on `[7 / 8, 1]`, `1 / 19` on `[15 / 16, 1]`,
`1 / 18` on `[31 / 32, 1]`, `1 / 16` on `[63 / 64, 1]`, `1 / 15` on `[127 / 128, 1]`), the
extended `2`-dimensional interior critical `diagFace` strip `127 / 1024 ≤ eps ≤ 1 / 8` with
`1 ≤ alpha * (3 - 12 * eps) ≤ 1 + 1 / 16384`, the universal near-eighth band
`(1 / 8 - 1 / 2147483648, 1 / 8] × [0, 1]`, and the full exterior `eps ≥ 1 / 8`,
`alpha * (3 - 12 * eps) < 1`, and `1 < 6 * eps + 4 * alpha * eps * (1 - 2 * eps)`. -/
theorem coveredBySmallerHomothets_ninety_one_of_threeVsOne_hubSupport_master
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
      eps ≤ (1 / 42 : ℝ) ∨
      (eps ≤ (1 / 36 : ℝ) ∧ (7 / 12 : ℝ) ≤ alpha) ∨
      (eps ≤ (1 / 31 : ℝ) ∧ (2 / 3 : ℝ) ≤ alpha) ∨
      (eps ≤ (1 / 29 : ℝ) ∧ (3 / 4 : ℝ) ≤ alpha) ∨
      (eps ≤ (1 / 22 : ℝ) ∧ (7 / 8 : ℝ) ≤ alpha) ∨
      (eps ≤ (1 / 19 : ℝ) ∧ (15 / 16 : ℝ) ≤ alpha) ∨
      (eps ≤ (1 / 18 : ℝ) ∧ (31 / 32 : ℝ) ≤ alpha) ∨
      (eps ≤ (1 / 16 : ℝ) ∧ (63 / 64 : ℝ) ≤ alpha) ∨
      (eps ≤ (1 / 15 : ℝ) ∧ (127 / 128 : ℝ) ≤ alpha) ∨
      ((127 / 1024 : ℝ) ≤ eps ∧ eps ≤ (1 / 8 : ℝ) ∧
        1 ≤ alpha * (3 - 12 * eps) ∧ alpha * (3 - 12 * eps) ≤ 1 + (1 / 16384 : ℝ)) ∨
      ((1 / 8 : ℝ) - (1 / 2147483648 : ℝ) < eps ∧ eps ≤ (1 / 8 : ℝ)) ∨
      (1 / 8 : ℝ) ≤ eps ∨
      alpha * (3 - 12 * eps) < 1 ∨
      1 < 6 * eps + 4 * alpha * eps * (1 - 2 * eps)) :
    CoveredBySmallerHomothets K 91 := by
  rcases hRegime with hFT | ⟨hTSx, hA⟩ | ⟨hTO, hA⟩ | ⟨hTN, hA⟩ | ⟨hTTw, hA⟩ | ⟨hNT, hA⟩ |
      ⟨hET, hA⟩ | ⟨hSX, hA⟩ | ⟨hFTn, hA⟩ | ⟨hBLo, hBHi, hCLo, hCHi⟩ | ⟨hNLo, hNHi⟩ |
      hGeEighth | hDF | hAF
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_le_forty_second
      hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc
      hepsPos hFT halphaLo halphaHi
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_seven_twelfths_thirty_sixth
      hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc
      hepsPos hTSx hA halphaHi
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_upper_third_thirty_first
      hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc
      hepsPos hTO hA halphaHi
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_three_quarters_twenty_ninth
      hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc
      hepsPos hTN hA halphaHi
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_high_alpha_twenty_second
      hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc
      hepsPos hTTw hA halphaHi
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_top_alpha_nineteenth
      hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc
      hepsPos hNT hA halphaHi
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_near_top_eighteenth
      hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc
      hepsPos hET hA halphaHi
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_very_high_alpha_sixteenth
      hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc
      hepsPos hSX hA halphaHi
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_extreme_alpha_fifteenth
      hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc
      hepsPos hFTn hA halphaHi
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_extended_diagFace_band
      hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc
      hBLo hBHi hCLo hCHi
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_near_eighth_band
      hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc
      hNLo hNHi halphaLo halphaHi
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
