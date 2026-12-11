import TruthMines.HadwigerCoveringFourDim.ThreeVsOneSubTwelfthAndTwoTwentyFirstsMaster
import TruthMines.HadwigerCoveringFourDim.ThreeVsOneFortySecondToThirtySixthCurvedClosure
import TruthMines.HadwigerCoveringFourDim.ThreeVsOneThirtySixthToThirtiethCurvedClosure
import TruthMines.HadwigerCoveringFourDim.ThreeVsOneThirtiethToThreeEightiethsCurvedClosure
import TruthMines.HadwigerCoveringFourDim.ThreeVsOneThreeEightiethsToTwentyFourthCurvedClosure
import TruthMines.HadwigerCoveringFourDim.ThreeVsOneTwentyFourthToTwentyFirstCurvedClosure
import TruthMines.HadwigerCoveringFourDim.ThreeVsOneTwentyFirstToEighteenthCurvedClosure
import TruthMines.HadwigerCoveringFourDim.ThreeVsOneEighteenthToSixteenthCurvedClosure
import TruthMines.HadwigerCoveringFourDim.ThreeVsOneSixteenthToFourteenthCurvedClosure
import TruthMines.HadwigerCoveringFourDim.ThreeVsOneFourteenthToTwelfthCurvedClosure
import TruthMines.HadwigerCoveringFourDim.ThreeVsOneTwelfthToEleventhCurvedClosure

/-!
# Unconditional `0 < eps ≤ 1 / 11` Covering Theorems and Expanded `3`-vs-`1` Master Theorem

Combines all ten `6`-blocker `S_3`-reduced SBB-OBBT curved-window closures across
`[1 / 42, 1 / 11]` with the Wave-1/Wave-2 upper `alpha` bands, the `(0, 1 / 42] × [0, 1]` base
tier, and the exterior `diagFace` / analytic `4`-vs-`1` strips to establish **unconditional**
`91`-homothet covering across **all** `0 < eps ≤ 1 / 12` and **all** `0 < eps ≤ 1 / 11` for every
`0 ≤ alpha ≤ 1`.
-/

set_option autoImplicit false

namespace TruthMines.HadwigerCoveringFourDim

noncomputable section

/-- **Unconditional `0 < eps ≤ 1 / 12` Covering Theorem (`3`-vs-`1` Regime)**:
Covers **all** `0 ≤ alpha ≤ 1` and `0 < eps ≤ 1 / 12` with `91` smaller homothets, eliminating
every `alpha` side condition below `eps ≤ 1 / 12`. -/
theorem coveredBySmallerHomothets_ninety_one_of_threeVsOne_le_twelfth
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
    (hepsPos : 0 < eps) (hepsHi : eps ≤ (1 / 12 : ℝ))
    (halphaLo : 0 ≤ alpha) (halphaHi : alpha ≤ 1) :
    CoveredBySmallerHomothets K 91 := by
  have hepsLtHalf : eps < (1 / 2 : ℝ) := lt_of_le_of_lt hepsHi (by norm_num)
  by_cases hDF : alpha * (3 - 12 * eps) < 1
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_outside_window hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc hepsPos hepsLtHalf halphaLo halphaHi (Or.inr (Or.inr (Or.inl hDF)))
  by_cases hAF : 1 < 6 * eps + 4 * alpha * eps * (1 - 2 * eps)
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_outside_window hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc hepsPos hepsLtHalf halphaLo halphaHi (Or.inr (Or.inr (Or.inr (Or.inl hAF))))
  by_cases hBaseTier : eps ≤ (1 / 42 : ℝ)
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_le_forty_second hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc hepsPos hBaseTier halphaLo halphaHi
  have hCur : (1 / 42 : ℝ) ≤ eps := le_of_not_ge hBaseTier
  by_cases hEAlpha : eps ≤ (1 / 36 : ℝ)
  · by_cases hAAlpha : (1 / 2 : ℝ) ≤ alpha
    · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_half_eighteenth hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc hepsPos (le_trans hEAlpha (by norm_num)) hAAlpha halphaHi
    · have haLoAlpha : (7 / 19 : ℝ) ≤ alpha := by
        have hPosL : (0 : ℝ) < 19 := by norm_num
        rw [div_le_iff₀ hPosL]; nlinarith
      exact coveredBySmallerHomothets_ninety_one_of_not_symmetricGroupPolarCertificate
        hcomp hconv hint hcube hMaxDet ha hLower hcMem hc.1 hcRel hcUniq hεPos hεCone
        (not_hasSymmetricGroupPolarCertificate_of_threeVsOne_forty_second_to_thirty_sixth_curved hc hCur hEAlpha haLoAlpha (by linarith) hDF hAF)
  replace hCur : (1 / 36 : ℝ) ≤ eps := le_of_not_ge hEAlpha
  by_cases hEBeta : eps ≤ (1 / 30 : ℝ)
  · by_cases hABeta : (1 / 2 : ℝ) ≤ alpha
    · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_half_eighteenth hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc hepsPos (le_trans hEBeta (by norm_num)) hABeta halphaHi
    · have haLoBeta : (3 / 8 : ℝ) ≤ alpha := by
        have hPosL : (0 : ℝ) < 8 := by norm_num
        rw [div_le_iff₀ hPosL]; nlinarith
      exact coveredBySmallerHomothets_ninety_one_of_not_symmetricGroupPolarCertificate
        hcomp hconv hint hcube hMaxDet ha hLower hcMem hc.1 hcRel hcUniq hεPos hεCone
        (not_hasSymmetricGroupPolarCertificate_of_threeVsOne_thirty_sixth_to_thirtieth_curved hc hCur hEBeta haLoBeta (by linarith) hDF hAF)
  replace hCur : (1 / 30 : ℝ) ≤ eps := le_of_not_ge hEBeta
  by_cases hEGamma : eps ≤ (3 / 80 : ℝ)
  · by_cases hAGamma : (1 / 2 : ℝ) ≤ alpha
    · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_half_eighteenth hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc hepsPos (le_trans hEGamma (by norm_num)) hAGamma halphaHi
    · have haLoGamma : (5 / 13 : ℝ) ≤ alpha := by
        have hPosL : (0 : ℝ) < 13 := by norm_num
        rw [div_le_iff₀ hPosL]; nlinarith
      exact coveredBySmallerHomothets_ninety_one_of_not_symmetricGroupPolarCertificate
        hcomp hconv hint hcube hMaxDet ha hLower hcMem hc.1 hcRel hcUniq hεPos hεCone
        (not_hasSymmetricGroupPolarCertificate_of_threeVsOne_thirtieth_to_three_eightieths_curved hc hCur hEGamma haLoGamma (by linarith) hDF hAF)
  replace hCur : (3 / 80 : ℝ) ≤ eps := le_of_not_ge hEGamma
  by_cases hEDelta : eps ≤ (1 / 24 : ℝ)
  · by_cases hADelta : (1 / 2 : ℝ) ≤ alpha
    · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_half_eighteenth hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc hepsPos (le_trans hEDelta (by norm_num)) hADelta halphaHi
    · have haLoDelta : (20 / 51 : ℝ) ≤ alpha := by
        have hPosL : (0 : ℝ) < 51 := by norm_num
        rw [div_le_iff₀ hPosL]; nlinarith
      exact coveredBySmallerHomothets_ninety_one_of_not_symmetricGroupPolarCertificate
        hcomp hconv hint hcube hMaxDet ha hLower hcMem hc.1 hcRel hcUniq hεPos hεCone
        (not_hasSymmetricGroupPolarCertificate_of_threeVsOne_three_eightieths_to_twenty_fourth_curved hc hCur hEDelta haLoDelta (by linarith) hDF hAF)
  replace hCur : (1 / 24 : ℝ) ≤ eps := le_of_not_ge hEDelta
  by_cases hEEpsilon : eps ≤ (1 / 21 : ℝ)
  · by_cases hAEpsilon : (1 / 2 : ℝ) ≤ alpha
    · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_half_eighteenth hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc hepsPos (le_trans hEEpsilon (by norm_num)) hAEpsilon halphaHi
    · have haLoEpsilon : (2 / 5 : ℝ) ≤ alpha := by
        have hPosL : (0 : ℝ) < 5 := by norm_num
        rw [div_le_iff₀ hPosL]; nlinarith
      exact coveredBySmallerHomothets_ninety_one_of_not_symmetricGroupPolarCertificate
        hcomp hconv hint hcube hMaxDet ha hLower hcMem hc.1 hcRel hcUniq hεPos hεCone
        (not_hasSymmetricGroupPolarCertificate_of_threeVsOne_twenty_fourth_to_twenty_first_curved hc hCur hEEpsilon haLoEpsilon (by linarith) hDF hAF)
  replace hCur : (1 / 21 : ℝ) ≤ eps := le_of_not_ge hEEpsilon
  by_cases hEZeta : eps ≤ (1 / 18 : ℝ)
  · by_cases hAZeta : (1 / 2 : ℝ) ≤ alpha
    · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_half_eighteenth hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc hepsPos hEZeta hAZeta halphaHi
    · have haLoZeta : (7 / 17 : ℝ) ≤ alpha := by
        have hPosL : (0 : ℝ) < 17 := by norm_num
        rw [div_le_iff₀ hPosL]; nlinarith
      exact coveredBySmallerHomothets_ninety_one_of_not_symmetricGroupPolarCertificate
        hcomp hconv hint hcube hMaxDet ha hLower hcMem hc.1 hcRel hcUniq hεPos hεCone
        (not_hasSymmetricGroupPolarCertificate_of_threeVsOne_twenty_first_to_eighteenth_curved hc hCur hEZeta haLoZeta (by linarith) hDF hAF)
  replace hCur : (1 / 18 : ℝ) ≤ eps := le_of_not_ge hEZeta
  by_cases hEEta : eps ≤ (1 / 16 : ℝ)
  · by_cases hAEta : (11 / 20 : ℝ) ≤ alpha
    · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_eleven_twentieths_fourteenth hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc hepsPos (le_trans hEEta (by norm_num)) hAEta halphaHi
    · have haLoEta : (3 / 7 : ℝ) ≤ alpha := by
        have hPosL : (0 : ℝ) < 7 := by norm_num
        rw [div_le_iff₀ hPosL]; nlinarith
      exact coveredBySmallerHomothets_ninety_one_of_not_symmetricGroupPolarCertificate
        hcomp hconv hint hcube hMaxDet ha hLower hcMem hc.1 hcRel hcUniq hεPos hεCone
        (not_hasSymmetricGroupPolarCertificate_of_threeVsOne_eighteenth_to_sixteenth_curved hc hCur hEEta haLoEta (by linarith) hDF hAF)
  replace hCur : (1 / 16 : ℝ) ≤ eps := le_of_not_ge hEEta
  by_cases hETheta : eps ≤ (1 / 14 : ℝ)
  · by_cases hATheta : (11 / 20 : ℝ) ≤ alpha
    · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_eleven_twentieths_fourteenth hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc hepsPos hETheta hATheta halphaHi
    · have haLoTheta : (4 / 9 : ℝ) ≤ alpha := by
        have hPosL : (0 : ℝ) < 9 := by norm_num
        rw [div_le_iff₀ hPosL]; nlinarith
      exact coveredBySmallerHomothets_ninety_one_of_not_symmetricGroupPolarCertificate
        hcomp hconv hint hcube hMaxDet ha hLower hcMem hc.1 hcRel hcUniq hεPos hεCone
        (not_hasSymmetricGroupPolarCertificate_of_threeVsOne_sixteenth_to_fourteenth_curved hc hCur hETheta haLoTheta (by linarith) hDF hAF)
  replace hCur : (1 / 14 : ℝ) ≤ eps := le_of_not_ge hETheta
  by_cases hAIota : (29 / 50 : ℝ) ≤ alpha
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_twenty_nine_fiftieths_twelfth hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc hepsPos hepsHi hAIota halphaHi
  · have haLoIota : (7 / 15 : ℝ) ≤ alpha := by
      have hPosL : (0 : ℝ) < 15 := by norm_num
      rw [div_le_iff₀ hPosL]; nlinarith
    exact coveredBySmallerHomothets_ninety_one_of_not_symmetricGroupPolarCertificate
      hcomp hconv hint hcube hMaxDet ha hLower hcMem hc.1 hcRel hcUniq hεPos hεCone
      (not_hasSymmetricGroupPolarCertificate_of_threeVsOne_fourteenth_to_twelfth_curved hc hCur hepsHi haLoIota (by linarith) hDF hAF)

/-- **Unconditional `0 < eps ≤ 1 / 11` Covering Theorem (`3`-vs-`1` Regime)**:
Covers **all** `0 ≤ alpha ≤ 1` and `0 < eps ≤ 1 / 11` with `91` smaller homothets, closing the
entire sub-eleventh `3`-vs-`1` regime without any `alpha` restriction. -/
theorem coveredBySmallerHomothets_ninety_one_of_threeVsOne_le_eleventh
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
    (hepsPos : 0 < eps) (hepsHi : eps ≤ (1 / 11 : ℝ))
    (halphaLo : 0 ≤ alpha) (halphaHi : alpha ≤ 1) :
    CoveredBySmallerHomothets K 91 := by
  have hepsLtHalf : eps < (1 / 2 : ℝ) := lt_of_le_of_lt hepsHi (by norm_num)
  by_cases hTw : eps ≤ (1 / 12 : ℝ)
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_le_twelfth
      hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc
      hepsPos hTw halphaLo halphaHi
  by_cases hDF : alpha * (3 - 12 * eps) < 1
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_outside_window
      hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc
      hepsPos hepsLtHalf halphaLo halphaHi (Or.inr (Or.inr (Or.inl hDF)))
  by_cases hAF : 1 < 6 * eps + 4 * alpha * eps * (1 - 2 * eps)
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_outside_window
      hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc
      hepsPos hepsLtHalf halphaLo halphaHi (Or.inr (Or.inr (Or.inr (Or.inl hAF))))
  by_cases hUp : (2 / 3 : ℝ) ≤ alpha
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_upper_third_eleventh
      hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc
      hepsPos hepsHi hUp halphaHi
  have hGeTw : (1 / 12 : ℝ) ≤ eps := le_of_not_ge hTw
  have haLoHalf : (1 / 2 : ℝ) ≤ alpha := by nlinarith
  exact coveredBySmallerHomothets_ninety_one_of_not_symmetricGroupPolarCertificate
    hcomp hconv hint hcube hMaxDet ha hLower hcMem hc.1 hcRel hcUniq hεPos hεCone
    (not_hasSymmetricGroupPolarCertificate_of_threeVsOne_twelfth_to_eleventh_curved hc hGeTw hepsHi haLoHalf (le_of_not_ge hUp) hDF hAF)

/-- **Unconditional Sub-Eleventh `3`-vs-`1` Master Theorem**:
Collapses all sub-eleventh clauses into a single unconditional `eps ≤ 1 / 11` bound while retaining
`(0, 2 / 21] × [4 / 5, 1]`, the extended `diagFace` strip, the universal near-eighth band, and the
exterior covering regimes. -/
theorem coveredBySmallerHomothets_ninety_one_of_threeVsOne_subEleventh_master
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
      eps ≤ (1 / 11 : ℝ) ∨
      (eps ≤ (2 / 21 : ℝ) ∧ (4 / 5 : ℝ) ≤ alpha) ∨
      ((127 / 1024 : ℝ) ≤ eps ∧ eps ≤ (1 / 8 : ℝ) ∧
        1 ≤ alpha * (3 - 12 * eps) ∧ alpha * (3 - 12 * eps) ≤ 1 + (1 / 16384 : ℝ)) ∨
      ((1 / 8 : ℝ) - (1 / 2147483648 : ℝ) < eps ∧ eps ≤ (1 / 8 : ℝ)) ∨
      (1 / 8 : ℝ) ≤ eps ∨
      alpha * (3 - 12 * eps) < 1 ∨
      1 < 6 * eps + 4 * alpha * eps * (1 - 2 * eps)) :
    CoveredBySmallerHomothets K 91 := by
  rcases hRegime with hEl | ⟨hTt, hA⟩ | ⟨hBLo, hBHi, hCLo, hCHi⟩ | ⟨hNLo, hNHi⟩ | hGeEighth | hDF | hAF
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_le_eleventh
      hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc
      hepsPos hEl halphaLo halphaHi
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_four_fifths_two_twenty_firsts
      hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc
      hepsPos hTt hA halphaHi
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
