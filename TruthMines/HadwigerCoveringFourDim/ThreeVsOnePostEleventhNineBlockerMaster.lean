import TruthMines.HadwigerCoveringFourDim.ThreeVsOneSubEleventhUnconditionalMaster
import TruthMines.HadwigerCoveringFourDim.ThreeVsOneEleventhToTenthAlphaTwoThirdsToFourFifthsCurvedClosure
import TruthMines.HadwigerCoveringFourDim.ThreeVsOneEleventhToTwentyOneTwoHundredTwentiethsAlphaElevenTwentyFirstsToTwoThirdsCurvedClosure
import TruthMines.HadwigerCoveringFourDim.ThreeVsOneTwentyOneTwoHundredTwentiethsToTenthAlphaFiftyFiveOneHundredSecondsToTwoThirdsCurvedClosure

/-!
# Post-Eleventh Nine-Blocker `3`-vs-`1` Covering Theorems

Combines the `9`-vector (`W + DG3_all3 + ED_all3`) depth-eleven `S_3`-reduced SBB-OBBT DAG
closures above `eps = 1 / 11` with `coveredBySmallerHomothets_ninety_one_of_threeVsOne_le_eleventh`
and the exterior `diagFace` / analytic `4`-vs-`1` strips.
-/

set_option autoImplicit false

namespace TruthMines.HadwigerCoveringFourDim

noncomputable section

/-- **Uniform `(0, 1 / 10] × [0, 2 / 3]` Covering Theorem (`3`-vs-`1` Regime)**:
Covers all `0 < eps ≤ 1 / 10` and `0 ≤ alpha ≤ 2 / 3` with `91` smaller homothets. -/
theorem coveredBySmallerHomothets_ninety_one_of_threeVsOne_le_tenth_le_two_thirds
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
    (hepsPos : 0 < eps) (hepsHi : eps ≤ (1 / 10 : ℝ))
    (halphaLo : 0 ≤ alpha) (halphaHi : alpha ≤ (2 / 3 : ℝ)) :
    CoveredBySmallerHomothets K 91 := by
  have hepsLtHalf : eps < (1 / 2 : ℝ) := lt_of_le_of_lt hepsHi (by norm_num)
  by_cases hEl : eps ≤ (1 / 11 : ℝ)
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_le_eleventh hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc hepsPos hEl halphaLo (le_trans halphaHi (by norm_num))
  by_cases hDF : alpha * (3 - 12 * eps) < 1
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_outside_window hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc hepsPos hepsLtHalf halphaLo (le_trans halphaHi (by norm_num)) (Or.inr (Or.inr (Or.inl hDF)))
  by_cases hAF : 1 < 6 * eps + 4 * alpha * eps * (1 - 2 * eps)
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_outside_window hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc hepsPos hepsLtHalf halphaLo (le_trans halphaHi (by norm_num)) (Or.inr (Or.inr (Or.inr (Or.inl hAF))))
  have hCur : (1 / 11 : ℝ) ≤ eps := le_of_not_ge hEl
  by_cases hEAlpha : eps ≤ (21 / 220 : ℝ)
  · have haLoAlpha : (11 / 21 : ℝ) ≤ alpha := by
      have hPosL : (0 : ℝ) < 21 := by norm_num
      rw [div_le_iff₀ hPosL]; nlinarith
    exact coveredBySmallerHomothets_ninety_one_of_not_symmetricGroupPolarCertificate
      hcomp hconv hint hcube hMaxDet ha hLower hcMem hc.1 hcRel hcUniq hεPos hεCone
      (not_hasSymmetricGroupPolarCertificate_of_threeVsOne_eleventh_to_twenty_one_two_hundred_twentieths_alpha_eleven_twenty_firsts_to_two_thirds_curved hc hCur hEAlpha haLoAlpha (le_trans halphaHi (by norm_num)) hDF hAF)
  have hCur : (21 / 220 : ℝ) ≤ eps := le_of_not_ge hEAlpha
  have haLoBeta : (55 / 102 : ℝ) ≤ alpha := by
    have hPosL : (0 : ℝ) < 102 := by norm_num
    rw [div_le_iff₀ hPosL]; nlinarith
  exact coveredBySmallerHomothets_ninety_one_of_not_symmetricGroupPolarCertificate
    hcomp hconv hint hcube hMaxDet ha hLower hcMem hc.1 hcRel hcUniq hεPos hεCone
    (not_hasSymmetricGroupPolarCertificate_of_threeVsOne_twenty_one_two_hundred_twentieths_to_tenth_alpha_fifty_five_one_hundred_seconds_to_two_thirds_curved hc hCur hepsHi haLoBeta (le_trans halphaHi (by norm_num)) hDF hAF)

/-- **Uniform `(0, 1 / 10] × [0, 4 / 5]` Covering Theorem (`3`-vs-`1` Regime)**:
Covers all `0 < eps ≤ 1 / 10` and `0 ≤ alpha ≤ 4 / 5` with `91` smaller homothets via the
`9`-vector `S_3`-reduced SBB-OBBT DAG closures. -/
theorem coveredBySmallerHomothets_ninety_one_of_threeVsOne_le_tenth_le_four_fifths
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
    (hepsPos : 0 < eps) (hepsHi : eps ≤ (1 / 10 : ℝ))
    (halphaLo : 0 ≤ alpha) (halphaHi : alpha ≤ (4 / 5 : ℝ)) :
    CoveredBySmallerHomothets K 91 := by
  by_cases hLow : alpha ≤ (2 / 3 : ℝ)
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_le_tenth_le_two_thirds hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc hepsPos hepsHi halphaLo hLow
  by_cases hEl : eps ≤ (1 / 11 : ℝ)
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_le_eleventh hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc hepsPos hEl halphaLo (le_trans halphaHi (by norm_num))
  have hepsLtHalf : eps < (1 / 2 : ℝ) := lt_of_le_of_lt hepsHi (by norm_num)
  by_cases hDF : alpha * (3 - 12 * eps) < 1
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_outside_window hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc hepsPos hepsLtHalf halphaLo (le_trans halphaHi (by norm_num)) (Or.inr (Or.inr (Or.inl hDF)))
  by_cases hAF : 1 < 6 * eps + 4 * alpha * eps * (1 - 2 * eps)
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_outside_window hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc hepsPos hepsLtHalf halphaLo (le_trans halphaHi (by norm_num)) (Or.inr (Or.inr (Or.inr (Or.inl hAF))))
  have hCur : (1 / 11 : ℝ) ≤ eps := le_of_not_ge hEl
  have haGeTwoThirds : (2 / 3 : ℝ) ≤ alpha := le_of_not_ge hLow
  exact coveredBySmallerHomothets_ninety_one_of_not_symmetricGroupPolarCertificate hcomp hconv hint hcube hMaxDet ha hLower hcMem hc.1 hcRel hcUniq hεPos hεCone (not_hasSymmetricGroupPolarCertificate_of_threeVsOne_eleventh_to_tenth_alpha_two_thirds_to_four_fifths_curved hc hCur hepsHi (le_trans (by norm_num) haGeTwoThirds) (le_trans halphaHi (by norm_num)) hDF hAF)

/-- **Unconditional `0 < eps ≤ 2 / 21` Covering Theorem (`3`-vs-`1` Regime)**:
Covers **all** `0 ≤ alpha ≤ 1` and `0 < eps ≤ 2 / 21` with `91` smaller homothets without any
`alpha` side condition. -/
theorem coveredBySmallerHomothets_ninety_one_of_threeVsOne_le_two_twenty_firsts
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
    (hepsPos : 0 < eps) (hepsHi : eps ≤ (2 / 21 : ℝ))
    (halphaLo : 0 ≤ alpha) (halphaHi : alpha ≤ 1) :
    CoveredBySmallerHomothets K 91 := by
  by_cases hTop : (4 / 5 : ℝ) ≤ alpha
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_four_fifths_two_twenty_firsts
      hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc
      hepsPos hepsHi hTop halphaHi
  · exact coveredBySmallerHomothets_ninety_one_of_threeVsOne_le_tenth_le_four_fifths
      hcomp hconv hint hcube hMaxDet ha hLower hcMem hcRel hcUniq hεPos hεCone hc
      hepsPos (le_trans hepsHi (by norm_num)) halphaLo (le_of_not_ge hTop)

end

end TruthMines.HadwigerCoveringFourDim
