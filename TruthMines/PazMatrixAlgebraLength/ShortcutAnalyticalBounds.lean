import Mathlib.Analysis.Complex.ExponentialBounds
import TruthMines.PazMatrixAlgebraLength.Defs

/-!
# Analytical Binary-Logarithm Toolkit and Candidate-B Shortcut Branch Inequalities

This module establishes the elementary real-analytic toolkit for `binLog` (`log₂`) together with
the uniform (`+ 3 n`, `n ≥ 6`) and asymptotic (`+ (3 / 2) n + 6 n log₂ log₂ n / log₂ n`, `n ≥ 16`)
four-branch analytical inequalities consumed by the Candidate-B direct-finish shortcut descent
engine (`ShortcutLengthRecordAndBarrier.lean`).
-/

set_option autoImplicit false

namespace TruthMines.PazMatrixAlgebraLength

section ElementaryBinLogToolkit

theorem two_div_log_two_bounds :
    (288 / 100 : ℝ) < 2 / Real.log 2 ∧ 2 / Real.log 2 < (289 / 100 : ℝ) := by
  have hGt := Real.log_two_gt_d9
  have hLt := Real.log_two_lt_d9
  have hPos : (0 : ℝ) < Real.log 2 := by linarith
  constructor
  · rw [lt_div_iff₀ hPos]
    linarith
  · rw [div_lt_iff₀ hPos]
    linarith

theorem binLog_one : binLog (1 : ℝ) = 0 := by
  simp [binLog]

theorem binLog_two : binLog (2 : ℝ) = 1 := by
  unfold binLog
  exact Real.logb_self_eq_one (by norm_num)

theorem binLog_four : binLog (4 : ℝ) = 2 := by
  unfold binLog
  have hEq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [hEq, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  norm_num

theorem binLog_eight : binLog (8 : ℝ) = 3 := by
  unfold binLog
  have hEq : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
  rw [hEq, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  norm_num

theorem binLog_sixteen : binLog (16 : ℝ) = 4 := by
  unfold binLog
  have hEq : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
  rw [hEq, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  norm_num

theorem binLog_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    binLog (x * y) = binLog x + binLog y := by
  unfold binLog
  exact Real.logb_mul (ne_of_gt hx) (ne_of_gt hy)

theorem binLog_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    binLog (x / y) = binLog x - binLog y := by
  unfold binLog
  exact Real.logb_div (ne_of_gt hx) (ne_of_gt hy)

theorem binLog_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    binLog x ≤ binLog y := by
  unfold binLog
  exact Real.logb_le_logb_of_le (by norm_num) hx hxy

theorem two_mul_binLog_three_halves_ge : (7 / 6 : ℝ) ≤ 2 * binLog (3 / 2 : ℝ) := by
  unfold binLog
  have hPow : ((2 : ℝ) ^ (7 : ℕ)) ≤ (3 / 2 : ℝ) ^ (12 : ℕ) := by norm_num
  have hLe := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hPow
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hLe
  push_cast at hLe
  linarith

theorem two_mul_binLog_four_thirds_ge : (4 / 5 : ℝ) ≤ 2 * binLog (4 / 3 : ℝ) := by
  unfold binLog
  have hPow : ((2 : ℝ) ^ (2 : ℕ)) ≤ (4 / 3 : ℝ) ^ (5 : ℕ) := by norm_num
  have hLe := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hPow
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hLe
  push_cast at hLe
  linarith

theorem two_mul_binLog_three_ge : (19 / 6 : ℝ) ≤ 2 * binLog (3 : ℝ) := by
  unfold binLog
  have hPow : ((2 : ℝ) ^ (19 : ℕ)) ≤ (3 : ℝ) ^ (12 : ℕ) := by norm_num
  have hLe := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hPow
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hLe
  push_cast at hLe
  linarith

theorem two_mul_binLog_seventeen_twelfths_ge : (1 : ℝ) ≤ 2 * binLog (17 / 12 : ℝ) := by
  unfold binLog
  have hPow : ((2 : ℝ) ^ (1 : ℕ)) ≤ (17 / 12 : ℝ) ^ (2 : ℕ) := by norm_num
  have hLe := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hPow
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hLe
  push_cast at hLe
  linarith

theorem two_mul_binLog_five_thirds_le : 2 * binLog (5 / 3 : ℝ) ≤ (3 / 2 : ℝ) := by
  unfold binLog
  have hPow : ((5 / 3 : ℝ) ^ (4 : ℕ)) ≤ (2 : ℝ) ^ (3 : ℕ) := by norm_num
  have hLe := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hPow
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hLe
  push_cast at hLe
  linarith

theorem binLog_six_ge : (5 / 2 : ℝ) ≤ binLog (6 : ℝ) := by
  unfold binLog
  have hPow : ((2 : ℝ) ^ (5 : ℕ)) ≤ (6 : ℝ) ^ (2 : ℕ) := by norm_num
  have hLe := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hPow
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hLe
  push_cast at hLe
  linarith

theorem binLog_ten_ge : (33 / 10 : ℝ) ≤ binLog (10 : ℝ) := by
  unfold binLog
  have hPow : ((2 : ℝ) ^ (33 : ℕ)) ≤ (10 : ℝ) ^ (10 : ℕ) := by norm_num
  have hLe := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hPow
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hLe
  push_cast at hLe
  linarith

theorem two_mul_binLog_thirty_three_tenths_ge : (17 / 5 : ℝ) ≤ 2 * binLog (33 / 10 : ℝ) := by
  unfold binLog
  have hPow : ((2 : ℝ) ^ (17 : ℕ)) ≤ (33 / 10 : ℝ) ^ (10 : ℕ) := by norm_num
  have hLe := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hPow
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hLe
  push_cast at hLe
  linarith

theorem two_mul_binLog_eleven_fifths_ge : (34 / 15 : ℝ) ≤ 2 * binLog (11 / 5 : ℝ) := by
  unfold binLog
  have hPow : ((2 : ℝ) ^ (17 : ℕ)) ≤ (11 / 5 : ℝ) ^ (15 : ℕ) := by norm_num
  have hLe := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hPow
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hLe
  push_cast at hLe
  linarith

theorem two_mul_binLog_five_halves_ge : (13 / 5 : ℝ) ≤ 2 * binLog (5 / 2 : ℝ) := by
  unfold binLog
  have hPow : ((2 : ℝ) ^ (13 : ℕ)) ≤ (5 / 2 : ℝ) ^ (10 : ℕ) := by norm_num
  have hLe := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hPow
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hLe
  push_cast at hLe
  linarith

/-- Tangent upper bound on `-2 log₂ x` around any anchor `A > 0` when `x ≤ A` (`A / x - 1 ≥ 0`):
`-2 log₂ x ≤ -2 log₂ A + (289 / 100) * (A / x - 1)`. -/
theorem neg_two_binLog_le_of_le_anchor {x A : ℝ} (hx : 0 < x) (hLe : x ≤ A) :
    -2 * binLog x ≤ -2 * binLog A + (289 / 100 : ℝ) * (A / x - 1) := by
  have hA : 0 < A := lt_of_lt_of_le hx hLe
  have hEq : -2 * binLog x = -2 * binLog A + (2 / Real.log 2) * Real.log (A / x) := by
    have hSub : binLog (A / x) = binLog A - binLog x := binLog_div hA hx
    have hLogb : (2 / Real.log 2) * Real.log (A / x) = 2 * binLog (A / x) := by
      unfold binLog Real.logb
      ring
    rw [hLogb, hSub]
    ring
  have hLogLe : Real.log (A / x) ≤ A / x - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hA hx)
  have hRatioNonneg : 0 ≤ A / x - 1 := by
    rw [sub_nonneg, one_le_div hx]
    exact hLe
  have hTwoLogPos : 0 < 2 / Real.log 2 := by linarith [two_div_log_two_bounds.1]
  have hStepOne : (2 / Real.log 2) * Real.log (A / x) ≤ (2 / Real.log 2) * (A / x - 1) :=
    mul_le_mul_of_nonneg_left hLogLe (le_of_lt hTwoLogPos)
  have hStepTwo : (2 / Real.log 2) * (A / x - 1) ≤ (289 / 100 : ℝ) * (A / x - 1) :=
    mul_le_mul_of_nonneg_right (le_of_lt two_div_log_two_bounds.2) hRatioNonneg
  linarith

/-- Tangent upper bound on `-2 log₂ x` around any anchor `A > 0` when `A ≤ x` (`A / x - 1 ≤ 0`):
`-2 log₂ x ≤ -2 log₂ A + (288 / 100) * (A / x - 1)`. -/
theorem neg_two_binLog_le_of_anchor_le {x A : ℝ} (hA : 0 < A) (hGe : A ≤ x) :
    -2 * binLog x ≤ -2 * binLog A + (288 / 100 : ℝ) * (A / x - 1) := by
  have hx : 0 < x := lt_of_lt_of_le hA hGe
  have hEq : -2 * binLog x = -2 * binLog A + (2 / Real.log 2) * Real.log (A / x) := by
    have hSub : binLog (A / x) = binLog A - binLog x := binLog_div hA hx
    have hLogb : (2 / Real.log 2) * Real.log (A / x) = 2 * binLog (A / x) := by
      unfold binLog Real.logb
      ring
    rw [hLogb, hSub]
    ring
  have hLogLe : Real.log (A / x) ≤ A / x - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hA hx)
  have hRatioNonpos : A / x - 1 ≤ 0 := by
    have hDivLe : A / x ≤ 1 := (div_le_one hx).mpr hGe
    linarith
  have hTwoLogPos : 0 < 2 / Real.log 2 := by linarith [two_div_log_two_bounds.1]
  have hStepOne : (2 / Real.log 2) * Real.log (A / x) ≤ (2 / Real.log 2) * (A / x - 1) :=
    mul_le_mul_of_nonneg_left hLogLe (le_of_lt hTwoLogPos)
  have hStepTwo : (2 / Real.log 2) * (A / x - 1) ≤ (288 / 100 : ℝ) * (A / x - 1) :=
    mul_le_mul_of_nonpos_right (le_of_lt two_div_log_two_bounds.1) hRatioNonpos
  linarith

/-- Algebraic convexity of `t ↦ a * t + b / t` on `[tLow, tHigh] ⊆ (0, ∞)` when `b ≥ 0`:
`a * t + b / t ≤ max (a * tLow + b / tLow) (a * tHigh + b / tHigh)`. -/
theorem convex_linear_add_inv {a b tLow tHigh t : ℝ}
    (htLow : 0 < tLow) (hb : 0 ≤ b) (hL : tLow ≤ t) (hH : t ≤ tHigh) :
    a * t + b / t ≤ max (a * tLow + b / tLow) (a * tHigh + b / tHigh) := by
  have ht : 0 < t := lt_of_lt_of_le htLow hL
  have htHigh : 0 < tHigh := lt_of_lt_of_le ht hH
  by_cases hCase : a * t * tLow ≤ b
  · refine le_trans ?_ (le_max_left _ _)
    have hDiff : (a * t + b / t) - (a * tLow + b / tLow) =
        (t - tLow) * (a * t * tLow - b) / (t * tLow) := by
      field_simp [ne_of_gt ht, ne_of_gt htLow]
      ring
    have hNumNonpos : (t - tLow) * (a * t * tLow - b) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have hDivNonpos : (t - tLow) * (a * t * tLow - b) / (t * tLow) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hNumNonpos (le_of_lt (mul_pos ht htLow))
    linarith
  · push Not at hCase
    refine le_trans ?_ (le_max_right _ _)
    have haPos : 0 < a := by
      by_contra hNotA
      have haNonpos : a ≤ 0 := le_of_not_gt hNotA
      have hProdNonpos : a * (t * tLow) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg haNonpos (le_of_lt (mul_pos ht htLow))
      linarith
    have hHighGt : b ≤ a * t * tHigh := by
      have hMono : a * t * tLow ≤ a * t * tHigh :=
        mul_le_mul_of_nonneg_left (le_trans hL hH) (le_of_lt (mul_pos haPos ht))
      linarith
    have hDiff : (a * t + b / t) - (a * tHigh + b / tHigh) =
        -(tHigh - t) * (a * t * tHigh - b) / (t * tHigh) := by
      field_simp [ne_of_gt ht, ne_of_gt htHigh]
      ring
    have hNumNonpos : -(tHigh - t) * (a * t * tHigh - b) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    have hDivNonpos : -(tHigh - t) * (a * t * tHigh - b) / (t * tHigh) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hNumNonpos (le_of_lt (mul_pos ht htHigh))
    linarith

/-- On `u ∈ [1, 2]`, `2 u - 2 log₂ u ≤ 2` (with equality at `u = 1` and `u = 2`). -/
theorem two_mul_sub_two_binLog_le_two {u : ℝ} (huOne : 1 ≤ u) (huTwo : u ≤ 2) :
    2 * u - 2 * binLog u ≤ 2 := by
  have huPos : 0 < u := by linarith
  by_cases hLow : u ≤ (288 / 200 : ℝ)
  · have hB := neg_two_binLog_le_of_anchor_le (by norm_num : (0 : ℝ) < 1) huOne
    rw [binLog_one] at hB
    have hAlg : 2 * u + (288 / 100 : ℝ) * (1 / u - 1) ≤ 2 := by
      have hFact : 2 - (2 * u + (288 / 100 : ℝ) * (1 / u - 1)) =
          (u - 1) * ((288 / 100 : ℝ) - 2 * u) / u := by
        field_simp [ne_of_gt huPos]; ring
      have hNonneg : 0 ≤ (u - 1) * ((288 / 100 : ℝ) - 2 * u) / u :=
        div_nonneg (mul_nonneg (by linarith) (by linarith)) (le_of_lt huPos)
      linarith
    linarith
  · by_cases hMid : u ≤ (3 / 2 : ℝ)
    · have hGeMid : (17 / 12 : ℝ) ≤ u := by linarith
      have hB := neg_two_binLog_le_of_anchor_le (by norm_num : (0 : ℝ) < 17 / 12) hGeMid
      have hMidLog := two_mul_binLog_seventeen_twelfths_ge
      have hB' : -2 * binLog u ≤ -1 + (288 / 100 : ℝ) * ((17 / 12 : ℝ) / u - 1) := by linarith
      have hConvex := convex_linear_add_inv (a := 2) (b := (288 / 100 : ℝ) * (17 / 12 : ℝ))
        (tLow := 288 / 200) (tHigh := 3 / 2) (t := u)
        (by norm_num) (by norm_num) (by linarith) hMid
      have hRewrite : 2 * u + (-1 + (288 / 100 : ℝ) * ((17 / 12 : ℝ) / u - 1)) =
          (2 * u + ((288 / 100 : ℝ) * (17 / 12 : ℝ)) / u) - (388 / 100 : ℝ) := by ring
      have hMaxVal : max (2 * (288 / 200 : ℝ) + ((288 / 100 : ℝ) * (17 / 12 : ℝ)) / (288 / 200 : ℝ))
          (2 * (3 / 2 : ℝ) + ((288 / 100 : ℝ) * (17 / 12 : ℝ)) / (3 / 2 : ℝ)) ≤ (588 / 100 : ℝ) := by
        norm_num
      linarith
    · have hB := neg_two_binLog_le_of_le_anchor huPos huTwo
      rw [binLog_two] at hB
      have hConvex := convex_linear_add_inv (a := 2) (b := (289 / 100 : ℝ) * 2)
        (tLow := 3 / 2) (tHigh := 2) (t := u)
        (by norm_num) (by norm_num) (by linarith) huTwo
      have hRewrite : 2 * u + (-2 * 1 + (289 / 100 : ℝ) * (2 / u - 1)) =
          (2 * u + ((289 / 100 : ℝ) * 2) / u) - (489 / 100 : ℝ) := by ring
      have hMaxVal : max (2 * (3 / 2 : ℝ) + ((289 / 100 : ℝ) * 2) / (3 / 2 : ℝ))
          (2 * (2 : ℝ) + ((289 / 100 : ℝ) * 2) / (2 : ℝ)) ≤ (689 / 100 : ℝ) := by
        norm_num
      linarith

theorem two_mul_binLog_three_le : 2 * binLog (3 : ℝ) ≤ (13 / 4 : ℝ) := by
  unfold binLog
  have hPow : ((3 : ℝ) ^ (8 : ℕ)) ≤ (2 : ℝ) ^ (13 : ℕ) := by norm_num
  have hLe := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hPow
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hLe
  push_cast at hLe
  linarith

/-- On `u ∈ [16 / 15, 19 / 10]`, `2 u - 2 log₂ u ≤ 49 / 25` (`= 1.96`). -/
theorem two_mul_sub_two_binLog_le_forty_nine_twenty_fifths {u : ℝ}
    (huLow : (16 / 15 : ℝ) ≤ u) (huHigh : u ≤ (19 / 10 : ℝ)) :
    2 * u - 2 * binLog u ≤ (49 / 25 : ℝ) := by
  have huPos : 0 < u := by linarith
  by_cases hFirst : u ≤ (6 / 5 : ℝ)
  · have hB := neg_two_binLog_le_of_anchor_le (by norm_num : (0 : ℝ) < 1) (by linarith : (1 : ℝ) ≤ u)
    rw [binLog_one] at hB
    have hConv := convex_linear_add_inv (a := 2) (b := (288 / 100 : ℝ))
      (tLow := 16 / 15) (tHigh := 6 / 5) (t := u)
      (by norm_num) (by norm_num) huLow hFirst
    have hMax : max (2 * (16 / 15 : ℝ) + (288 / 100 : ℝ) / (16 / 15 : ℝ))
        (2 * (6 / 5 : ℝ) + (288 / 100 : ℝ) / (6 / 5 : ℝ)) ≤ (484 / 100 : ℝ) := by norm_num
    have hRew : 2 * u + (288 / 100 : ℝ) * (1 / u - 1) =
        (2 * u + (288 / 100 : ℝ) / u) - (288 / 100 : ℝ) := by ring
    linarith
  · by_cases hSecond : u ≤ (17 / 12 : ℝ)
    · have hB := neg_two_binLog_le_of_le_anchor huPos hSecond
      have hMidLog := two_mul_binLog_seventeen_twelfths_ge
      have hB' : -2 * binLog u ≤ -1 + (289 / 100 : ℝ) * ((17 / 12 : ℝ) / u - 1) := by linarith
      have hConv := convex_linear_add_inv (a := 2) (b := (289 / 100 : ℝ) * (17 / 12 : ℝ))
        (tLow := 6 / 5) (tHigh := 17 / 12) (t := u)
        (by norm_num) (by norm_num) (by linarith) hSecond
      have hMax : max (2 * (6 / 5 : ℝ) + ((289 / 100 : ℝ) * (17 / 12 : ℝ)) / (6 / 5 : ℝ))
          (2 * (17 / 12 : ℝ) + ((289 / 100 : ℝ) * (17 / 12 : ℝ)) / (17 / 12 : ℝ)) ≤
          (585 / 100 : ℝ) := by norm_num
      have hRew : 2 * u + (-1 + (289 / 100 : ℝ) * ((17 / 12 : ℝ) / u - 1)) =
          (2 * u + ((289 / 100 : ℝ) * (17 / 12 : ℝ)) / u) - (389 / 100 : ℝ) := by ring
      linarith
    · by_cases hThird : u ≤ (5 / 3 : ℝ)
      · have hB := neg_two_binLog_le_of_anchor_le (by norm_num : (0 : ℝ) < 17 / 12)
          (by linarith : (17 / 12 : ℝ) ≤ u)
        have hMidLog := two_mul_binLog_seventeen_twelfths_ge
        have hB' : -2 * binLog u ≤ -1 + (288 / 100 : ℝ) * ((17 / 12 : ℝ) / u - 1) := by linarith
        have hConv := convex_linear_add_inv (a := 2) (b := (288 / 100 : ℝ) * (17 / 12 : ℝ))
          (tLow := 17 / 12) (tHigh := 5 / 3) (t := u)
          (by norm_num) (by norm_num) (by linarith) hThird
        have hMax : max (2 * (17 / 12 : ℝ) + ((288 / 100 : ℝ) * (17 / 12 : ℝ)) / (17 / 12 : ℝ))
            (2 * (5 / 3 : ℝ) + ((288 / 100 : ℝ) * (17 / 12 : ℝ)) / (5 / 3 : ℝ)) ≤
            (584 / 100 : ℝ) := by norm_num
        have hRew : 2 * u + (-1 + (288 / 100 : ℝ) * ((17 / 12 : ℝ) / u - 1)) =
            (2 * u + ((288 / 100 : ℝ) * (17 / 12 : ℝ)) / u) - (388 / 100 : ℝ) := by ring
        linarith
      · have hB := neg_two_binLog_le_of_le_anchor huPos (by linarith : u ≤ 2)
        rw [binLog_two] at hB
        have hConv := convex_linear_add_inv (a := 2) (b := (289 / 100 : ℝ) * 2)
          (tLow := 5 / 3) (tHigh := 19 / 10) (t := u)
          (by norm_num) (by norm_num) (by linarith) huHigh
        have hMax : max (2 * (5 / 3 : ℝ) + ((289 / 100 : ℝ) * 2) / (5 / 3 : ℝ))
            (2 * (19 / 10 : ℝ) + ((289 / 100 : ℝ) * 2) / (19 / 10 : ℝ)) ≤
            (685 / 100 : ℝ) := by norm_num
        have hRew : 2 * u + (-2 * 1 + (289 / 100 : ℝ) * (2 / u - 1)) =
            (2 * u + ((289 / 100 : ℝ) * 2) / u) - (489 / 100 : ℝ) := by ring
        linarith

theorem two_binLog_le_of_anchor_le {x A : ℝ} (hA : 0 < A) (hGe : A ≤ x) :
    2 * binLog x ≤ 2 * binLog A + (289 / 100 : ℝ) * (x / A - 1) := by
  have hx : 0 < x := lt_of_lt_of_le hA hGe
  have hEq : 2 * binLog x = 2 * binLog A + (2 / Real.log 2) * Real.log (x / A) := by
    have hSub : binLog (x / A) = binLog x - binLog A := binLog_div hx hA
    have hLogb : (2 / Real.log 2) * Real.log (x / A) = 2 * binLog (x / A) := by
      unfold binLog Real.logb
      ring
    rw [hLogb, hSub]
    ring
  have hLogLe : Real.log (x / A) ≤ x / A - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hx hA)
  have hRatioNonneg : 0 ≤ x / A - 1 := by
    rw [sub_nonneg, one_le_div hA]
    exact hGe
  have hTwoLogPos : 0 < 2 / Real.log 2 := by linarith [two_div_log_two_bounds.1]
  have hStepOne : (2 / Real.log 2) * Real.log (x / A) ≤ (2 / Real.log 2) * (x / A - 1) :=
    mul_le_mul_of_nonneg_left hLogLe (le_of_lt hTwoLogPos)
  have hStepTwo : (2 / Real.log 2) * (x / A - 1) ≤ (289 / 100 : ℝ) * (x / A - 1) :=
    mul_le_mul_of_nonneg_right (le_of_lt two_div_log_two_bounds.2) hRatioNonneg
  linarith

theorem two_binLog_le_of_le_anchor {x A : ℝ} (hx : 0 < x) (hLe : x ≤ A) :
    2 * binLog x ≤ 2 * binLog A + (288 / 100 : ℝ) * (x / A - 1) := by
  have hA : 0 < A := lt_of_lt_of_le hx hLe
  have hEq : 2 * binLog x = 2 * binLog A + (2 / Real.log 2) * Real.log (x / A) := by
    have hSub : binLog (x / A) = binLog x - binLog A := binLog_div hx hA
    have hLogb : (2 / Real.log 2) * Real.log (x / A) = 2 * binLog (x / A) := by
      unfold binLog Real.logb
      ring
    rw [hLogb, hSub]
    ring
  have hLogLe : Real.log (x / A) ≤ x / A - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hx hA)
  have hRatioNonpos : x / A - 1 ≤ 0 := by
    have hDivLe : x / A ≤ 1 := (div_le_one hA).mpr hLe
    linarith
  have hTwoLogPos : 0 < 2 / Real.log 2 := by linarith [two_div_log_two_bounds.1]
  have hStepOne : (2 / Real.log 2) * Real.log (x / A) ≤ (2 / Real.log 2) * (x / A - 1) :=
    mul_le_mul_of_nonneg_left hLogLe (le_of_lt hTwoLogPos)
  have hStepTwo : (2 / Real.log 2) * (x / A - 1) ≤ (288 / 100 : ℝ) * (x / A - 1) :=
    mul_le_mul_of_nonpos_right (le_of_lt two_div_log_two_bounds.1) hRatioNonpos
  linarith

theorem two_mul_binLog_le_of_four_le {L : ℝ} (hL : 4 ≤ L) : 2 * binLog L ≤ L := by
  have hB := two_binLog_le_of_anchor_le (by norm_num : (0 : ℝ) < 4) hL
  rw [binLog_four] at hB
  linarith

theorem four_mul_binLog_le_of_sixteen_le {L : ℝ} (hL : 16 ≤ L) : 4 * binLog L ≤ L := by
  have hB := two_binLog_le_of_anchor_le (by norm_num : (0 : ℝ) < 16) hL
  rw [binLog_sixteen] at hB
  linarith

theorem self_le_four_mul_binLog_on_four_sixteen {L : ℝ} (hLow : 4 ≤ L) (hHigh : L ≤ 16) :
    L ≤ 4 * binLog L := by
  by_cases hEight : L ≤ 8
  · have hGeTwo : (2 : ℝ) ≤ binLog L := by
      rw [← binLog_four]
      exact binLog_mono (by norm_num) hLow
    linarith
  · have hPos : 0 < L := by linarith
    have hNeg := neg_two_binLog_le_of_le_anchor hPos hHigh
    rw [binLog_sixteen] at hNeg
    have hAlg : L ≤ 16 - (578 / 100 : ℝ) * (16 / L - 1) := by
      have hFact : (16 - (578 / 100 : ℝ) * (16 / L - 1)) - L =
          (16 - L) * (L - (578 / 100 : ℝ)) / L := by
        field_simp [ne_of_gt hPos]; ring
      have hNonneg : 0 ≤ (16 - L) * (L - (578 / 100 : ℝ)) / L :=
        div_nonneg (mul_nonneg (by linarith) (by linarith)) (le_of_lt hPos)
      linarith
    linarith

theorem two_mul_binLog_le_add_three_tenths {L : ℝ} (hL : (5 / 2 : ℝ) ≤ L) :
    2 * binLog L ≤ L + (3 / 10 : ℝ) := by
  have hThreeLog := two_mul_binLog_three_le
  by_cases hLeThree : L ≤ 3
  · have hB := two_binLog_le_of_le_anchor (by linarith : (0 : ℝ) < L) hLeThree
    linarith
  · have hB := two_binLog_le_of_anchor_le (by norm_num : (0 : ℝ) < 3) (by linarith : (3 : ℝ) ≤ L)
    linarith

theorem two_sub_two_binLog_diff_ge {LA LB : ℝ} (hLA : (3 / 2 : ℝ) ≤ LA) (hLe : LA ≤ LB) :
    (2 - (289 / 100 : ℝ) / LA) * (LB - LA) ≤
      (2 * LB - 2 * binLog LB) - (2 * LA - 2 * binLog LA) := by
  have hPosA : 0 < LA := by linarith
  have hB := two_binLog_le_of_anchor_le hPosA hLe
  have hRewrite : (289 / 100 : ℝ) * (LB / LA - 1) = ((289 / 100 : ℝ) / LA) * (LB - LA) := by
    field_simp [ne_of_gt hPosA]
  linarith

theorem four_mul_one_sub_inv_sub_two_binLog_nonpos {δ : ℕ} (hδ : 2 ≤ δ) :
    4 * (1 - 1 / (δ : ℝ)) - 2 * binLog (δ : ℝ) ≤ 0 := by
  rcases eq_or_lt_of_le hδ with rfl | hGtTwo
  · push_cast; rw [binLog_two]; norm_num
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hGtTwo) with rfl | hGtThree
    · push_cast
      have hLogThree := two_mul_binLog_three_ge
      linarith
    · have hFourLe : (4 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hGtThree)
      have hLogGeTwo : (2 : ℝ) ≤ binLog (δ : ℝ) := by
        rw [← binLog_four]
        exact binLog_mono (by norm_num) hFourLe
      have hInvNonneg : (0 : ℝ) ≤ 1 / (δ : ℝ) := by positivity
      linarith

theorem two_mul_binLog_five_le : 2 * binLog (5 : ℝ) ≤ (14 / 3 : ℝ) := by
  unfold binLog
  have hPow : ((5 : ℝ) ^ (3 : ℕ)) ≤ (2 : ℝ) ^ (7 : ℕ) := by norm_num
  have hLe := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hPow
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hLe
  push_cast at hLe
  linarith

theorem binLog_five_ge : (16 / 7 : ℝ) ≤ binLog (5 : ℝ) := by
  unfold binLog
  have hPow : ((2 : ℝ) ^ (16 : ℕ)) ≤ (5 : ℝ) ^ (7 : ℕ) := by norm_num
  have hLe := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hPow
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hLe
  push_cast at hLe
  linarith

theorem binLog_seven_ge : (11 / 4 : ℝ) ≤ binLog (7 : ℝ) := by
  unfold binLog
  have hPow : ((2 : ℝ) ^ (11 : ℕ)) ≤ (7 : ℝ) ^ (4 : ℕ) := by norm_num
  have hLe := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hPow
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hLe
  push_cast at hLe
  linarith

theorem two_mul_binLog_six_fifths_ge : (1 / 2 : ℝ) ≤ 2 * binLog (6 / 5 : ℝ) := by
  unfold binLog
  have hPow : ((2 : ℝ) ^ (1 : ℕ)) ≤ (6 / 5 : ℝ) ^ (4 : ℕ) := by norm_num
  have hLe := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hPow
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hLe
  push_cast at hLe
  linarith

theorem two_mul_binLog_five_fourths_ge : (8 / 13 : ℝ) ≤ 2 * binLog (5 / 4 : ℝ) := by
  unfold binLog
  have hPow : ((2 : ℝ) ^ (4 : ℕ)) ≤ (5 / 4 : ℝ) ^ (13 : ℕ) := by norm_num
  have hLe := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hPow
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hLe
  push_cast at hLe
  linarith

end ElementaryBinLogToolkit

section AlgebraicAnalyticalLemmas

/-- Four-piece tangent lower bound on `B = 2 * L - 2 * binLog L` for `L ≥ 5 / 2`. -/
theorem B_four_piece_lower {L : ℝ} (hL : (5 / 2 : ℝ) ≤ L) :
    (L ≤ 4 ∧ (32 / 25 : ℝ) * L - (28 / 25 : ℝ) ≤ 2 * L - 2 * binLog L) ∨
    (4 ≤ L ∧ L ≤ 5 ∧ (712 / 500 : ℝ) * L - (268 / 150 : ℝ) ≤ 2 * L - 2 * binLog L) ∨
    (5 ≤ L ∧ L ≤ 6 ∧ (711 / 500 : ℝ) * L - (533 / 300 : ℝ) ≤ 2 * L - 2 * binLog L) ∨
    (6 ≤ L ∧ L ≤ 8 ∧ (41 / 25 : ℝ) * L - (78 / 25 : ℝ) ≤ 2 * L - 2 * binLog L) ∨
    (8 ≤ L ∧ (1311 / 800 : ℝ) * L - (311 / 100 : ℝ) ≤ 2 * L - 2 * binLog L) := by
  have hLpos : 0 < L := by linarith
  by_cases hFour : L ≤ 4
  · left
    refine ⟨hFour, ?_⟩
    have hU := two_binLog_le_of_le_anchor hLpos hFour
    rw [binLog_four] at hU
    linarith
  · right
    by_cases hFive : L ≤ 5
    · left
      refine ⟨by linarith, hFive, ?_⟩
      have hU := two_binLog_le_of_le_anchor hLpos hFive
      have hFiveLog := two_mul_binLog_five_le
      linarith
    · right
      by_cases hSix : L ≤ 6
      · left
        refine ⟨by linarith, hSix, ?_⟩
        have hU := two_binLog_le_of_anchor_le (by norm_num : (0 : ℝ) < 5) (by linarith)
        have hFiveLog := two_mul_binLog_five_le
        linarith
      · right
        by_cases hEight : L ≤ 8
        · left
          refine ⟨by linarith, hEight, ?_⟩
          have hU := two_binLog_le_of_le_anchor hLpos hEight
          rw [binLog_eight] at hU
          linarith
        · right
          refine ⟨by linarith, ?_⟩
          have hU := two_binLog_le_of_anchor_le (by norm_num : (0 : ℝ) < 8) (by linarith)
          rw [binLog_eight] at hU
          linarith

/-- Helper checking `1 * (α * L) + 1 + (B - d) / (α * L) ≤ B + 3` whenever `(α * L - 1) * B ≥
α ^ 2 * L ^ 2 - 2 * α * L - d`. -/
theorem branch_zero_right_endpoint_helper {L B α d : ℝ} (hLpos : 0 < L) (hα : 0 < α)
    (hPoly : α ^ 2 * L ^ 2 - 2 * α * L - d ≤ (α * L - 1) * B) :
    1 * (α * L) + 1 + (B - d) / (α * L) ≤ B + 3 := by
  have hDenPos : 0 < α * L := mul_pos hα hLpos
  rw [← sub_nonneg]
  have hEq : (B + 3) - (1 * (α * L) + 1 + (B - d) / (α * L)) =
      ((α * L - 1) * B - (α ^ 2 * L ^ 2 - 2 * α * L - d)) / (α * L) := by
    field_simp [ne_of_gt hLpos, ne_of_gt hα]
    ring
  rw [hEq]
  exact div_nonneg (by linarith) (le_of_lt hDenPos)

/-- Branch 0 algebraic inequality for all `L ≥ 5 / 2` and `2 ≤ rNat ≤ R(L)`:
`r + 1 + (2 L - 1 / 2 - 2 log₂ r) / r ≤ 2 L - 2 log₂ L + 3`. -/
theorem uniform_branch_zero_le {L : ℝ} (hL : (5 / 2 : ℝ) ≤ L) {rNat : ℕ}
    (hrTwo : 2 ≤ rNat)
    (hrLeR : (rNat : ℝ) ≤ max ((4 / 3 : ℝ) * L) (2 * L - 2 * binLog L - (3 / 2 : ℝ))) :
    (rNat : ℝ) + 1 + (2 * L - (1 / 2 : ℝ) - 2 * binLog (rNat : ℝ)) / (rNat : ℝ) ≤
      2 * L - 2 * binLog L + 3 := by
  have hLpos : 0 < L := by linarith
  have hrPos : (0 : ℝ) < (rNat : ℝ) := by exact_mod_cast (by omega : 0 < rNat)
  have hLogLe : 2 * binLog L ≤ L + (3 / 10 : ℝ) := two_mul_binLog_le_add_three_tenths hL
  rcases eq_or_lt_of_le hrTwo with rfl | hrGtTwo
  · push_cast
    rw [binLog_two]
    linarith
  · have hrThree : (3 : ℝ) ≤ (rNat : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hrGtTwo)
    by_cases hrLeL : (rNat : ℝ) ≤ L
    · have hLogRGe : (19 / 6 : ℝ) ≤ 2 * binLog (rNat : ℝ) := by
        have hMono : binLog (3 : ℝ) ≤ binLog (rNat : ℝ) := binLog_mono (by norm_num) hrThree
        linarith [two_mul_binLog_three_ge]
      have hNumLe : (2 * L - (1 / 2 : ℝ) - 2 * binLog (rNat : ℝ)) / (rNat : ℝ) ≤
          (2 * L - (11 / 3 : ℝ)) / (rNat : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt hrPos)
      have hConv := convex_linear_add_inv (a := 1) (b := 2 * L - (11 / 3 : ℝ))
        (tLow := 3) (tHigh := L) (t := (rNat : ℝ)) (by norm_num) (by linarith) hrThree hrLeL
      rcases max_choice (1 * (3 : ℝ) + (2 * L - (11 / 3 : ℝ)) / 3)
          (1 * L + (2 * L - (11 / 3 : ℝ)) / L) with hMaxL | hMaxR
      · rw [hMaxL] at hConv; linarith
      · rw [hMaxR] at hConv
        have hAtL : 1 * L + (2 * L - (11 / 3 : ℝ)) / L = L + 2 - (11 / 3 : ℝ) / L := by
          rw [sub_div, mul_div_cancel_right₀ _ (ne_of_gt hLpos)]; ring
        by_cases hFour : L ≤ 4
        · have hElevenDiv : (3 / 10 : ℝ) ≤ (11 / 3 : ℝ) / L := by
            rw [le_div_iff₀ hLpos]; linarith
          linarith
        · have hTwoL := two_mul_binLog_le_of_four_le (by linarith : 4 ≤ L)
          have hPosTerm : (0 : ℝ) ≤ (11 / 3 : ℝ) / L := by positivity
          linarith
    · push Not at hrLeL
      set B : ℝ := 2 * L - 2 * binLog L
      have hBge : L - (3 / 10 : ℝ) ≤ B := by linarith
      have hAtLeftEndpoint : 1 * L + 1 + (B - (1 / 2 : ℝ)) / L ≤ B + 3 := by
        simpa [one_mul] using
          branch_zero_right_endpoint_helper hLpos (by norm_num : (0 : ℝ) < 1) (by nlinarith)
      have hAtSixFifths : 1 * ((6 / 5 : ℝ) * L) + 1 + (B - (1 / 2 : ℝ)) / ((6 / 5 : ℝ) * L) ≤
          B + 3 := by
        refine branch_zero_right_endpoint_helper hLpos (by norm_num) ?_
        rcases B_four_piece_lower hL with ⟨hHi, hBlow⟩ | ⟨hLo, hHi, hBlow⟩ |
          ⟨hLo, hHi, hBlow⟩ | ⟨hLo, hHi, hBlow⟩ | ⟨hLo, hBlow⟩
        · have hM := mul_le_mul_of_nonneg_left hBlow (by linarith : 0 ≤ (6 / 5 : ℝ) * L - 1)
          nlinarith only [hL, hHi, hM]
        · have hM := mul_le_mul_of_nonneg_left hBlow (by linarith : 0 ≤ (6 / 5 : ℝ) * L - 1)
          nlinarith only [hLo, hHi, hM]
        · have hM := mul_le_mul_of_nonneg_left hBlow (by linarith : 0 ≤ (6 / 5 : ℝ) * L - 1)
          nlinarith only [hLo, hHi, hM]
        · have hM := mul_le_mul_of_nonneg_left hBlow (by linarith : 0 ≤ (6 / 5 : ℝ) * L - 1)
          nlinarith only [hLo, hHi, hM]
        · have hM := mul_le_mul_of_nonneg_left hBlow (by linarith : 0 ≤ (6 / 5 : ℝ) * L - 1)
          nlinarith only [hLo, hM]
      have hAtFiveFourths : 1 * ((5 / 4 : ℝ) * L) + 1 + (B - 1) / ((5 / 4 : ℝ) * L) ≤
          B + 3 := by
        refine branch_zero_right_endpoint_helper hLpos (by norm_num) ?_
        rcases B_four_piece_lower hL with ⟨hHi, hBlow⟩ | ⟨hLo, hHi, hBlow⟩ |
          ⟨hLo, hHi, hBlow⟩ | ⟨hLo, hHi, hBlow⟩ | ⟨hLo, hBlow⟩
        · have hM := mul_le_mul_of_nonneg_left hBlow (by linarith : 0 ≤ (5 / 4 : ℝ) * L - 1)
          nlinarith only [hL, hHi, hM]
        · have hM := mul_le_mul_of_nonneg_left hBlow (by linarith : 0 ≤ (5 / 4 : ℝ) * L - 1)
          nlinarith only [hLo, hHi, hM]
        · have hM := mul_le_mul_of_nonneg_left hBlow (by linarith : 0 ≤ (5 / 4 : ℝ) * L - 1)
          nlinarith only [hLo, hHi, hM]
        · have hM := mul_le_mul_of_nonneg_left hBlow (by linarith : 0 ≤ (5 / 4 : ℝ) * L - 1)
          nlinarith only [hLo, hHi, hM]
        · have hM := mul_le_mul_of_nonneg_left hBlow (by linarith : 0 ≤ (5 / 4 : ℝ) * L - 1)
          nlinarith only [hLo, hM]
      have hAtFourThirds : 1 * ((4 / 3 : ℝ) * L) + 1 +
          (B - (29 / 26 : ℝ)) / ((4 / 3 : ℝ) * L) ≤ B + 3 := by
        refine branch_zero_right_endpoint_helper hLpos (by norm_num) ?_
        rcases B_four_piece_lower hL with ⟨hHi, hBlow⟩ | ⟨hLo, hHi, hBlow⟩ |
          ⟨hLo, hHi, hBlow⟩ | ⟨hLo, hHi, hBlow⟩ | ⟨hLo, hBlow⟩
        · have hM := mul_le_mul_of_nonneg_left hBlow (by linarith : 0 ≤ (4 / 3 : ℝ) * L - 1)
          nlinarith only [hL, hHi, hM]
        · have hM := mul_le_mul_of_nonneg_left hBlow (by linarith : 0 ≤ (4 / 3 : ℝ) * L - 1)
          nlinarith only [hLo, hHi, hM]
        · have hM := mul_le_mul_of_nonneg_left hBlow (by linarith : 0 ≤ (4 / 3 : ℝ) * L - 1)
          nlinarith only [hLo, hHi, hM]
        · have hM := mul_le_mul_of_nonneg_left hBlow (by linarith : 0 ≤ (4 / 3 : ℝ) * L - 1)
          nlinarith only [hLo, hHi, hM]
        · have hM := mul_le_mul_of_nonneg_left hBlow (by linarith : 0 ≤ (4 / 3 : ℝ) * L - 1)
          nlinarith only [hLo, hM]
      by_cases hrSixFifths : (rNat : ℝ) ≤ (6 / 5 : ℝ) * L
      · have hLogRGe : 2 * binLog L ≤ 2 * binLog (rNat : ℝ) := by
          have := binLog_mono hLpos (le_of_lt hrLeL); linarith
        have hNum : (2 * L - (1 / 2 : ℝ) - 2 * binLog (rNat : ℝ)) / (rNat : ℝ) ≤
            (B - (1 / 2 : ℝ)) / (rNat : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) (le_of_lt hrPos)
        have hConv := convex_linear_add_inv (a := 1) (b := B - (1 / 2 : ℝ))
          (tLow := L) (tHigh := (6 / 5 : ℝ) * L) (t := (rNat : ℝ))
          hLpos (by linarith) (le_of_lt hrLeL) hrSixFifths
        rcases max_choice (1 * L + (B - (1 / 2 : ℝ)) / L)
            (1 * ((6 / 5 : ℝ) * L) + (B - (1 / 2 : ℝ)) / ((6 / 5 : ℝ) * L)) with hM | hM <;>
          (rw [hM] at hConv; linarith)
      · by_cases hrFiveFourths : (rNat : ℝ) ≤ (5 / 4 : ℝ) * L
        · have hLogRGe : (1 / 2 : ℝ) + 2 * binLog L ≤ 2 * binLog (rNat : ℝ) := by
            have hM := binLog_mono (by positivity) (by linarith : (6 / 5 : ℝ) * L ≤ (rNat : ℝ))
            rw [binLog_mul (by norm_num) hLpos] at hM
            linarith [two_mul_binLog_six_fifths_ge]
          have hNum : (2 * L - (1 / 2 : ℝ) - 2 * binLog (rNat : ℝ)) / (rNat : ℝ) ≤
              (B - 1) / (rNat : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) (le_of_lt hrPos)
          have hConv := convex_linear_add_inv (a := 1) (b := B - 1)
            (tLow := (6 / 5 : ℝ) * L) (tHigh := (5 / 4 : ℝ) * L) (t := (rNat : ℝ))
            (by positivity) (by linarith) (by linarith) hrFiveFourths
          have hLeftLess : 1 * ((6 / 5 : ℝ) * L) + (B - 1) / ((6 / 5 : ℝ) * L) ≤
              1 * ((6 / 5 : ℝ) * L) + (B - (1 / 2 : ℝ)) / ((6 / 5 : ℝ) * L) := by
            have : (B - 1) / ((6 / 5 : ℝ) * L) ≤ (B - (1 / 2 : ℝ)) / ((6 / 5 : ℝ) * L) :=
              div_le_div_of_nonneg_right (by linarith) (by positivity)
            linarith
          rcases max_choice (1 * ((6 / 5 : ℝ) * L) + (B - 1) / ((6 / 5 : ℝ) * L))
              (1 * ((5 / 4 : ℝ) * L) + (B - 1) / ((5 / 4 : ℝ) * L)) with hM | hM <;>
            (rw [hM] at hConv; linarith)
        · have hLogRGe : (8 / 13 : ℝ) + 2 * binLog L ≤ 2 * binLog (rNat : ℝ) := by
            have hM := binLog_mono (by positivity) (by linarith : (5 / 4 : ℝ) * L ≤ (rNat : ℝ))
            rw [binLog_mul (by norm_num) hLpos] at hM
            linarith [two_mul_binLog_five_fourths_ge]
          have hNum : (2 * L - (1 / 2 : ℝ) - 2 * binLog (rNat : ℝ)) / (rNat : ℝ) ≤
              (B - (29 / 26 : ℝ)) / (rNat : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) (le_of_lt hrPos)
          set R : ℝ := max ((4 / 3 : ℝ) * L) (B - (3 / 2 : ℝ))
          have hConv := convex_linear_add_inv (a := 1) (b := B - (29 / 26 : ℝ))
            (tLow := (5 / 4 : ℝ) * L) (tHigh := R) (t := (rNat : ℝ))
            (by positivity) (by linarith) (by linarith) hrLeR
          have hLeftLess : 1 * ((5 / 4 : ℝ) * L) + (B - (29 / 26 : ℝ)) / ((5 / 4 : ℝ) * L) ≤
              1 * ((5 / 4 : ℝ) * L) + (B - 1) / ((5 / 4 : ℝ) * L) := by
            have : (B - (29 / 26 : ℝ)) / ((5 / 4 : ℝ) * L) ≤ (B - 1) / ((5 / 4 : ℝ) * L) :=
              div_le_div_of_nonneg_right (by linarith) (by positivity)
            linarith
          rcases max_choice (1 * ((5 / 4 : ℝ) * L) + (B - (29 / 26 : ℝ)) / ((5 / 4 : ℝ) * L))
              (1 * R + (B - (29 / 26 : ℝ)) / R) with hML | hMR
          · rw [hML] at hConv; linarith
          · rw [hMR] at hConv
            rcases max_choice ((4 / 3 : ℝ) * L) (B - (3 / 2 : ℝ)) with hRL | hRR
            · have hReq : R = (4 / 3 : ℝ) * L := hRL
              rw [hReq] at hConv
              linarith
            · have hRge : (4 / 3 : ℝ) * L ≤ B - (3 / 2 : ℝ) :=
                le_trans (le_max_left _ _) (le_of_eq hRR)
              have hReq : R = B - (3 / 2 : ℝ) := hRR
              have hRpos' : 0 < R := by linarith
              have hLeOne : (B - (29 / 26 : ℝ)) / R ≤ 1 + 1 / R := by
                have hOne : B - (29 / 26 : ℝ) ≤ R + 1 := by linarith
                calc
                  (B - (29 / 26 : ℝ)) / R ≤ (R + 1) / R :=
                    div_le_div_of_nonneg_right hOne (le_of_lt hRpos')
                  _ = 1 + 1 / R := by rw [add_div, div_self (ne_of_gt hRpos')]
              have hInvLe : 1 / R ≤ 1 := by
                rw [div_le_one hRpos']; linarith
              linarith

/-- Branch 1c algebraic inequality (`L ≥ 33 / 10`, `r > R`): `4 + 2 * lam ≤ B + 3`. -/
theorem uniform_branch_one_c_le {L r : ℝ} (hL : (33 / 10 : ℝ) ≤ L)
    (hrGtR : max ((4 / 3 : ℝ) * L) (2 * L - 2 * binLog L - (3 / 2 : ℝ)) < r) :
    4 + 2 * ((2 * L - (1 / 2 : ℝ) - 2 * binLog r) / r) ≤ 2 * L - 2 * binLog L + 3 := by
  set B : ℝ := 2 * L - 2 * binLog L
  set R : ℝ := max ((4 / 3 : ℝ) * L) (B - (3 / 2 : ℝ))
  have hRgeFourThirds : (4 / 3 : ℝ) * L ≤ R := le_max_left _ _
  have hRpos : 0 < R := by linarith
  have hrPos : 0 < r := lt_trans hRpos hrGtR
  have hLpos : 0 < L := by linarith
  have hLogRGe : (4 / 5 : ℝ) + 2 * binLog L ≤ 2 * binLog r := by
    have hGe : (4 / 3 : ℝ) * L ≤ r := le_of_lt (lt_of_le_of_lt hRgeFourThirds hrGtR)
    have hMono := binLog_mono (by positivity) hGe
    rw [binLog_mul (by norm_num) hLpos] at hMono
    linarith [two_mul_binLog_four_thirds_ge]
  have hNumLeB : 2 * L - (1 / 2 : ℝ) - 2 * binLog r ≤ B - (13 / 10 : ℝ) := by linarith
  have hBge : L - (3 / 10 : ℝ) ≤ B := by
    linarith [two_mul_binLog_le_add_three_tenths (by linarith : (5 / 2 : ℝ) ≤ L)]
  have hBsubPos : 0 < B - (13 / 10 : ℝ) := by linarith
  have hLamLe : (2 * L - (1 / 2 : ℝ) - 2 * binLog r) / r ≤ (B - (13 / 10 : ℝ)) / R :=
    le_trans (div_le_div_of_nonneg_right hNumLeB (le_of_lt hrPos))
      (div_le_div_of_nonneg_left (le_of_lt hBsubPos) hRpos (le_of_lt hrGtR))
  have hRgeVal : (22 / 5 : ℝ) ≤ R := by linarith
  have hDivLe : (B - (13 / 10 : ℝ)) / R ≤ (B - (13 / 10 : ℝ)) / (22 / 5 : ℝ) :=
    div_le_div_of_nonneg_left (le_of_lt hBsubPos) (by norm_num) hRgeVal
  linarith

/-- Generic upper-bound helper on `L`: if `B + 1 / 2 - β * L ≤ 2 * (B - d) / (α * L)` with
`α > 0`, deduce `(α * L - 2) * B ≤ α * β * L ^ 2 - (α / 2) * L - 2 * d`. -/
theorem linear_B_upper_of_tau_le {L B α β d : ℝ} (hLpos : 0 < L) (hα : 0 < α)
    (hIneq : B + (1 / 2 : ℝ) - β * L ≤ 2 * ((B - d) / (α * L))) :
    (α * L - 2) * B ≤ α * β * L ^ 2 - (α / 2) * L - 2 * d := by
  have hMul := mul_le_mul_of_nonneg_left hIneq (by positivity : 0 ≤ α * L)
  have hSimp : (α * L) * (2 * ((B - d) / (α * L))) = 2 * (B - d) := by
    have hNe : α * L ≠ 0 := ne_of_gt (mul_pos hα hLpos)
    rw [← mul_assoc, mul_comm (α * L) 2, mul_assoc, mul_div_cancel₀ _ hNe]
  rw [hSimp] at hMul
  linarith

/-- Branch 1b algebraic inequality (`L ≥ 33 / 10`, `r > R`):
`tau + 2 / tau + 1 + 2 * lam ≤ B + 3`. -/
theorem uniform_branch_one_b_le {L r : ℝ} (hL : (33 / 10 : ℝ) ≤ L)
    (hrGtR : max ((4 / 3 : ℝ) * L) (2 * L - 2 * binLog L - (3 / 2 : ℝ)) < r) :
    let B := 2 * L - 2 * binLog L
    let lam := (2 * L - (1 / 2 : ℝ) - 2 * binLog r) / r
    let tau := max ((11 / 10 : ℝ) * L) (B + (1 / 2 : ℝ) - 2 * lam)
    tau + 2 / tau + 1 + 2 * lam ≤ B + 3 := by
  dsimp only
  set B : ℝ := 2 * L - 2 * binLog L
  set lam : ℝ := (2 * L - (1 / 2 : ℝ) - 2 * binLog r) / r
  set tau : ℝ := max ((11 / 10 : ℝ) * L) (B + (1 / 2 : ℝ) - 2 * lam)
  set R : ℝ := max ((4 / 3 : ℝ) * L) (B - (3 / 2 : ℝ))
  have hRgeFourThirds : (4 / 3 : ℝ) * L ≤ R := le_max_left _ _
  have hRpos : 0 < R := by linarith
  have hrPos : 0 < r := lt_trans hRpos hrGtR
  have hLpos : 0 < L := by linarith
  have hLogRGe : (4 / 5 : ℝ) + 2 * binLog L ≤ 2 * binLog r := by
    have hGe : (4 / 3 : ℝ) * L ≤ r := le_of_lt (lt_of_le_of_lt hRgeFourThirds hrGtR)
    have hMono := binLog_mono (by positivity) hGe
    rw [binLog_mul (by norm_num) hLpos] at hMono
    linarith [two_mul_binLog_four_thirds_ge]
  have hBge : L - (3 / 10 : ℝ) ≤ B := by
    linarith [two_mul_binLog_le_add_three_tenths (by linarith : (5 / 2 : ℝ) ≤ L)]
  have hBsubPos : 0 < B - (13 / 10 : ℝ) := by linarith
  have hLamLeL : lam ≤ (B - (13 / 10 : ℝ)) / ((4 / 3 : ℝ) * L) :=
    le_trans (div_le_div_of_nonneg_right (by linarith) (le_of_lt hrPos))
      (div_le_div_of_nonneg_left (le_of_lt hBsubPos) (by positivity)
        (le_of_lt (lt_of_le_of_lt hRgeFourThirds hrGtR)))
  have hTauGe : (11 / 10 : ℝ) * L ≤ tau := le_max_left _ _
  rcases max_choice ((11 / 10 : ℝ) * L) (B + (1 / 2 : ℝ) - 2 * lam) with hTauL | hTauR
  · have hTauEq : tau = (11 / 10 : ℝ) * L := hTauL
    have hBupper : B + (1 / 2 : ℝ) - 2 * lam ≤ (11 / 10 : ℝ) * L :=
      le_trans (le_max_right _ _) (le_of_eq hTauL)
    have hLin := linear_B_upper_of_tau_le hLpos (by norm_num : (0 : ℝ) < 4 / 3)
      (show B + (1 / 2 : ℝ) - (11 / 10 : ℝ) * L ≤ 2 * ((B - (13 / 10 : ℝ)) / ((4 / 3 : ℝ) * L))
        by linarith)
    have hLleEight : L ≤ 8 := by
      rcases B_four_piece_lower (by linarith : (5 / 2 : ℝ) ≤ L) with
        ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, hHi, _⟩ | ⟨hLo, hBlow⟩
      · linarith
      · linarith
      · linarith
      · exact hHi
      · exfalso
        have hM := mul_le_mul_of_nonneg_left hBlow (by linarith : 0 ≤ (4 / 3 : ℝ) * L - 2)
        nlinarith only [hLo, hM, hLin]
    have hPoly : (11 / 10 : ℝ) * L ^ 2 - 2 * L ≤ (L - (3 / 2 : ℝ)) * B := by
      rcases B_four_piece_lower (by linarith : (5 / 2 : ℝ) ≤ L) with
        ⟨hHi, hBlow⟩ | ⟨hLo, hHi, hBlow⟩ | ⟨hLo, hHi, hBlow⟩ | ⟨hLo, hHi, hBlow⟩ | ⟨hLo, _⟩
      · have hM := mul_le_mul_of_nonneg_left hBlow (by linarith : 0 ≤ L - (3 / 2 : ℝ))
        nlinarith only [hL, hHi, hM]
      · have hM := mul_le_mul_of_nonneg_left hBlow (by linarith : 0 ≤ L - (3 / 2 : ℝ))
        nlinarith only [hLo, hHi, hM]
      · have hM := mul_le_mul_of_nonneg_left hBlow (by linarith : 0 ≤ L - (3 / 2 : ℝ))
        nlinarith only [hLo, hHi, hM]
      · have hM := mul_le_mul_of_nonneg_left hBlow (by linarith : 0 ≤ L - (3 / 2 : ℝ))
        nlinarith only [hLo, hHi, hM]
      · exfalso
        have hU := two_binLog_le_of_anchor_le (by norm_num : (0 : ℝ) < 8) hLo
        rw [binLog_eight] at hU
        have hBlow : (1311 / 800 : ℝ) * L - (311 / 100 : ℝ) ≤ B := by linarith
        have hM := mul_le_mul_of_nonneg_left hBlow (by linarith : 0 ≤ (4 / 3 : ℝ) * L - 2)
        nlinarith only [hLo, hM, hLin]
    have hStep : (11 / 10 : ℝ) * L + 2 / ((11 / 10 : ℝ) * L) + 1 +
        2 * ((B - (13 / 10 : ℝ)) / ((4 / 3 : ℝ) * L)) ≤ B + 3 := by
      rw [← sub_nonneg]
      have hId : (B + 3) - ((11 / 10 : ℝ) * L + 2 / ((11 / 10 : ℝ) * L) + 1 +
          2 * ((B - (13 / 10 : ℝ)) / ((4 / 3 : ℝ) * L))) =
          ((L - (3 / 2 : ℝ)) * B - ((11 / 10 : ℝ) * L ^ 2 - 2 * L) + (29 / 220 : ℝ)) / L := by
        field_simp [ne_of_gt hLpos]
        ring
      rw [hId]
      exact div_nonneg (by linarith) (le_of_lt hLpos)
    rw [hTauEq]
    linarith
  · have hTauEq : tau = B + (1 / 2 : ℝ) - 2 * lam := hTauR
    have hTauPos' : (363 / 100 : ℝ) ≤ B + (1 / 2 : ℝ) - 2 * lam := by linarith
    have hTwoTau : 2 / (B + (1 / 2 : ℝ) - 2 * lam) ≤ (200 / 363 : ℝ) := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    rw [hTauEq]
    linarith

/-- Piecewise lower bound on `B = 2 * L - 2 * binLog L` around anchor `8`:
for `L > 0`, either `L ≤ 8` and `(164 / 100) * L - (312 / 100) ≤ 2 * L - 2 * binLog L`,
or `8 ≤ L` and `(1311 / 800) * L - (311 / 100) ≤ 2 * L - 2 * binLog L`. -/
theorem B_lower_around_eight {L : ℝ} (hLpos : 0 < L) :
    (L ≤ 8 ∧ (164 / 100 : ℝ) * L - (312 / 100 : ℝ) ≤ 2 * L - 2 * binLog L) ∨
    (8 ≤ L ∧ (1311 / 800 : ℝ) * L - (311 / 100 : ℝ) ≤ 2 * L - 2 * binLog L) := by
  by_cases hLe : L ≤ 8
  · left
    refine ⟨hLe, ?_⟩
    have hU := two_binLog_le_of_le_anchor hLpos hLe
    rw [binLog_eight] at hU
    linarith
  · right
    have hGe : 8 ≤ L := by linarith
    refine ⟨hGe, ?_⟩
    have hU := two_binLog_le_of_anchor_le (by norm_num : (0 : ℝ) < 8) hGe
    rw [binLog_eight] at hU
    linarith

/-- Helper 1 for Branch 1a (`2 * tau ≤ r`, opaque `B, lam, tau`). -/
theorem uniform_branch_one_a_ge_two_tau {L r B lam tau : ℝ}
    (hL : (33 / 10 : ℝ) ≤ L) (hLhi : L ≤ 16)
    (hB : B = 2 * L - 2 * binLog L)
    (hLam : lam = (2 * L - (1 / 2 : ℝ) - 2 * binLog r) / r)
    (hTauGe : (11 / 10 : ℝ) * L ≤ tau)
    (hTauGeB : B + (1 / 2 : ℝ) - 2 * lam ≤ tau)
    (hGeTwoTau : 2 * tau ≤ r) :
    2 * L + (3 / 2 : ℝ) - 2 * binLog r + (r - 1) * min (4 / r) (2 / tau) ≤ B + 3 := by
  have hLpos : 0 < L := by linarith
  have hrGeElevenFifths : (11 / 5 : ℝ) * L ≤ r := by linarith
  have hrPos : 0 < r := by linarith
  have hBge : L - (3 / 10 : ℝ) ≤ B := by
    rw [hB]; linarith [two_mul_binLog_le_add_three_tenths (by linarith : (5 / 2 : ℝ) ≤ L)]
  have hMinLe : (r - 1) * min (4 / r) (2 / tau) ≤ 4 - 4 / r := by
    have hM : min (4 / r) (2 / tau) ≤ 4 / r := min_le_left _ _
    have hMul := mul_le_mul_of_nonneg_left hM (by linarith : 0 ≤ r - 1)
    have hEq : (r - 1) * (4 / r) = 4 - 4 / r := by
      field_simp [ne_of_gt hrPos]
    linarith
  by_cases hrPieceOne : r ≤ (47 / 20 : ℝ) * L
  · have hLogR := binLog_mono (by positivity) hrGeElevenFifths
    rw [binLog_mul (by norm_num) hLpos] at hLogR
    have hLogREleven : (34 / 15 : ℝ) + 2 * binLog L ≤ 2 * binLog r := by
      linarith [two_mul_binLog_eleven_fifths_ge]
    have hLamEleven : lam ≤ (B - (41 / 15 : ℝ)) / ((11 / 5 : ℝ) * L) := by
      rw [hLam]
      exact le_trans (div_le_div_of_nonneg_right (by linarith) (le_of_lt hrPos))
        (div_le_div_of_nonneg_left (by linarith) (by positivity) hrGeElevenFifths)
    have hLinB := linear_B_upper_of_tau_le hLpos (by norm_num : (0 : ℝ) < 11 / 5)
      (show B + (1 / 2 : ℝ) - (47 / 40 : ℝ) * L ≤ 2 * ((B - (41 / 15 : ℝ)) / ((11 / 5 : ℝ) * L))
        by linarith)
    have hLle : L ≤ (37 / 5 : ℝ) := by
      rcases B_lower_around_eight hLpos with ⟨hLeE, hBlow⟩ | ⟨hGeE, hBlow⟩
      · rw [← hB] at hBlow
        have hM := mul_le_mul_of_nonneg_left hBlow (by linarith : 0 ≤ (11 / 5 : ℝ) * L - 2)
        nlinarith
      · exfalso
        rw [← hB] at hBlow
        have hM := mul_le_mul_of_nonneg_left hBlow (by linarith : 0 ≤ (11 / 5 : ℝ) * L - 2)
        nlinarith
    have hAnc := neg_two_binLog_le_of_anchor_le (by positivity : 0 < (11 / 5 : ℝ) * L) hrGeElevenFifths
    rw [binLog_mul (by norm_num) hLpos] at hAnc
    have hSplit : (288 / 100 : ℝ) * ((11 / 5 : ℝ) * L / r - 1) - 4 / r =
        ((1584 / 250 : ℝ) * L - 4) / r - (288 / 100 : ℝ) := by
      rw [mul_sub, ← mul_div_assoc, sub_right_comm, ← sub_div]
      ring
    have hFracLe : ((1584 / 250 : ℝ) * L - 4) / r ≤ (288 / 100 : ℝ) - (100 / 407 : ℝ) := by
      rw [div_le_iff₀ hrPos]; linarith
    have hEleven := two_mul_binLog_eleven_fifths_ge
    linarith
  · by_cases hrPieceTwo : r ≤ (11 / 4 : ℝ) * L
    · have hFiveHalves := two_mul_binLog_five_halves_ge
      by_cases hrMid : r ≤ (5 / 2 : ℝ) * L
      · have hAnc := neg_two_binLog_le_of_le_anchor hrPos hrMid
        rw [binLog_mul (by norm_num) hLpos] at hAnc
        have hRatio : (5 / 2 : ℝ) * L / r - 1 ≤ (3 / 47 : ℝ) := by
          rw [sub_le_iff_le_add, div_le_iff₀ hrPos]; linarith
        have hFourR : (1 / 10 : ℝ) ≤ 4 / r := by
          rw [le_div_iff₀ hrPos]; linarith
        linarith
      · have hAnc := neg_two_binLog_le_of_anchor_le (by positivity : 0 < (5 / 2 : ℝ) * L)
          (by linarith : (5 / 2 : ℝ) * L ≤ r)
        rw [binLog_mul (by norm_num) hLpos] at hAnc
        have hRatio : (5 / 2 : ℝ) * L / r - 1 ≤ 0 := by
          have : (5 / 2 : ℝ) * L / r ≤ 1 := (div_le_one hrPos).mpr (by linarith)
          linarith
        linarith [show (0 : ℝ) ≤ 4 / r by positivity]
    · by_cases hrPieceThree : r ≤ (69 / 20 : ℝ) * L
      · have hThreeLog := two_mul_binLog_three_ge
        by_cases hrThreeL : r ≤ 3 * L
        · have hAnc := neg_two_binLog_le_of_le_anchor hrPos hrThreeL
          rw [binLog_mul (by norm_num) hLpos] at hAnc
          have hRatio : 3 * L / r - 1 ≤ (1 / 11 : ℝ) := by
            rw [sub_le_iff_le_add, div_le_iff₀ hrPos]; linarith
          linarith [show (0 : ℝ) ≤ 4 / r by positivity]
        · have hAnc := neg_two_binLog_le_of_anchor_le (by positivity : 0 < 3 * L)
            (by linarith : 3 * L ≤ r)
          rw [binLog_mul (by norm_num) hLpos] at hAnc
          have hRatio : 3 * L / r - 1 ≤ 0 := by
            have : 3 * L / r ≤ 1 := (div_le_one hrPos).mpr (by linarith)
            linarith
          linarith [show (0 : ℝ) ≤ 4 / r by positivity]
      · by_cases hrFourL : r ≤ 4 * L
        · have hAnc := neg_two_binLog_le_of_le_anchor hrPos hrFourL
          rw [binLog_mul (by norm_num) hLpos, binLog_four] at hAnc
          have hRatio : 4 * L / r - 1 ≤ (11 / 69 : ℝ) := by
            rw [sub_le_iff_le_add, div_le_iff₀ hrPos]; linarith
          linarith [show (0 : ℝ) ≤ 4 / r by positivity]
        · have hMono := binLog_mono (by positivity : 0 < 4 * L) (by linarith : 4 * L ≤ r)
          rw [binLog_mul (by norm_num) hLpos, binLog_four] at hMono
          linarith [show (0 : ℝ) ≤ 4 / r by positivity]

/-- Helper 2b for Branch 1a (`tau ≤ r < 2 * tau` and `(5 / 4) * L < tau ≤ 2 * L`). -/
theorem uniform_branch_one_a_large_tau {L r B tau u : ℝ}
    (hLpos : 0 < L) (hTauPos : 0 < tau)
    (hB : B = 2 * L - 2 * binLog L)
    (hHu : 2 * u - 2 * binLog u ≤ 2)
    (hMinLe : (r - 1) * min (4 / r) (2 / tau) ≤ 2 * u - 2 / tau)
    (hSplitLogR : -2 * binLog r = -2 * binLog tau - 2 * binLog u)
    (hTauGtQuarter : (5 / 4 : ℝ) * L < tau)
    (hTauLeTwoL : tau ≤ 2 * L) :
    2 * L + (3 / 2 : ℝ) - 2 * binLog r + (r - 1) * min (4 / r) (2 / tau) ≤ B + 3 := by
  by_cases hTauC : tau ≤ (43 / 25 : ℝ) * L
  · have hThreeHalves := two_mul_binLog_three_halves_ge
    by_cases hTauMid : tau ≤ (3 / 2 : ℝ) * L
    · have hAnc := neg_two_binLog_le_of_le_anchor hTauPos hTauMid
      rw [binLog_mul (by norm_num) hLpos] at hAnc
      have hRatioLe : (3 / 2 : ℝ) * L / tau - 1 ≤ (1 / 5 : ℝ) := by
        rw [sub_le_iff_le_add, div_le_iff₀ hTauPos]; linarith
      linarith [show (0 : ℝ) ≤ 2 / tau by positivity]
    · have hAnc := neg_two_binLog_le_of_anchor_le (by positivity : 0 < (3 / 2 : ℝ) * L)
        (by linarith : (3 / 2 : ℝ) * L ≤ tau)
      rw [binLog_mul (by norm_num) hLpos] at hAnc
      have hRatioNonpos : (3 / 2 : ℝ) * L / tau - 1 ≤ 0 := by
        have : (3 / 2 : ℝ) * L / tau ≤ 1 := (div_le_one hTauPos).mpr (by linarith)
        linarith
      linarith [show (0 : ℝ) ≤ 2 / tau by positivity]
  · have hAnc := neg_two_binLog_le_of_le_anchor hTauPos hTauLeTwoL
    rw [binLog_mul (by norm_num) hLpos, binLog_two] at hAnc
    have hRatioLe : 2 * L / tau - 1 ≤ (7 / 43 : ℝ) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hTauPos]; linarith
    linarith [show (0 : ℝ) ≤ 2 / tau by positivity]

/-- Helper 2 for Branch 1a (`r < 2 * tau`, opaque `B, lam, tau`). -/
theorem uniform_branch_one_a_lt_two_tau {L r B lam tau : ℝ}
    (hL : (33 / 10 : ℝ) ≤ L) (hLhi : L ≤ 16)
    (hrGtFourThirds : (4 / 3 : ℝ) * L < r)
    (hB : B = 2 * L - 2 * binLog L)
    (hLam : lam = (2 * L - (1 / 2 : ℝ) - 2 * binLog r) / r)
    (hTauGe : (11 / 10 : ℝ) * L ≤ tau)
    (hTauGeB : B + (1 / 2 : ℝ) - 2 * lam ≤ tau)
    (hTauLeTwoL : tau ≤ 2 * L)
    (hLtTwoTau : r < 2 * tau) :
    2 * L + (3 / 2 : ℝ) - 2 * binLog r + (r - 1) * min (4 / r) (2 / tau) ≤ B + 3 := by
  have _ := hLhi
  have hLpos : 0 < L := by linarith
  have hrPos : 0 < r := by linarith
  have hTauPos : 0 < tau := by linarith
  have hBge : L - (3 / 10 : ℝ) ≤ B := by
    rw [hB]; linarith [two_mul_binLog_le_add_three_tenths (by linarith : (5 / 2 : ℝ) ≤ L)]
  have hLogRGeFourThirds : (4 / 5 : ℝ) + 2 * binLog L ≤ 2 * binLog r := by
    have hMono := binLog_mono (by positivity) (le_of_lt hrGtFourThirds)
    rw [binLog_mul (by norm_num) hLpos] at hMono
    linarith [two_mul_binLog_four_thirds_ge]
  have hLamLeFourThirds : lam ≤ (B - (13 / 10 : ℝ)) / ((4 / 3 : ℝ) * L) := by
    rw [hLam]
    exact le_trans (div_le_div_of_nonneg_right (by linarith) (le_of_lt hrPos))
      (div_le_div_of_nonneg_left (by linarith) (by positivity) (le_of_lt hrGtFourThirds))
  by_cases hrLtTau : r < tau
  · have hMinTwo : (r - 1) * min (4 / r) (2 / tau) ≤ 2 := by
      have hM : min (4 / r) (2 / tau) ≤ 2 / tau := min_le_right _ _
      have hMul := mul_le_mul_of_nonneg_left hM (by linarith : 0 ≤ r - 1)
      have hLt : (r - 1) * (2 / tau) ≤ 2 := by
        rw [mul_div_assoc', div_le_iff₀ hTauPos]; linarith
      linarith
    linarith
  · set u : ℝ := r / tau
    have huPos : 0 < u := div_pos hrPos hTauPos
    have huOne : 1 ≤ u := by rw [one_le_div hTauPos]; linarith
    have huTwo : u ≤ 2 := by rw [div_le_iff₀ hTauPos]; linarith
    have hHu := two_mul_sub_two_binLog_le_two huOne huTwo
    have hEqR : r = tau * u := by
      change r = tau * (r / tau)
      rw [mul_div_cancel₀ r (ne_of_gt hTauPos)]
    have hMinLe : (r - 1) * min (4 / r) (2 / tau) ≤ 2 * u - 2 / tau := by
      have hM : min (4 / r) (2 / tau) ≤ 2 / tau := min_le_right _ _
      have hMul := mul_le_mul_of_nonneg_left hM (by linarith : 0 ≤ r - 1)
      have hEq : (r - 1) * (2 / tau) = 2 * u - 2 / tau := by
        rw [sub_mul, one_mul, mul_div_left_comm, show r / tau = u from rfl]
      linarith
    have hSplitLogR : -2 * binLog r = -2 * binLog tau - 2 * binLog u := by
      rw [hEqR, binLog_mul hTauPos huPos]; ring
    by_cases hTauQuarter : tau ≤ (5 / 4 : ℝ) * L
    · have hLinQuarter := linear_B_upper_of_tau_le hLpos (by norm_num : (0 : ℝ) < 4 / 3)
        (show B + (1 / 2 : ℝ) - (5 / 4 : ℝ) * L ≤ 2 * ((B - (13 / 10 : ℝ)) / ((4 / 3 : ℝ) * L))
          by linarith)
      have hLleQuarter : L ≤ (58 / 5 : ℝ) := by
        rcases B_lower_around_eight hLpos with ⟨hLeE, _⟩ | ⟨hGeE, hBlow⟩
        · linarith
        · rw [← hB] at hBlow
          have hM := mul_le_mul_of_nonneg_left hBlow (by linarith : 0 ≤ (4 / 3 : ℝ) * L - 2)
          nlinarith only [hGeE, hLhi, hM, hLinQuarter]
      have hTwoDivTauQuarter : (4 / 29 : ℝ) ≤ 2 / tau := by
        rw [le_div_iff₀ hTauPos]; linarith
      by_cases huSmall : u ≤ (19 / 10 : ℝ)
      · have huLow : (16 / 15 : ℝ) ≤ u := by
          change (16 / 15 : ℝ) ≤ r / tau
          rw [le_div_iff₀ hTauPos]; linarith
        have hHuTight := two_mul_sub_two_binLog_le_forty_nine_twenty_fifths huLow huSmall
        by_cases hTauSub : tau ≤ (57 / 50 : ℝ) * L
        · have hLinSub := linear_B_upper_of_tau_le hLpos (by norm_num : (0 : ℝ) < 4 / 3)
            (show B + (1 / 2 : ℝ) - (57 / 50 : ℝ) * L ≤
              2 * ((B - (13 / 10 : ℝ)) / ((4 / 3 : ℝ) * L)) by linarith)
          have hLleSub : L ≤ (87 / 10 : ℝ) := by
            rcases B_lower_around_eight hLpos with ⟨hLeE, _⟩ | ⟨hGeE, hBlow⟩
            · linarith
            · rw [← hB] at hBlow
              have hM := mul_le_mul_of_nonneg_left hBlow (by linarith : 0 ≤ (4 / 3 : ℝ) * L - 2)
              nlinarith only [hGeE, hLhi, hM, hLinSub]
          have hTwoDivTauSub : (1 / 5 : ℝ) ≤ 2 / tau := by
            rw [le_div_iff₀ hTauPos]; linarith
          have hAnc := neg_two_binLog_le_of_anchor_le hLpos (by linarith : L ≤ tau)
          have hRatio : L / tau - 1 ≤ -(1 / 11 : ℝ) := by
            have : L / tau ≤ (10 / 11 : ℝ) := by rw [div_le_iff₀ hTauPos]; linarith
            linarith
          linarith
        · have hAnc := neg_two_binLog_le_of_anchor_le hLpos (by linarith : L ≤ tau)
          have hRatio : L / tau - 1 ≤ -(7 / 57 : ℝ) := by
            have : L / tau ≤ (50 / 57 : ℝ) := by rw [div_le_iff₀ hTauPos]; linarith
            linarith
          linarith
      · have hrGeTwoL : 2 * L ≤ r := by
          have hM := mul_le_mul (by linarith : (11 / 10 : ℝ) * L ≤ tau)
            (by linarith : (19 / 10 : ℝ) ≤ u) (by norm_num) (le_of_lt hTauPos)
          linarith [hEqR, hM]
        have hLogRTwoL : 2 + 2 * binLog L ≤ 2 * binLog r := by
          have hM := binLog_mono (by positivity : 0 < 2 * L) hrGeTwoL
          rw [binLog_mul (by norm_num) hLpos, binLog_two] at hM; linarith
        have hLamTwoL : lam ≤ (B - (5 / 2 : ℝ)) / (2 * L) := by
          rw [hLam]
          exact le_trans (div_le_div_of_nonneg_right (by linarith) (le_of_lt hrPos))
            (div_le_div_of_nonneg_left (by linarith) (by positivity) hrGeTwoL)
        by_cases hTauOneOneSix : tau ≤ (29 / 25 : ℝ) * L
        · by_cases hTauOneOneTwo : tau ≤ (28 / 25 : ℝ) * L
          · have hLinA := linear_B_upper_of_tau_le hLpos (by norm_num : (0 : ℝ) < 2)
              (show B + (1 / 2 : ℝ) - (28 / 25 : ℝ) * L ≤ 2 * ((B - (5 / 2 : ℝ)) / (2 * L))
                by linarith)
            have hLleA : L ≤ (33 / 5 : ℝ) := by
              rcases B_lower_around_eight hLpos with ⟨hLeE, hBlow⟩ | ⟨hGeE, hBlow⟩
              · rw [← hB] at hBlow
                have hM := mul_le_mul_of_nonneg_left hBlow (by linarith : 0 ≤ 2 * L - 2)
                nlinarith only [hL, hLeE, hM, hLinA]
              · exfalso
                rw [← hB] at hBlow
                have hM := mul_le_mul_of_nonneg_left hBlow (by linarith : 0 ≤ 2 * L - 2)
                nlinarith only [hGeE, hLhi, hM, hLinA]
            have hTwoDivTauA : (250 / 924 : ℝ) ≤ 2 / tau := by
              rw [le_div_iff₀ hTauPos]; linarith
            have hAnc := neg_two_binLog_le_of_anchor_le hLpos (by linarith : L ≤ tau)
            have hRatio : L / tau - 1 ≤ -(1 / 11 : ℝ) := by
              have : L / tau ≤ (10 / 11 : ℝ) := by rw [div_le_iff₀ hTauPos]; linarith
              linarith
            linarith
          · have hLinB := linear_B_upper_of_tau_le hLpos (by norm_num : (0 : ℝ) < 2)
              (show B + (1 / 2 : ℝ) - (29 / 25 : ℝ) * L ≤ 2 * ((B - (5 / 2 : ℝ)) / (2 * L))
                by linarith)
            have hLleB : L ≤ (73 / 10 : ℝ) := by
              rcases B_lower_around_eight hLpos with ⟨hLeE, hBlow⟩ | ⟨hGeE, hBlow⟩
              · rw [← hB] at hBlow
                have hM := mul_le_mul_of_nonneg_left hBlow (by linarith : 0 ≤ 2 * L - 2)
                nlinarith only [hL, hLeE, hM, hLinB]
              · exfalso
                rw [← hB] at hBlow
                have hM := mul_le_mul_of_nonneg_left hBlow (by linarith : 0 ≤ 2 * L - 2)
                nlinarith only [hGeE, hLhi, hM, hLinB]
            have hTwoDivTauB : (4 / 17 : ℝ) ≤ 2 / tau := by
              rw [le_div_iff₀ hTauPos]; linarith
            have hAnc := neg_two_binLog_le_of_anchor_le hLpos (by linarith : L ≤ tau)
            have hRatio : L / tau - 1 ≤ -(3 / 28 : ℝ) := by
              have : L / tau ≤ (25 / 28 : ℝ) := by rw [div_le_iff₀ hTauPos]; linarith
              linarith
            linarith
        · have hAnc := neg_two_binLog_le_of_anchor_le hLpos (by linarith : L ≤ tau)
          have hRatio : L / tau - 1 ≤ -(4 / 29 : ℝ) := by
            have : L / tau ≤ (25 / 29 : ℝ) := by rw [div_le_iff₀ hTauPos]; linarith
            linarith
          linarith
    · exact uniform_branch_one_a_large_tau hLpos hTauPos hB hHu hMinLe hSplitLogR
        (lt_of_not_ge hTauQuarter) hTauLeTwoL

/-- Branch 1a algebraic inequality for `33 / 10 ≤ L ≤ 16`, `r > R`, and `2 * binLog r ≤ 2 * L - 2`:
`2 * L + 3 / 2 - 2 * binLog r + (r - 1) * min (4 / r) (2 / tau) ≤ B + 3`. -/
theorem uniform_branch_one_a_le {L r : ℝ} (hL : (33 / 10 : ℝ) ≤ L) (hLhi : L ≤ 16)
    (hrGtR : max ((4 / 3 : ℝ) * L) (2 * L - 2 * binLog L - (3 / 2 : ℝ)) < r)
    (hrHalfN : 2 * binLog r ≤ 2 * L - 2) :
    let B := 2 * L - 2 * binLog L
    let lam := (2 * L - (1 / 2 : ℝ) - 2 * binLog r) / r
    let tau := max ((11 / 10 : ℝ) * L) (B + (1 / 2 : ℝ) - 2 * lam)
    2 * L + (3 / 2 : ℝ) - 2 * binLog r + (r - 1) * min (4 / r) (2 / tau) ≤ B + 3 := by
  dsimp only
  have hrGtFourThirds : (4 / 3 : ℝ) * L < r := lt_of_le_of_lt (le_max_left _ _) hrGtR
  have hrPos : 0 < r := by linarith
  have hLamNonneg : 0 ≤ (2 * L - (1 / 2 : ℝ) - 2 * binLog r) / r :=
    div_nonneg (by linarith) (le_of_lt hrPos)
  have hTwoLogLGe : (17 / 5 : ℝ) ≤ 2 * binLog L := by
    have hMono := binLog_mono (by norm_num : (0 : ℝ) < 33 / 10) hL
    linarith [two_mul_binLog_thirty_three_tenths_ge]
  set B : ℝ := 2 * L - 2 * binLog L
  set lam : ℝ := (2 * L - (1 / 2 : ℝ) - 2 * binLog r) / r
  set tau : ℝ := max ((11 / 10 : ℝ) * L) (B + (1 / 2 : ℝ) - 2 * lam)
  have hTauGe : (11 / 10 : ℝ) * L ≤ tau := le_max_left _ _
  have hTauGeB : B + (1 / 2 : ℝ) - 2 * lam ≤ tau := le_max_right _ _
  have hTauLeTwoL : tau ≤ 2 * L := max_le (by linarith) (by linarith)
  rcases le_or_gt (2 * tau) r with hGe | hLt
  · exact uniform_branch_one_a_ge_two_tau hL hLhi rfl rfl hTauGe hTauGeB hGe
  · exact uniform_branch_one_a_lt_two_tau hL hLhi hrGtFourThirds rfl rfl hTauGe hTauGeB
      hTauLeTwoL hLt

/-- All four branches of the Candidate-B direct-finish shortcut for **`L ≥ 16`** (`n ≥ 65536`),
proving the asymptotic `+ (3 / 2) + 6 log₂ L / L` bound without `max` thresholds. -/
theorem asymptotic_all_branches_le {L : ℝ} (hL : 16 ≤ L) :
    let B := 2 * L - 2 * binLog L
    let R := B - (3 / 2 : ℝ)
    let target := B + (3 / 2 : ℝ) + 6 * binLog L / L
    (∀ rNat : ℕ, 2 ≤ rNat → (rNat : ℝ) ≤ R →
      (rNat : ℝ) + 1 + (2 * L - (1 / 2 : ℝ) - 2 * binLog (rNat : ℝ)) / (rNat : ℝ) ≤ target) ∧
    (∀ r : ℝ, R < r → 2 * binLog r ≤ 2 * L - 2 →
      let lam := (2 * L - (1 / 2 : ℝ) - 2 * binLog r) / r
      let tau := B + (1 / 2 : ℝ) - 2 * lam
      (4 + 2 * lam ≤ target) ∧
      (tau + 2 / tau + 1 + 2 * lam ≤ target) ∧
      (2 * L + (3 / 2 : ℝ) - 2 * binLog r + (r - 1) * min (4 / r) (2 / tau) ≤ target)) := by
  dsimp only
  set B : ℝ := 2 * L - 2 * binLog L with hBdef
  set R : ℝ := B - (3 / 2 : ℝ) with hRdef
  set target : ℝ := B + (3 / 2 : ℝ) + 6 * binLog L / L with hTargetDef
  have hLpos : 0 < L := by linarith
  have hLogLGeFour : 4 ≤ binLog L := by
    rw [← binLog_sixteen]
    exact binLog_mono (by norm_num) hL
  have hFourLogLeL : 4 * binLog L ≤ L := four_mul_binLog_le_of_sixteen_le hL
  have hBge : (3 / 2 : ℝ) * L ≤ B := by linarith [hBdef]
  have hRge : (3 / 2 : ℝ) * L - (3 / 2 : ℝ) ≤ R := by linarith [hRdef]
  have hRgeL : (7 / 5 : ℝ) * L ≤ R := by linarith
  have hRgeVal : (45 / 2 : ℝ) ≤ R := by linarith
  have hRpos : 0 < R := by linarith
  have hTargetGe : B + (3 / 2 : ℝ) ≤ target := by
    have : 0 ≤ 6 * binLog L / L := by positivity
    linarith [hTargetDef]
  refine ⟨?_, ?_⟩
  · intro rNat hrTwo hrLeR
    have hrPos : (0 : ℝ) < (rNat : ℝ) := by exact_mod_cast (by omega : 0 < rNat)
    rcases eq_or_lt_of_le hrTwo with rfl | hrGtTwo
    · push_cast; rw [binLog_two]; linarith
    · have hrThree : (3 : ℝ) ≤ (rNat : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hrGtTwo)
      by_cases hrLeL : (rNat : ℝ) ≤ L
      · have hLogGe : (1 : ℝ) ≤ binLog (rNat : ℝ) := by
          rw [← binLog_two]; exact binLog_mono (by norm_num) (by linarith)
        have hNum : (2 * L - (1 / 2 : ℝ) - 2 * binLog (rNat : ℝ)) / (rNat : ℝ) ≤
            (2 * L) / (rNat : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) (le_of_lt hrPos)
        have hConv := convex_linear_add_inv (a := 1) (b := 2 * L)
          (tLow := 3) (tHigh := L) (t := (rNat : ℝ)) (by norm_num) (by linarith) hrThree hrLeL
        have hEndR : 1 * L + 2 * L / L = L + 2 := by
          rw [mul_div_cancel_right₀ _ (ne_of_gt hLpos)]; ring
        rw [hEndR] at hConv
        rcases max_choice (1 * (3 : ℝ) + 2 * L / 3) (L + 2) with hM | hM <;>
          (rw [hM] at hConv; linarith)
      · push Not at hrLeL
        have hLogGeL : 2 * binLog L ≤ 2 * binLog (rNat : ℝ) := by
          have := binLog_mono hLpos (le_of_lt hrLeL); linarith
        have hNum : (2 * L - (1 / 2 : ℝ) - 2 * binLog (rNat : ℝ)) / (rNat : ℝ) ≤
            (B - (1 / 2 : ℝ)) / (rNat : ℝ) :=
          div_le_div_of_nonneg_right (by linarith [hBdef]) (le_of_lt hrPos)
        have hConv := convex_linear_add_inv (a := 1) (b := B - (1 / 2 : ℝ))
          (tLow := L) (tHigh := R) (t := (rNat : ℝ))
          hLpos (by linarith) (le_of_lt hrLeL) hrLeR
        rcases max_choice (1 * L + (B - (1 / 2 : ℝ)) / L)
            (1 * R + (B - (1 / 2 : ℝ)) / R) with hML | hMR
        · rw [hML] at hConv
          have hDivTwo : (B - (1 / 2 : ℝ)) / L ≤ 2 := by
            rw [div_le_iff₀ hLpos]; linarith [hBdef]
          linarith
        · rw [hMR] at hConv
          have hId : 1 * R + (B - (1 / 2 : ℝ)) / R = R + 1 + 1 / R := by
            have hEqNum : B - (1 / 2 : ℝ) = R + 1 := by linarith [hRdef]
            rw [hEqNum, add_div, div_self (ne_of_gt hRpos)]
            ring
          have hInvLe : 1 / R ≤ 1 := by
            rw [div_le_one hRpos]; linarith
          linarith [hRdef]
  · intro r hrGtR hrHalfN
    set lam : ℝ := (2 * L - (1 / 2 : ℝ) - 2 * binLog r) / r with hLamDef
    set tau : ℝ := B + (1 / 2 : ℝ) - 2 * lam with hTauDef
    have hrPos : 0 < r := by linarith
    have hLamNonneg : 0 ≤ lam := div_nonneg (by linarith) (le_of_lt hrPos)
    have hLogGeL : 2 * binLog L ≤ 2 * binLog r := by
      have := binLog_mono hLpos (by linarith : L ≤ r); linarith
    have hLamLe : lam ≤ (47 / 45 : ℝ) := by
      have hOne : lam ≤ (B - (1 / 2 : ℝ)) / R := by
        rw [hLamDef]
        exact le_trans (div_le_div_of_nonneg_right (by linarith [hBdef]) (le_of_lt hrPos))
          (div_le_div_of_nonneg_left (by linarith) hRpos (le_of_lt hrGtR))
      have hTwo : (B - (1 / 2 : ℝ)) / R = 1 + 1 / R := by
        have hEqNum : B - (1 / 2 : ℝ) = R + 1 := by linarith [hRdef]
        rw [hEqNum, add_div, div_self (ne_of_gt hRpos)]
      have hThree : 1 / R ≤ (2 / 45 : ℝ) := by
        rw [div_le_iff₀ hRpos]; linarith
      linarith
    have hTauGeL : (7 / 5 : ℝ) * L ≤ tau := by linarith [hTauDef]
    have hTauPos : 0 < tau := by linarith
    have hTauLeTwoL : tau ≤ 2 * L := by linarith [hTauDef, hBdef]
    refine ⟨by linarith, ?_, ?_⟩
    · have hTwoTau : 2 / tau ≤ 6 * binLog L / L := by
        rw [div_le_div_iff₀ hTauPos hLpos]
        nlinarith only [hLpos, hLogLGeFour, hTauGeL]
      linarith [hTauDef, hTargetDef]
    · have hNegLogTau : -2 * binLog tau ≤ -2 - 2 * binLog L + 5 * binLog L / L := by
        have hAnc := neg_two_binLog_le_of_le_anchor hTauPos hTauLeTwoL
        rw [binLog_mul (by norm_num) hLpos, binLog_two] at hAnc
        have hDiffUp : 2 * L - tau ≤ (12 / 5 : ℝ) * binLog L := by linarith [hTauDef, hBdef]
        have hRatio : (289 / 100 : ℝ) * (2 * L / tau - 1) ≤ 5 * binLog L / L := by
          have hSub : 2 * L / tau - 1 = (2 * L - tau) / tau := by
            rw [sub_div, div_self (ne_of_gt hTauPos)]
          rw [hSub]
          have hStepA : (2 * L - tau) / tau ≤ ((12 / 5 : ℝ) * binLog L) / ((7 / 5 : ℝ) * L) :=
            le_trans (div_le_div_of_nonneg_right hDiffUp (le_of_lt hTauPos))
              (div_le_div_of_nonneg_left (by positivity) (by positivity) hTauGeL)
          have hSimp : ((12 / 5 : ℝ) * binLog L) / ((7 / 5 : ℝ) * L) =
              (12 / 7 : ℝ) * (binLog L / L) := by
            field_simp [ne_of_gt hLpos]
          rw [hSimp] at hStepA
          have hMul := mul_le_mul_of_nonneg_left hStepA (by norm_num : (0 : ℝ) ≤ 289 / 100)
          have hPosBL : 0 ≤ binLog L / L := by positivity
          have hFive : 5 * (binLog L / L) = 5 * binLog L / L := (mul_div_assoc 5 (binLog L) L).symm
          linarith
        linarith
      by_cases hGeTwoTau : 2 * tau ≤ r
      · have hMinFour : (r - 1) * min (4 / r) (2 / tau) ≤ 4 := by
          have hM : min (4 / r) (2 / tau) ≤ 4 / r := min_le_left _ _
          have hMul := mul_le_mul_of_nonneg_left hM (by linarith : 0 ≤ r - 1)
          have hLe : (r - 1) * (4 / r) ≤ 4 := by
            rw [mul_div_assoc', div_le_iff₀ hrPos]; linarith
          linarith
        have hLogRGeTwoTau : 2 + 2 * binLog tau ≤ 2 * binLog r := by
          have hM := binLog_mono (by positivity : 0 < 2 * tau) hGeTwoTau
          rw [binLog_mul (by norm_num) hTauPos, binLog_two] at hM; linarith
        have hFive : 5 * binLog L / L = 5 * (binLog L / L) := mul_div_assoc 5 (binLog L) L
        have hSix : 6 * binLog L / L = 6 * (binLog L / L) := mul_div_assoc 6 (binLog L) L
        linarith [hTargetDef, hBdef, show 0 ≤ binLog L / L by positivity]
      · push Not at hGeTwoTau
        by_cases hrLtTau : r < tau
        · have hMinTwo : (r - 1) * min (4 / r) (2 / tau) ≤ 2 := by
            have hM : min (4 / r) (2 / tau) ≤ 2 / tau := min_le_right _ _
            have hMul := mul_le_mul_of_nonneg_left hM (by linarith : 0 ≤ r - 1)
            have hLe : (r - 1) * (2 / tau) ≤ 2 := by
              rw [mul_div_assoc', div_le_iff₀ hTauPos]; linarith
            linarith
          have hLogRGeR : 2 * binLog R ≤ 2 * binLog r := by
            have hM := binLog_mono hRpos (le_of_lt hrGtR); linarith
          have hRleTwoL : R ≤ 2 * L := by linarith [hRdef, hBdef]
          have hAncR := neg_two_binLog_le_of_le_anchor hRpos hRleTwoL
          rw [binLog_mul (by norm_num) hLpos, binLog_two] at hAncR
          have hDiffR : 2 * L - R ≤ (19 / 8 : ℝ) * binLog L := by linarith [hRdef, hBdef]
          have hRatioR : (289 / 100 : ℝ) * (2 * L / R - 1) ≤ 6 * binLog L / L := by
            have hSub : 2 * L / R - 1 = (2 * L - R) / R := by
              rw [sub_div, div_self (ne_of_gt hRpos)]
            rw [hSub]
            have hStepA : (2 * L - R) / R ≤ ((19 / 8 : ℝ) * binLog L) / ((7 / 5 : ℝ) * L) :=
              le_trans (div_le_div_of_nonneg_right hDiffR (le_of_lt hRpos))
                (div_le_div_of_nonneg_left (by positivity) (by positivity) hRgeL)
            have hSimp : ((19 / 8 : ℝ) * binLog L) / ((7 / 5 : ℝ) * L) =
                (95 / 56 : ℝ) * (binLog L / L) := by
              field_simp [ne_of_gt hLpos]
              ring
            rw [hSimp] at hStepA
            have hMul := mul_le_mul_of_nonneg_left hStepA (by norm_num : (0 : ℝ) ≤ 289 / 100)
            have hPosBL : 0 ≤ binLog L / L := by positivity
            have hSix : 6 * (binLog L / L) = 6 * binLog L / L := (mul_div_assoc 6 (binLog L) L).symm
            linarith
          linarith [hTargetDef, hBdef]
        · set u : ℝ := r / tau
          have huPos : 0 < u := div_pos hrPos hTauPos
          have huOne : 1 ≤ u := by rw [one_le_div hTauPos]; linarith
          have huTwo : u ≤ 2 := by rw [div_le_iff₀ hTauPos]; linarith
          have hHu := two_mul_sub_two_binLog_le_two huOne huTwo
          have hEqR : r = tau * u := by
            change r = tau * (r / tau)
            rw [mul_div_cancel₀ r (ne_of_gt hTauPos)]
          have hMinLe : (r - 1) * min (4 / r) (2 / tau) ≤ 2 * u := by
            have hM : min (4 / r) (2 / tau) ≤ 2 / tau := min_le_right _ _
            have hMul := mul_le_mul_of_nonneg_left hM (by linarith : 0 ≤ r - 1)
            have hEq : (r - 1) * (2 / tau) = 2 * u - 2 / tau := by
              rw [sub_mul, one_mul, mul_div_left_comm, show r / tau = u from rfl]
            linarith [show (0 : ℝ) ≤ 2 / tau by positivity]
          have hSplitLogR : -2 * binLog r = -2 * binLog tau - 2 * binLog u := by
            rw [hEqR, binLog_mul hTauPos huPos]; ring
          have hFive : 5 * binLog L / L = 5 * (binLog L / L) := mul_div_assoc 5 (binLog L) L
          have hSix : 6 * binLog L / L = 6 * (binLog L / L) := mul_div_assoc 6 (binLog L) L
          linarith [hTargetDef, hBdef, show 0 ≤ binLog L / L by positivity]

end AlgebraicAnalyticalLemmas

end TruthMines.PazMatrixAlgebraLength
