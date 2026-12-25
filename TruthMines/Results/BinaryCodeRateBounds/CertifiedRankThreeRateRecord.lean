module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TruthMines.Results.BinaryCodeRateBounds.HornChannelSpectralCore

/-!
# Certified Rational Rank-Three Horn–Channel Rate Record at Relative Distance One-Fifth

Machine-checked rational `SO(3, ℚ)` witness in the real orthogonal `O(3)` subfamily of `mathcal{K}_3`
certifying that at relative distance `δ = 1 / 5` (`δ = 0.200` in Gay, Jeronimo, and Liu
`arXiv:2608.20287`, Tables 3–5):
`κ_{ch, ℂ}^{[2]}(1 / 5) ≤ κ_{ch, ℝ}^{[2]}(1 / 5) < 11469 / 25000 = 0.45876`,
strictly improving MRRW-1 (`0.468995594`), MRRW-2 (`0.461359604`), Alrabiah–Guruswami 2MQC
(`0.459676098`), and Gay–Jeronimo–Liu's first honeycomb bound `κ_HC(1 / 5)` (`0.458906624`),
while providing a pure-kernel proof-certified rational upper bound at rank three (complementing
the numerical table entry in `arXiv:2608.20287`, Table 5).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.BinaryCodeRateBounds

open scoped BigOperators Matrix ComplexOrder
open Set

/-! ## Five-term `artanh` rational sandwich for `Real.log` on `[1, 2]` and dyadic `shannonTerm` -/

/-- Five-term Taylor lower polynomial for `ln((1 + v) / (1 - v))`. -/
noncomputable def artanhLowerPoly (v : ℝ) : ℝ :=
  (2 : ℝ) * v * (1 + v ^ 2 / (3 : ℝ) + v ^ 4 / (5 : ℝ) + v ^ 6 / (7 : ℝ) + v ^ 8 / (9 : ℝ))

/-- Five-term geometric-tail upper rational bound for `ln((1 + v) / (1 - v))`. -/
noncomputable def artanhUpperRat (v : ℝ) : ℝ :=
  (2 : ℝ) * v * (1 + v ^ 2 / (3 : ℝ) + v ^ 4 / (5 : ℝ) + v ^ 6 / (7 : ℝ)) +
    ((2 : ℝ) * v ^ 9) / ((9 : ℝ) * (1 - v ^ 2))

theorem artanhLowerPoly_le_log_ratio {v : ℝ} (hv_nn : 0 ≤ v) (hv_lt : v < 1) :
    artanhLowerPoly v ≤ Real.log ((1 + v) / (1 - v)) := by
  rcases eq_or_lt_of_le hv_nn with rfl | hv_pos
  · simp [artanhLowerPoly]
  · let f : ℝ → ℝ := fun w => Real.log ((1 + w) / (1 - w)) - artanhLowerPoly w
    have hf_cont : ContinuousOn f (Icc (0 : ℝ) v) := by
      refine ContinuousOn.sub ?_ ?_
      · refine ContinuousOn.log ?_ ?_
        · exact ContinuousOn.div (continuous_const.add continuous_id).continuousOn
            (continuous_const.sub continuous_id).continuousOn
            (fun w hw => ne_of_gt (by linarith [hw.2]))
        · intro w hw
          exact ne_of_gt (div_pos (by linarith [hw.1]) (by linarith [hw.2]))
      · unfold artanhLowerPoly
        fun_prop
    have hf_mono : StrictMonoOn f (Icc (0 : ℝ) v) := by
      refine strictMonoOn_Icc_of_hasDerivAt_pos hf_cont
        (f' := fun w => ((2 : ℝ) * w ^ 10) / (1 - w ^ 2)) ?_ ?_
      · intro w hw
        have hadd : 0 < 1 + w := by linarith [hw.1]
        have hsub : 0 < 1 - w := by linarith [hw.2]
        have h_om : 0 < 1 - w ^ 2 := by nlinarith [hw.1, hw.2]
        have hd_add : HasDerivAt (fun x : ℝ => 1 + x) 1 w := by
          simpa using (hasDerivAt_id' w).const_add (1 : ℝ)
        have hd_sub : HasDerivAt (fun x : ℝ => 1 - x) (-1) w := by
          simpa using (hasDerivAt_id' w).const_sub (1 : ℝ)
        have hd_rat := hd_add.fun_div hd_sub (ne_of_gt hsub)
        have hd_log := hd_rat.log (ne_of_gt (div_pos hadd hsub))
        have hd_poly : HasDerivAt artanhLowerPoly
            ((2 : ℝ) * (1 + w ^ 2 + w ^ 4 + w ^ 6 + w ^ 8)) w := by
          have hp : artanhLowerPoly = fun x : ℝ =>
              (2 : ℝ) * x + ((2 : ℝ) / (3 : ℝ)) * x ^ 3 + ((2 : ℝ) / (5 : ℝ)) * x ^ 5 +
                ((2 : ℝ) / (7 : ℝ)) * x ^ 7 + ((2 : ℝ) / (9 : ℝ)) * x ^ 9 := by
            ext x; unfold artanhLowerPoly; ring
          rw [hp]
          have h1 : HasDerivAt (fun x : ℝ => (2 : ℝ) * x) (2 : ℝ) w := by
            simpa using (hasDerivAt_id' w).const_mul (2 : ℝ)
          have h3 : HasDerivAt (fun x : ℝ => ((2 : ℝ) / (3 : ℝ)) * x ^ 3) ((2 : ℝ) * w ^ 2) w := by
            convert (hasDerivAt_pow 3 w).const_mul ((2 : ℝ) / (3 : ℝ)) using 1; ring
          have h5 : HasDerivAt (fun x : ℝ => ((2 : ℝ) / (5 : ℝ)) * x ^ 5) ((2 : ℝ) * w ^ 4) w := by
            convert (hasDerivAt_pow 5 w).const_mul ((2 : ℝ) / (5 : ℝ)) using 1; ring
          have h7 : HasDerivAt (fun x : ℝ => ((2 : ℝ) / (7 : ℝ)) * x ^ 7) ((2 : ℝ) * w ^ 6) w := by
            convert (hasDerivAt_pow 7 w).const_mul ((2 : ℝ) / (7 : ℝ)) using 1; ring
          have h9 : HasDerivAt (fun x : ℝ => ((2 : ℝ) / (9 : ℝ)) * x ^ 9) ((2 : ℝ) * w ^ 8) w := by
            convert (hasDerivAt_pow 9 w).const_mul ((2 : ℝ) / (9 : ℝ)) using 1; ring
          convert (((h1.add h3).add h5).add h7).add h9 using 1; ring
        convert hd_log.sub hd_poly using 1
        field_simp [ne_of_gt hadd, ne_of_gt hsub, ne_of_gt h_om]
        ring
      · intro w hw
        have h_om : 0 < 1 - w ^ 2 := by nlinarith [hw.1, hw.2, hv_lt]
        exact div_pos (mul_pos (by norm_num) (pow_pos hw.1 10)) h_om
    have h0v : f 0 < f v := hf_mono ⟨le_rfl, le_of_lt hv_pos⟩ ⟨le_of_lt hv_pos, le_rfl⟩ hv_pos
    have hf0 : f 0 = 0 := by simp [f, artanhLowerPoly]
    rw [hf0] at h0v
    dsimp [f] at h0v
    linarith

theorem log_ratio_le_artanhUpperRat {v : ℝ} (hv_nn : 0 ≤ v) (hv_lt : v < 1) :
    Real.log ((1 + v) / (1 - v)) ≤ artanhUpperRat v := by
  rcases eq_or_lt_of_le hv_nn with rfl | hv_pos
  · simp [artanhUpperRat]
  · let f : ℝ → ℝ := fun w => artanhUpperRat w - Real.log ((1 + w) / (1 - w))
    have hf_cont : ContinuousOn f (Icc (0 : ℝ) v) := by
      refine ContinuousOn.sub ?_ ?_
      · unfold artanhUpperRat
        refine ContinuousOn.add (by fun_prop) ?_
        refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
        intro w hw
        exact ne_of_gt (mul_pos (by norm_num) (by nlinarith [hw.1, hw.2, hv_lt]))
      · refine ContinuousOn.log ?_ ?_
        · exact ContinuousOn.div (continuous_const.add continuous_id).continuousOn
            (continuous_const.sub continuous_id).continuousOn
            (fun w hw => ne_of_gt (by linarith [hw.2]))
        · intro w hw
          exact ne_of_gt (div_pos (by linarith [hw.1]) (by linarith [hw.2]))
    have hf_mono : StrictMonoOn f (Icc (0 : ℝ) v) := by
      refine strictMonoOn_Icc_of_hasDerivAt_pos hf_cont
        (f' := fun w => ((4 : ℝ) * w ^ 10) / ((9 : ℝ) * (1 - w ^ 2) ^ 2)) ?_ ?_
      · intro w hw
        have hadd : 0 < 1 + w := by linarith [hw.1]
        have hsub : 0 < 1 - w := by linarith [hw.2]
        have h_om : 0 < 1 - w ^ 2 := by nlinarith [hw.1, hw.2]
        have hd_add : HasDerivAt (fun x : ℝ => 1 + x) 1 w := by
          simpa using (hasDerivAt_id' w).const_add (1 : ℝ)
        have hd_sub : HasDerivAt (fun x : ℝ => 1 - x) (-1) w := by
          simpa using (hasDerivAt_id' w).const_sub (1 : ℝ)
        have hd_log := (hd_add.fun_div hd_sub (ne_of_gt hsub)).log (ne_of_gt (div_pos hadd hsub))
        have hd_head : HasDerivAt
            (fun x : ℝ => (2 : ℝ) * x * (1 + x ^ 2 / (3 : ℝ) + x ^ 4 / (5 : ℝ) + x ^ 6 / (7 : ℝ)))
            ((2 : ℝ) * (1 + w ^ 2 + w ^ 4 + w ^ 6)) w := by
          have hp : (fun x : ℝ =>
              (2 : ℝ) * x * (1 + x ^ 2 / (3 : ℝ) + x ^ 4 / (5 : ℝ) + x ^ 6 / (7 : ℝ))) =
              fun x : ℝ => (2 : ℝ) * x + ((2 : ℝ) / (3 : ℝ)) * x ^ 3 +
                ((2 : ℝ) / (5 : ℝ)) * x ^ 5 + ((2 : ℝ) / (7 : ℝ)) * x ^ 7 := by
            ext x; ring
          rw [hp]
          have h1 : HasDerivAt (fun x : ℝ => (2 : ℝ) * x) (2 : ℝ) w := by
            simpa using (hasDerivAt_id' w).const_mul (2 : ℝ)
          have h3 : HasDerivAt (fun x : ℝ => ((2 : ℝ) / (3 : ℝ)) * x ^ 3) ((2 : ℝ) * w ^ 2) w := by
            convert (hasDerivAt_pow 3 w).const_mul ((2 : ℝ) / (3 : ℝ)) using 1; ring
          have h5 : HasDerivAt (fun x : ℝ => ((2 : ℝ) / (5 : ℝ)) * x ^ 5) ((2 : ℝ) * w ^ 4) w := by
            convert (hasDerivAt_pow 5 w).const_mul ((2 : ℝ) / (5 : ℝ)) using 1; ring
          have h7 : HasDerivAt (fun x : ℝ => ((2 : ℝ) / (7 : ℝ)) * x ^ 7) ((2 : ℝ) * w ^ 6) w := by
            convert (hasDerivAt_pow 7 w).const_mul ((2 : ℝ) / (7 : ℝ)) using 1; ring
          convert ((h1.add h3).add h5).add h7 using 1; ring
        have hd_num : HasDerivAt (fun x : ℝ => (2 : ℝ) * x ^ 9) ((18 : ℝ) * w ^ 8) w := by
          convert (hasDerivAt_pow 9 w).const_mul (2 : ℝ) using 1; ring
        have hd_den : HasDerivAt (fun x : ℝ => (9 : ℝ) * (1 - x ^ 2)) (-((18 : ℝ) * w)) w := by
          have hsq : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-((2 : ℝ) * w)) w := by
            simpa using (hasDerivAt_pow 2 w).const_sub (1 : ℝ)
          convert hsq.const_mul (9 : ℝ) using 1; ring
        have hd_tail := hd_num.fun_div hd_den (ne_of_gt (mul_pos (by norm_num) h_om))
        have hd_up : HasDerivAt artanhUpperRat
            ((2 : ℝ) * (1 + w ^ 2 + w ^ 4 + w ^ 6) +
              ((18 : ℝ) * w ^ 8 * ((9 : ℝ) * (1 - w ^ 2)) -
                ((2 : ℝ) * w ^ 9) * (-((18 : ℝ) * w))) /
                ((9 : ℝ) * (1 - w ^ 2)) ^ 2) w := by
          unfold artanhUpperRat
          exact hd_head.add hd_tail
        convert hd_up.sub hd_log using 1
        field_simp [ne_of_gt hadd, ne_of_gt hsub, ne_of_gt h_om]
        ring
      · intro w hw
        have h_om : 0 < 1 - w ^ 2 := by nlinarith [hw.1, hw.2, hv_lt]
        exact div_pos (mul_pos (by norm_num) (pow_pos hw.1 10))
          (mul_pos (by norm_num) (sq_pos_of_pos h_om))
    have h0v : f 0 < f v := hf_mono ⟨le_rfl, le_of_lt hv_pos⟩ ⟨le_of_lt hv_pos, le_rfl⟩ hv_pos
    have hf0 : f 0 = 0 := by simp [f, artanhUpperRat]
    rw [hf0] at h0v
    dsimp [f] at h0v
    linarith

noncomputable def logLowerApprox (x : ℝ) : ℝ :=
  artanhLowerPoly ((x - 1) / (x + 1))

noncomputable def logUpperApprox (x : ℝ) : ℝ :=
  artanhUpperRat ((x - 1) / (x + 1))

theorem logLowerApprox_le_log {x : ℝ} (hx_ge : 1 ≤ x) :
    logLowerApprox x ≤ Real.log x := by
  set v := (x - 1) / (x + 1)
  have hv_nn : 0 ≤ v := div_nonneg (by linarith) (by linarith)
  have hv_lt : v < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hrat : (1 + v) / (1 - v) = x := by
    dsimp [v]
    have hxp : x + 1 ≠ 0 := ne_of_gt (by linarith)
    field_simp [hxp]; ring
  calc
    logLowerApprox x = artanhLowerPoly v := rfl
    _ ≤ Real.log ((1 + v) / (1 - v)) := artanhLowerPoly_le_log_ratio hv_nn hv_lt
    _ = Real.log x := by rw [hrat]

theorem log_le_logUpperApprox {x : ℝ} (hx_ge : 1 ≤ x) :
    Real.log x ≤ logUpperApprox x := by
  set v := (x - 1) / (x + 1)
  have hv_nn : 0 ≤ v := div_nonneg (by linarith) (by linarith)
  have hv_lt : v < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hrat : (1 + v) / (1 - v) = x := by
    dsimp [v]
    have hxp : x + 1 ≠ 0 := ne_of_gt (by linarith)
    field_simp [hxp]; ring
  calc
    Real.log x = Real.log ((1 + v) / (1 - v)) := by rw [hrat]
    _ ≤ artanhUpperRat v := log_ratio_le_artanhUpperRat hv_nn hv_lt
    _ = logUpperApprox x := rfl

noncomputable def lnTwoLower : ℝ := logLowerApprox (2 : ℝ)
noncomputable def lnTwoUpper : ℝ := logUpperApprox (2 : ℝ)

theorem lnTwoLower_pos : 0 < lnTwoLower := by
  unfold lnTwoLower logLowerApprox artanhLowerPoly
  norm_num

theorem lnTwoLower_le_log_two : lnTwoLower ≤ Real.log (2 : ℝ) :=
  logLowerApprox_le_log (by norm_num)

theorem log_two_le_lnTwoUpper : Real.log (2 : ℝ) ≤ lnTwoUpper :=
  log_le_logUpperApprox (by norm_num)

noncomputable def shannonUpperBound (lo hi : ℝ) (k : ℕ) : ℝ :=
  hi * ((k : ℝ) - logLowerApprox ((2 : ℝ) ^ k * lo) / lnTwoUpper)

noncomputable def shannonLowerBound (lo hi : ℝ) (k : ℕ) : ℝ :=
  lo * ((k : ℝ) - logUpperApprox ((2 : ℝ) ^ k * hi) / lnTwoLower)

theorem shannonTerm_dyadic_eq {p : ℝ} (hp : 0 < p) (k : ℕ) :
    shannonTerm p = p * ((k : ℝ) - Real.log ((2 : ℝ) ^ k * p) / Real.log (2 : ℝ)) := by
  unfold shannonTerm
  have h2k_pos : 0 < (2 : ℝ) ^ k := pow_pos (by norm_num) k
  have hlog2_ne : Real.log (2 : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [Real.log_mul (ne_of_gt h2k_pos) (ne_of_gt hp), Real.log_pow]
  field_simp [hlog2_ne]
  ring

theorem shannonTerm_le_shannonUpperBound {p lo hi : ℝ} {k : ℕ}
    (hlo_pos : 0 < lo) (hlo : lo ≤ p) (hhi : p ≤ hi)
    (hdy_lo : 1 ≤ (2 : ℝ) ^ k * lo)
    (hfac_nn : 0 ≤ (k : ℝ) - Real.log ((2 : ℝ) ^ k * p) / Real.log (2 : ℝ)) :
    shannonTerm p ≤ shannonUpperBound lo hi k := by
  have hp_pos : 0 < p := lt_of_lt_of_le hlo_pos hlo
  rw [shannonTerm_dyadic_eq hp_pos k]
  unfold shannonUpperBound
  have h2k_pos : 0 < (2 : ℝ) ^ k := pow_pos (by norm_num) k
  have hlog_mono : Real.log ((2 : ℝ) ^ k * lo) ≤ Real.log ((2 : ℝ) ^ k * p) :=
    Real.log_le_log (mul_pos h2k_pos hlo_pos) (mul_le_mul_of_nonneg_left hlo (le_of_lt h2k_pos))
  have hlb_le : logLowerApprox ((2 : ℝ) ^ k * lo) ≤ Real.log ((2 : ℝ) ^ k * p) :=
    le_trans (logLowerApprox_le_log hdy_lo) hlog_mono
  have hlb_nn : 0 ≤ logLowerApprox ((2 : ℝ) ^ k * lo) := by
    unfold logLowerApprox artanhLowerPoly
    have hv_nn : 0 ≤ ((2 : ℝ) ^ k * lo - 1) / ((2 : ℝ) ^ k * lo + 1) :=
      div_nonneg (by linarith) (by linarith)
    positivity
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hln2U_pos : 0 < lnTwoUpper := lt_of_lt_of_le hlog2_pos log_two_le_lnTwoUpper
  have hdiv_le : logLowerApprox ((2 : ℝ) ^ k * lo) / lnTwoUpper ≤
      Real.log ((2 : ℝ) ^ k * p) / Real.log (2 : ℝ) := by
    calc
      logLowerApprox ((2 : ℝ) ^ k * lo) / lnTwoUpper
          ≤ logLowerApprox ((2 : ℝ) ^ k * lo) / Real.log (2 : ℝ) :=
            div_le_div_of_nonneg_left hlb_nn hlog2_pos log_two_le_lnTwoUpper
      _ ≤ Real.log ((2 : ℝ) ^ k * p) / Real.log (2 : ℝ) :=
            div_le_div_of_nonneg_right hlb_le (le_of_lt hlog2_pos)
  exact mul_le_mul hhi (by linarith) hfac_nn (le_trans (le_of_lt hp_pos) hhi)

theorem shannonLowerBound_le_shannonTerm {p lo hi : ℝ} {k : ℕ}
    (hlo_pos : 0 < lo) (hlo : lo ≤ p) (hhi : p ≤ hi)
    (hdy_lo : 1 ≤ (2 : ℝ) ^ k * lo)
    (hfac_nn : 0 ≤ (k : ℝ) - logUpperApprox ((2 : ℝ) ^ k * hi) / lnTwoLower) :
    shannonLowerBound lo hi k ≤ shannonTerm p := by
  have hp_pos : 0 < p := lt_of_lt_of_le hlo_pos hlo
  rw [shannonTerm_dyadic_eq hp_pos k]
  unfold shannonLowerBound
  have h2k_pos : 0 < (2 : ℝ) ^ k := pow_pos (by norm_num) k
  have hdy_hi : 1 ≤ (2 : ℝ) ^ k * hi :=
    le_trans hdy_lo (mul_le_mul_of_nonneg_left (le_trans hlo hhi) (le_of_lt h2k_pos))
  have hlog_mono : Real.log ((2 : ℝ) ^ k * p) ≤ Real.log ((2 : ℝ) ^ k * hi) :=
    Real.log_le_log (mul_pos h2k_pos hp_pos) (mul_le_mul_of_nonneg_left hhi (le_of_lt h2k_pos))
  have hub_ge : Real.log ((2 : ℝ) ^ k * p) ≤ logUpperApprox ((2 : ℝ) ^ k * hi) :=
    le_trans hlog_mono (log_le_logUpperApprox hdy_hi)
  have hlogp_nn : 0 ≤ Real.log ((2 : ℝ) ^ k * p) :=
    Real.log_nonneg (le_trans hdy_lo (mul_le_mul_of_nonneg_left hlo (le_of_lt h2k_pos)))
  have hub_nn : 0 ≤ logUpperApprox ((2 : ℝ) ^ k * hi) := le_trans hlogp_nn hub_ge
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hdiv_le : Real.log ((2 : ℝ) ^ k * p) / Real.log (2 : ℝ) ≤
      logUpperApprox ((2 : ℝ) ^ k * hi) / lnTwoLower := by
    calc
      Real.log ((2 : ℝ) ^ k * p) / Real.log (2 : ℝ)
          ≤ logUpperApprox ((2 : ℝ) ^ k * hi) / Real.log (2 : ℝ) :=
            div_le_div_of_nonneg_right hub_ge (le_of_lt hlog2_pos)
      _ ≤ logUpperApprox ((2 : ℝ) ^ k * hi) / lnTwoLower :=
            div_le_div_of_nonneg_left hub_nn lnTwoLower_pos lnTwoLower_le_log_two
  exact mul_le_mul hlo (by linarith) hfac_nn (le_of_lt hp_pos)

/-! ## Explicit rational Cayley-rotated rank-three witness at `δ = 1 / 5` -/

def witnessScale : ℝ := 10000590631
def witnessOrthDen : ℝ := 52550421

def witnessAmpLeft (i : Fin 3) : ℝ :=
  match i with
  | ⟨0, _⟩ => 197
  | ⟨1, _⟩ => 2259
  | ⟨2, _⟩ => 92098

def witnessAmpRight (i : Fin 3) : ℝ :=
  match i with
  | ⟨0, _⟩ => 508
  | ⟨1, _⟩ => 5503
  | ⟨2, _⟩ => 38508

def witnessOrthNum : Matrix (Fin 3) (Fin 3) ℝ := fun i j =>
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => 51965204
  | ⟨0, _⟩, ⟨1, _⟩ => 2013500
  | ⟨0, _⟩, ⟨2, _⟩ => -7557125
  | ⟨1, _⟩, ⟨0, _⟩ => 1233500
  | ⟨1, _⟩, ⟨1, _⟩ => 48033275
  | ⟨1, _⟩, ⟨2, _⟩ => 21279796
  | ⟨2, _⟩, ⟨0, _⟩ => 7722875
  | ⟨2, _⟩, ⟨1, _⟩ => -21220204
  | ⟨2, _⟩, ⟨2, _⟩ => 47451100

noncomputable def witnessOrth : Matrix (Fin 3) (Fin 3) ℝ :=
  (witnessOrthDen)⁻¹ • witnessOrthNum

theorem witnessOrth_transpose_mul_self : witnessOrthᵀ * witnessOrth = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessOrth, witnessOrthNum, witnessOrthDen, Matrix.mul_apply,
      Fin.sum_univ_three] <;>
    norm_num

theorem witnessOrth_mul_transpose_self : witnessOrth * witnessOrthᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessOrth, witnessOrthNum, witnessOrthDen, Matrix.mul_apply,
      Fin.sum_univ_three] <;>
    norm_num

noncomputable def witnessMatLeft : Matrix (Fin 3) (Fin 3) ℝ :=
  (Real.sqrt witnessScale)⁻¹ • Matrix.diagonal witnessAmpLeft

noncomputable def witnessMatRight : Matrix (Fin 3) (Fin 3) ℝ :=
  (Real.sqrt witnessScale)⁻¹ • (witnessOrth * Matrix.diagonal witnessAmpRight * witnessOrthᵀ)

theorem witnessScale_pos : 0 < witnessScale := by
  unfold witnessScale; norm_num

theorem witnessMatLeft_posSemidef : witnessMatLeft.PosSemidef := by
  unfold witnessMatLeft
  refine (Matrix.PosSemidef.diagonal (fun i => ?_)).smul
    (inv_nonneg.mpr (Real.sqrt_nonneg _))
  fin_cases i <;> simp [witnessAmpLeft]

theorem witnessMatRight_posSemidef : witnessMatRight.PosSemidef := by
  unfold witnessMatRight
  have hD : (Matrix.diagonal witnessAmpRight).PosSemidef := by
    refine Matrix.PosSemidef.diagonal (fun i => ?_)
    fin_cases i <;> simp [witnessAmpRight]
  have hconj : witnessOrth * Matrix.diagonal witnessAmpRight * witnessOrthᵀ =
      witnessOrth * Matrix.diagonal witnessAmpRight * witnessOrthᴴ := by
    simp [Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [hconj]
  exact (hD.mul_mul_conjTranspose_same witnessOrth).smul (inv_nonneg.mpr (Real.sqrt_nonneg _))

theorem witnessMatLeft_sq :
    witnessMatLeft * witnessMatLeft =
      witnessScale⁻¹ • Matrix.diagonal (fun i => (witnessAmpLeft i) ^ 2) := by
  unfold witnessMatLeft
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.diagonal_mul_diagonal]
  have hsc : (Real.sqrt witnessScale)⁻¹ * (Real.sqrt witnessScale)⁻¹ = witnessScale⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (le_of_lt witnessScale_pos)]
  rw [hsc]
  congr 2; ext i; ring

theorem witnessMatRight_sq :
    witnessMatRight * witnessMatRight =
      witnessScale⁻¹ •
        (witnessOrth * Matrix.diagonal (fun i => (witnessAmpRight i) ^ 2) * witnessOrthᵀ) := by
  unfold witnessMatRight
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hsc : (Real.sqrt witnessScale)⁻¹ * (Real.sqrt witnessScale)⁻¹ = witnessScale⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (le_of_lt witnessScale_pos)]
  rw [hsc]
  congr 1
  have hmid : (witnessOrth * Matrix.diagonal witnessAmpRight * witnessOrthᵀ) *
      (witnessOrth * Matrix.diagonal witnessAmpRight * witnessOrthᵀ) =
      witnessOrth * (Matrix.diagonal witnessAmpRight * (witnessOrthᵀ * witnessOrth) *
        Matrix.diagonal witnessAmpRight) * witnessOrthᵀ := by
    simp only [Matrix.mul_assoc]
  rw [hmid, witnessOrth_transpose_mul_self, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
  congr 2; ext i; ring

theorem witness_isHornChannelSqrtPair : IsHornChannelSqrtPair witnessMatLeft witnessMatRight := by
  refine ⟨witnessMatLeft_posSemidef, witnessMatRight_posSemidef, ?_⟩
  rw [Matrix.trace_add, witnessMatLeft_sq, witnessMatRight_sq, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.trace_mul_comm (_ * _) witnessOrthᵀ, ← Matrix.mul_assoc,
    witnessOrth_transpose_mul_self, Matrix.one_mul, Matrix.trace_diagonal, Matrix.trace_diagonal]
  simp [witnessScale, witnessAmpLeft, witnessAmpRight, Fin.sum_univ_three, smul_eq_mul]
  norm_num

theorem witness_gamma_gt_three_fifths :
    1 - (2 : ℝ) * ((1 : ℝ) / (5 : ℝ)) < hornChannelGamma witnessMatLeft witnessMatRight := by
  unfold hornChannelGamma witnessMatLeft witnessMatRight
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
  have hsc : (Real.sqrt witnessScale)⁻¹ * (Real.sqrt witnessScale)⁻¹ = witnessScale⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (le_of_lt witnessScale_pos)]
  rw [hsc]
  simp [witnessOrth, witnessOrthNum, witnessOrthDen, witnessScale, witnessAmpLeft, witnessAmpRight,
    Matrix.trace, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_three]
  norm_num

/-! ## Integer-scaled cubic characteristic brackets for `witnessMatLeft² + witnessMatRight²` -/

def witnessSumInt : Matrix (Fin 3) (Fin 3) ℝ :=
  (witnessOrthDen ^ 2) • Matrix.diagonal (fun i => (witnessAmpLeft i) ^ 2) +
    witnessOrthNum * Matrix.diagonal (fun i => (witnessAmpRight i) ^ 2) * witnessOrthNumᵀ

theorem witnessSum_eq_scaled_int :
    witnessMatLeft * witnessMatLeft + witnessMatRight * witnessMatRight =
      (witnessScale * witnessOrthDen ^ 2)⁻¹ • witnessSumInt := by
  rw [witnessMatLeft_sq, witnessMatRight_sq]
  unfold witnessOrth witnessSumInt
  ext i j
  simp [Matrix.mul_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
    Fin.sum_univ_three]
  have hS : witnessScale ≠ 0 := ne_of_gt witnessScale_pos
  have hD : witnessOrthDen ≠ 0 := by unfold witnessOrthDen; norm_num
  field_simp [hS, hD]

def scaledCharMat (m : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (m * witnessScale * witnessOrthDen ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
    (100000000000 : ℝ) • witnessSumInt

theorem det_char_hermitian_three {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : G.IsHermitian) (t : ℝ) :
    Matrix.det (t • (1 : Matrix (Fin 3) (Fin 3) ℝ) - G) =
      (t - hG.eigenvalues 0) * (t - hG.eigenvalues 1) * (t - hG.eigenvalues 2) := by
  obtain ⟨_, hUUt, hspec⟩ := isHermitian_spectral_orth hG
  set U : Matrix (Fin 3) (Fin 3) ℝ := (hG.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
  set g : Fin 3 → ℝ := hG.eigenvalues
  have hdiff : t • (1 : Matrix (Fin 3) (Fin 3) ℝ) - G =
      U * Matrix.diagonal (fun i => t - g i) * Uᵀ := by
    have ht : t • (1 : Matrix (Fin 3) (Fin 3) ℝ) =
        U * Matrix.diagonal (fun _ : Fin 3 => t) * Uᵀ := by
      have hdiag_t : Matrix.diagonal (fun _ : Fin 3 => t) =
          t • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
        ext i j; by_cases h : i = j <;> simp [h]
      rw [hdiag_t, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUUt]
    conv_lhs => rhs; rw [hspec]
    rw [ht]
    ext i j
    simp [Matrix.mul_apply, Matrix.sub_apply, Fin.sum_univ_three, g]
    ring
  have hdetU : Matrix.det U * Matrix.det Uᵀ = 1 := by
    rw [← Matrix.det_mul, hUUt, Matrix.det_one]
  calc
    Matrix.det (t • (1 : Matrix (Fin 3) (Fin 3) ℝ) - G)
        = Matrix.det (U * Matrix.diagonal (fun i => t - g i) * Uᵀ) := by rw [hdiff]
    _ = Matrix.det U * Matrix.det (Matrix.diagonal fun i => t - g i) * Matrix.det Uᵀ := by
          rw [Matrix.det_mul, Matrix.det_mul]
    _ = (Matrix.det U * Matrix.det Uᵀ) * Matrix.det (Matrix.diagonal fun i => t - g i) := by ring
    _ = Matrix.det (Matrix.diagonal fun i => t - g i) := by rw [hdetU, one_mul]
    _ = (t - g 0) * (t - g 1) * (t - g 2) := by
          rw [Matrix.det_diagonal, Fin.prod_univ_three]

theorem det_char_witnessSum_sign {m : ℝ} :
    let G := witnessMatLeft * witnessMatLeft + witnessMatRight * witnessMatRight
    Matrix.det ((m / (100000000000 : ℝ)) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - G) =
      ((100000000000 : ℝ) * witnessScale * witnessOrthDen ^ 2)⁻¹ ^ 3 *
        Matrix.det (scaledCharMat m) := by
  intro G
  have hmat : (m / (100000000000 : ℝ)) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - G =
      ((100000000000 : ℝ) * witnessScale * witnessOrthDen ^ 2)⁻¹ • scaledCharMat m := by
    dsimp [G, scaledCharMat]
    rw [witnessSum_eq_scaled_int]
    ext i j
    simp [Matrix.smul_apply, Matrix.sub_apply]
    have hS : witnessScale ≠ 0 := ne_of_gt witnessScale_pos
    have hD : witnessOrthDen ≠ 0 := by unfold witnessOrthDen; norm_num
    field_simp [hS, hD]
  rw [hmat, Matrix.det_smul, Fintype.card_fin]

theorem exists_sorted_triple_fin_three (g : Fin 3 → ℝ) :
    ∃ a b c : ℝ, a ≤ b ∧ b ≤ c ∧
      (∀ t : ℝ, (t - g 0) * (t - g 1) * (t - g 2) = (t - a) * (t - b) * (t - c)) ∧
      (∀ f : ℝ → ℝ, ∑ i : Fin 3, f (g i) = f a + f b + f c) := by
  rcases le_total (g 0) (g 1) with h01 | h10
  · rcases le_total (g 1) (g 2) with h12 | h21
    · refine ⟨g 0, g 1, g 2, h01, h12, fun _ => by ring, fun f => ?_⟩
      rw [Fin.sum_univ_three]
    · rcases le_total (g 0) (g 2) with h02 | h20
      · refine ⟨g 0, g 2, g 1, h02, h21, fun _ => by ring, fun f => ?_⟩
        rw [Fin.sum_univ_three]; ring
      · refine ⟨g 2, g 0, g 1, h20, h01, fun _ => by ring, fun f => ?_⟩
        rw [Fin.sum_univ_three]; ring
  · rcases le_total (g 0) (g 2) with h02 | h20
    · refine ⟨g 1, g 0, g 2, h10, h02, fun _ => by ring, fun f => ?_⟩
      rw [Fin.sum_univ_three]; ring
    · rcases le_total (g 1) (g 2) with h12 | h21
      · refine ⟨g 1, g 2, g 0, h12, h20, fun _ => by ring, fun f => ?_⟩
        rw [Fin.sum_univ_three]; ring
      · refine ⟨g 2, g 1, g 0, h21, h10, fun _ => by ring, fun f => ?_⟩
        rw [Fin.sum_univ_three]; ring

theorem cubic_roots_in_disjoint_brackets
    {a b c lA uA lB uB lC uC : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c)
    (hAu : lA < uA) (hAB : uA < lB) (hBu : lB < uB) (hBC : uB < lC) (hCu : lC < uC)
    (hlA : (lA - a) * (lA - b) * (lA - c) < 0)
    (huA : 0 < (uA - a) * (uA - b) * (uA - c))
    (hlB : 0 < (lB - a) * (lB - b) * (lB - c))
    (huB : (uB - a) * (uB - b) * (uB - c) < 0)
    (hlC : (lC - a) * (lC - b) * (lC - c) < 0)
    (huC : 0 < (uC - a) * (uC - b) * (uC - c)) :
    (lA < a ∧ a < uA) ∧ (lB < b ∧ b < uB) ∧ (lC < c ∧ c < uC) := by
  have hc_gt_lC : lC < c := by
    by_contra hle
    push Not at hle
    have h1 : 0 ≤ lC - a := by linarith
    have h2 : 0 ≤ lC - b := by linarith
    have h3 : 0 ≤ lC - c := by linarith
    have hprod : 0 ≤ (lC - a) * (lC - b) * (lC - c) :=
      mul_nonneg (mul_nonneg h1 h2) h3
    linarith
  have ha_lt_uA : a < uA := by
    by_contra hge
    push Not at hge
    have h1 : uA - a ≤ 0 := by linarith
    have h2 : uA - b ≤ 0 := by linarith
    have h3 : uA - c ≤ 0 := by linarith
    have hprod : (uA - a) * (uA - b) * (uA - c) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg_of_nonpos_of_nonpos h1 h2) h3
    linarith
  have hb_gt_lB : lB < b := by
    have h1 : 0 < lB - a := by linarith
    have h3 : lB - c < 0 := by linarith
    by_contra hle
    push Not at hle
    have h2 : 0 ≤ lB - b := by linarith
    have hprod : (lB - a) * (lB - b) * (lB - c) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (le_of_lt h1) h2) (le_of_lt h3)
    linarith
  have hb_lt_uB : b < uB := by
    have h1 : 0 < uB - a := by linarith
    have h3 : uB - c < 0 := by linarith
    by_contra hge
    push Not at hge
    have h2 : uB - b ≤ 0 := by linarith
    have hprod : 0 ≤ (uB - a) * (uB - b) * (uB - c) :=
      mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (le_of_lt h1) h2) (le_of_lt h3)
    linarith
  have ha_gt_lA : lA < a := by
    have h2 : lA - b < 0 := by linarith
    have h3 : lA - c < 0 := by linarith
    by_contra hle
    push Not at hle
    have h1 : 0 ≤ lA - a := by linarith
    have hprod : 0 ≤ (lA - a) * (lA - b) * (lA - c) := by
      have h23 : 0 < (lA - b) * (lA - c) := mul_pos_of_neg_of_neg h2 h3
      have heq : (lA - a) * (lA - b) * (lA - c) = (lA - a) * ((lA - b) * (lA - c)) := by ring
      rw [heq]; exact mul_nonneg h1 (le_of_lt h23)
    linarith
  have hc_lt_uC : c < uC := by
    have h1 : 0 < uC - a := by linarith
    have h2 : 0 < uC - b := by linarith
    by_contra hge
    push Not at hge
    have h3 : uC - c ≤ 0 := by linarith
    have hprod : (uC - a) * (uC - b) * (uC - c) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (le_of_lt h1) (le_of_lt h2)) h3
    linarith
  exact ⟨⟨ha_gt_lA, ha_lt_uA⟩, ⟨hb_gt_lB, hb_lt_uB⟩, ⟨hc_gt_lC, hc_lt_uC⟩⟩

theorem witnessSum_entropy_ge_lower :
    shannonLowerBound ((39509079 : ℝ) / 100000000000) ((39509084 : ℝ) / 100000000000) 12 +
      shannonLowerBound ((2667410573 : ℝ) / 100000000000) ((2667410578 : ℝ) / 100000000000) 6 +
      shannonLowerBound ((97293080341 : ℝ) / 100000000000) ((97293080346 : ℝ) / 100000000000) 1 ≤
      vonNeumannEntropy (witnessMatLeft * witnessMatLeft + witnessMatRight * witnessMatRight) := by
  set G := witnessMatLeft * witnessMatLeft + witnessMatRight * witnessMatRight
  have hG_herm : G.IsHermitian :=
    ((posSemidef_sq_of_isHermitian witnessMatLeft_posSemidef.isHermitian).add
      (posSemidef_sq_of_isHermitian witnessMatRight_posSemidef.isHermitian)).isHermitian
  rw [vonNeumannEntropy_of_isHermitian hG_herm]
  obtain ⟨a, b, c, hab, hbc, hpoly, hsum⟩ := exists_sorted_triple_fin_three hG_herm.eigenvalues
  rw [hsum shannonTerm]
  have hscale_pos : 0 < ((100000000000 : ℝ) * witnessScale * witnessOrthDen ^ 2)⁻¹ ^ 3 := by
    unfold witnessScale witnessOrthDen; norm_num
  have hdet_eq : ∀ m : ℝ,
      ((m / (100000000000 : ℝ)) - a) * ((m / (100000000000 : ℝ)) - b) *
        ((m / (100000000000 : ℝ)) - c) =
      ((100000000000 : ℝ) * witnessScale * witnessOrthDen ^ 2)⁻¹ ^ 3 *
        Matrix.det (scaledCharMat m) := by
    intro m
    rw [← hpoly, ← det_char_hermitian_three hG_herm, det_char_witnessSum_sign]
  have hs1 : Matrix.det (scaledCharMat 39509079) < 0 := by
    simp [Matrix.det_fin_three, scaledCharMat, witnessSumInt, witnessOrthNum, witnessOrthDen,
      witnessScale, witnessAmpLeft, witnessAmpRight, Matrix.mul_apply, Matrix.diagonal_apply,
      Fin.sum_univ_three]
    norm_num
  have hs2 : 0 < Matrix.det (scaledCharMat 39509084) := by
    simp [Matrix.det_fin_three, scaledCharMat, witnessSumInt, witnessOrthNum, witnessOrthDen,
      witnessScale, witnessAmpLeft, witnessAmpRight, Matrix.mul_apply, Matrix.diagonal_apply,
      Fin.sum_univ_three]
    norm_num
  have hs3 : 0 < Matrix.det (scaledCharMat 2667410573) := by
    simp [Matrix.det_fin_three, scaledCharMat, witnessSumInt, witnessOrthNum, witnessOrthDen,
      witnessScale, witnessAmpLeft, witnessAmpRight, Matrix.mul_apply, Matrix.diagonal_apply,
      Fin.sum_univ_three]
    norm_num
  have hs4 : Matrix.det (scaledCharMat 2667410578) < 0 := by
    simp [Matrix.det_fin_three, scaledCharMat, witnessSumInt, witnessOrthNum, witnessOrthDen,
      witnessScale, witnessAmpLeft, witnessAmpRight, Matrix.mul_apply, Matrix.diagonal_apply,
      Fin.sum_univ_three]
    norm_num
  have hs5 : Matrix.det (scaledCharMat 97293080341) < 0 := by
    simp [Matrix.det_fin_three, scaledCharMat, witnessSumInt, witnessOrthNum, witnessOrthDen,
      witnessScale, witnessAmpLeft, witnessAmpRight, Matrix.mul_apply, Matrix.diagonal_apply,
      Fin.sum_univ_three]
    norm_num
  have hs6 : 0 < Matrix.det (scaledCharMat 97293080346) := by
    simp [Matrix.det_fin_three, scaledCharMat, witnessSumInt, witnessOrthNum, witnessOrthDen,
      witnessScale, witnessAmpLeft, witnessAmpRight, Matrix.mul_apply, Matrix.diagonal_apply,
      Fin.sum_univ_three]
    norm_num
  have hbr := cubic_roots_in_disjoint_brackets hab hbc
    (lA := (39509079 : ℝ) / 100000000000) (uA := (39509084 : ℝ) / 100000000000)
    (lB := (2667410573 : ℝ) / 100000000000) (uB := (2667410578 : ℝ) / 100000000000)
    (lC := (97293080341 : ℝ) / 100000000000) (uC := (97293080346 : ℝ) / 100000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hdet_eq]; exact mul_neg_of_pos_of_neg hscale_pos hs1)
    (by rw [hdet_eq]; exact mul_pos hscale_pos hs2)
    (by rw [hdet_eq]; exact mul_pos hscale_pos hs3)
    (by rw [hdet_eq]; exact mul_neg_of_pos_of_neg hscale_pos hs4)
    (by rw [hdet_eq]; exact mul_neg_of_pos_of_neg hscale_pos hs5)
    (by rw [hdet_eq]; exact mul_pos hscale_pos hs6)
  have htermA : shannonLowerBound ((39509079 : ℝ) / 100000000000)
      ((39509084 : ℝ) / 100000000000) 12 ≤ shannonTerm a :=
    shannonLowerBound_le_shannonTerm (by norm_num) (le_of_lt hbr.1.1) (le_of_lt hbr.1.2)
      (by norm_num) (by unfold logUpperApprox artanhUpperRat lnTwoLower logLowerApprox artanhLowerPoly; norm_num)
  have htermB : shannonLowerBound ((2667410573 : ℝ) / 100000000000)
      ((2667410578 : ℝ) / 100000000000) 6 ≤ shannonTerm b :=
    shannonLowerBound_le_shannonTerm (by norm_num) (le_of_lt hbr.2.1.1) (le_of_lt hbr.2.1.2)
      (by norm_num) (by unfold logUpperApprox artanhUpperRat lnTwoLower logLowerApprox artanhLowerPoly; norm_num)
  have htermC : shannonLowerBound ((97293080341 : ℝ) / 100000000000)
      ((97293080346 : ℝ) / 100000000000) 1 ≤ shannonTerm c :=
    shannonLowerBound_le_shannonTerm (by norm_num) (le_of_lt hbr.2.2.1) (le_of_lt hbr.2.2.2)
      (by norm_num) (by unfold logUpperApprox artanhUpperRat lnTwoLower logLowerApprox artanhLowerPoly; norm_num)
  linarith

theorem shannonTerm_exact_le_upper {p : ℝ} {k : ℕ}
    (hp_pos : 0 < p) (hdy_lo : 1 ≤ (2 : ℝ) ^ k * p) (hdy_hi : (2 : ℝ) ^ k * p ≤ (2 : ℝ) ^ k) :
    shannonTerm p ≤ shannonUpperBound p p k := by
  refine shannonTerm_le_shannonUpperBound hp_pos le_rfl le_rfl hdy_lo ?_
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog_le : Real.log ((2 : ℝ) ^ k * p) ≤ (k : ℝ) * Real.log (2 : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (lt_of_lt_of_le one_pos hdy_lo) hdy_hi
  have hdiv : Real.log ((2 : ℝ) ^ k * p) / Real.log (2 : ℝ) ≤ (k : ℝ) :=
    (div_le_iff₀ hlog2_pos).mpr hlog_le
  linarith

theorem witnessLeft_entropy_le_upper :
    vonNeumannEntropy (witnessMatLeft * witnessMatLeft) ≤
      shannonUpperBound ((197 : ℝ) ^ 2 / witnessScale) ((197 : ℝ) ^ 2 / witnessScale) 18 +
      shannonUpperBound ((2259 : ℝ) ^ 2 / witnessScale) ((2259 : ℝ) ^ 2 / witnessScale) 11 +
      shannonUpperBound ((92098 : ℝ) ^ 2 / witnessScale) ((92098 : ℝ) ^ 2 / witnessScale) 1 := by
  have hdiag : witnessMatLeft * witnessMatLeft =
      Matrix.diagonal (fun i : Fin 3 => (witnessAmpLeft i) ^ 2 / witnessScale) := by
    rw [witnessMatLeft_sq]
    ext i j; by_cases h : i = j <;> simp [h, div_eq_inv_mul]
  rw [hdiag, vonNeumannEntropy_diagonal, Fin.sum_univ_three]
  dsimp only [witnessAmpLeft]
  have h0 := shannonTerm_exact_le_upper (p := (197 : ℝ) ^ 2 / witnessScale) (k := 18)
    (by unfold witnessScale; norm_num) (by unfold witnessScale; norm_num)
    (by unfold witnessScale; norm_num)
  have h1 := shannonTerm_exact_le_upper (p := (2259 : ℝ) ^ 2 / witnessScale) (k := 11)
    (by unfold witnessScale; norm_num) (by unfold witnessScale; norm_num)
    (by unfold witnessScale; norm_num)
  have h2 := shannonTerm_exact_le_upper (p := (92098 : ℝ) ^ 2 / witnessScale) (k := 1)
    (by unfold witnessScale; norm_num) (by unfold witnessScale; norm_num)
    (by unfold witnessScale; norm_num)
  linarith

theorem witnessRight_entropy_le_upper :
    vonNeumannEntropy (witnessMatRight * witnessMatRight) ≤
      shannonUpperBound ((508 : ℝ) ^ 2 / witnessScale) ((508 : ℝ) ^ 2 / witnessScale) 16 +
      shannonUpperBound ((5503 : ℝ) ^ 2 / witnessScale) ((5503 : ℝ) ^ 2 / witnessScale) 9 +
      shannonUpperBound ((38508 : ℝ) ^ 2 / witnessScale) ((38508 : ℝ) ^ 2 / witnessScale) 3 := by
  have hconj : witnessMatRight * witnessMatRight =
      witnessOrth * Matrix.diagonal (fun i : Fin 3 => (witnessAmpRight i) ^ 2 / witnessScale) *
        witnessOrthᵀ := by
    rw [witnessMatRight_sq]
    have hsd : witnessScale⁻¹ • Matrix.diagonal (fun i : Fin 3 => (witnessAmpRight i) ^ 2) =
        Matrix.diagonal (fun i : Fin 3 => (witnessAmpRight i) ^ 2 / witnessScale) := by
      ext i j; by_cases h : i = j <;> simp [h, div_eq_inv_mul]
    rw [← hsd, Matrix.mul_smul, Matrix.smul_mul]
  rw [hconj, vonNeumannEntropy_conj_orthogonal (isHermitian_diagonal_real _)
    witnessOrth_transpose_mul_self, vonNeumannEntropy_diagonal, Fin.sum_univ_three]
  dsimp only [witnessAmpRight]
  have h0 := shannonTerm_exact_le_upper (p := (508 : ℝ) ^ 2 / witnessScale) (k := 16)
    (by unfold witnessScale; norm_num) (by unfold witnessScale; norm_num)
    (by unfold witnessScale; norm_num)
  have h1 := shannonTerm_exact_le_upper (p := (5503 : ℝ) ^ 2 / witnessScale) (k := 9)
    (by unfold witnessScale; norm_num) (by unfold witnessScale; norm_num)
    (by unfold witnessScale; norm_num)
  have h2 := shannonTerm_exact_le_upper (p := (38508 : ℝ) ^ 2 / witnessScale) (k := 3)
    (by unfold witnessScale; norm_num) (by unfold witnessScale; norm_num)
    (by unfold witnessScale; norm_num)
  linarith

theorem witnessPhi_lt_record :
    hornChannelPhi witnessMatLeft witnessMatRight < (11469 : ℝ) / (25000 : ℝ) := by
  unfold hornChannelPhi
  have hL := witnessLeft_entropy_le_upper
  have hR := witnessRight_entropy_le_upper
  have hG := witnessSum_entropy_ge_lower
  have hnum :
      (shannonUpperBound ((197 : ℝ) ^ 2 / witnessScale) ((197 : ℝ) ^ 2 / witnessScale) 18 +
        shannonUpperBound ((2259 : ℝ) ^ 2 / witnessScale) ((2259 : ℝ) ^ 2 / witnessScale) 11 +
        shannonUpperBound ((92098 : ℝ) ^ 2 / witnessScale) ((92098 : ℝ) ^ 2 / witnessScale) 1) +
      (shannonUpperBound ((508 : ℝ) ^ 2 / witnessScale) ((508 : ℝ) ^ 2 / witnessScale) 16 +
        shannonUpperBound ((5503 : ℝ) ^ 2 / witnessScale) ((5503 : ℝ) ^ 2 / witnessScale) 9 +
        shannonUpperBound ((38508 : ℝ) ^ 2 / witnessScale) ((38508 : ℝ) ^ 2 / witnessScale) 3) -
      (shannonLowerBound ((39509079 : ℝ) / 100000000000) ((39509084 : ℝ) / 100000000000) 12 +
        shannonLowerBound ((2667410573 : ℝ) / 100000000000) ((2667410578 : ℝ) / 100000000000) 6 +
        shannonLowerBound ((97293080341 : ℝ) / 100000000000) ((97293080346 : ℝ) / 100000000000) 1) <
      (11469 : ℝ) / (25000 : ℝ) := by
    unfold shannonUpperBound shannonLowerBound witnessScale lnTwoUpper lnTwoLower
      logUpperApprox logLowerApprox artanhUpperRat artanhLowerPoly
    norm_num
  linarith

/-- **Certified Rank-Three Rate Record at `δ = 1 / 5` (`CertifiedRankThreeRateRecord`)**.
At relative distance `δ = 1 / 5`, the rank-three (`r = 2`, `3 × 3` matrices) real Horn–channel rate
exponent satisfies `κ_{ch, ℝ}^{[2]}(1 / 5) < 11469 / 25000 = 0.45876` (and hence the full complex
Hermitian bound satisfies `κ_{ch, ℂ}^{[2]}(1 / 5) ≤ κ_{ch, ℝ}^{[2]}(1 / 5) < 11469 / 25000`),
strictly improving MRRW-1 (`0.468995594`), MRRW-2 (`0.461359604`), Alrabiah–Guruswami 2MQC
(`0.459676098`), and Gay–Jeronimo–Liu's first honeycomb bound `κ_HC(1 / 5) ≈ 0.458906624`. -/
theorem hornChannel_rank_three_one_fifth_lt_record :
    hornChannelExponent 2 ((1 : ℝ) / (5 : ℝ)) < (11469 : ℝ) / (25000 : ℝ) := by
  refine lt_of_le_of_lt
    (hornChannelExponent_le_of_open_feasible (by norm_num) (by norm_num)
      witness_isHornChannelSqrtPair witness_gamma_gt_three_fifths)
    witnessPhi_lt_record

theorem firstMrrwRate_one_fifth_gt_benchmark :
    (117248 : ℝ) / (250000 : ℝ) < firstMrrwRate ((1 : ℝ) / (5 : ℝ)) := by
  unfold firstMrrwRate firstMrrwArg
  have harg : (1 : ℝ) / (2 : ℝ) - Real.sqrt (((1 : ℝ) / (5 : ℝ)) * (1 - (1 : ℝ) / (5 : ℝ))) =
      (1 : ℝ) / (10 : ℝ) := by
    have hrad : ((1 : ℝ) / (5 : ℝ)) * (1 - (1 : ℝ) / (5 : ℝ)) = ((2 : ℝ) / (5 : ℝ)) ^ 2 := by
      norm_num
    rw [hrad, Real.sqrt_sq (by norm_num)]
    norm_num
  rw [harg, ← shannonTerm_add_complement ((1 : ℝ) / (10 : ℝ))]
  have hsub : (1 : ℝ) - (1 : ℝ) / (10 : ℝ) = (9 : ℝ) / (10 : ℝ) := by norm_num
  rw [hsub]
  have h1 := shannonLowerBound_le_shannonTerm (p := (1 : ℝ) / (10 : ℝ))
    (lo := (1 : ℝ) / (10 : ℝ)) (hi := (1 : ℝ) / (10 : ℝ)) (k := 4)
    (by norm_num) le_rfl le_rfl (by norm_num)
    (by unfold logUpperApprox artanhUpperRat lnTwoLower logLowerApprox artanhLowerPoly; norm_num)
  have h2 := shannonLowerBound_le_shannonTerm (p := (9 : ℝ) / (10 : ℝ))
    (lo := (9 : ℝ) / (10 : ℝ)) (hi := (9 : ℝ) / (10 : ℝ)) (k := 1)
    (by norm_num) le_rfl le_rfl (by norm_num)
    (by unfold logUpperApprox artanhUpperRat lnTwoLower logLowerApprox artanhLowerPoly; norm_num)
  have hnum : (117248 : ℝ) / (250000 : ℝ) <
      shannonLowerBound ((1 : ℝ) / (10 : ℝ)) ((1 : ℝ) / (10 : ℝ)) 4 +
      shannonLowerBound ((9 : ℝ) / (10 : ℝ)) ((9 : ℝ) / (10 : ℝ)) 1 := by
    unfold shannonLowerBound lnTwoLower logUpperApprox logLowerApprox artanhUpperRat artanhLowerPoly
    norm_num
  linarith

theorem hornChannel_rank_three_one_fifth_strictly_beats_firstMrrw :
    hornChannelExponent 2 ((1 : ℝ) / (5 : ℝ)) < firstMrrwRate ((1 : ℝ) / (5 : ℝ)) := by
  have h1 := hornChannel_rank_three_one_fifth_lt_record
  have h2 := firstMrrwRate_one_fifth_gt_benchmark
  linarith

end TruthMines.Results.BinaryCodeRateBounds
