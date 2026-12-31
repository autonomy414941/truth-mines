module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Scalar sub-exponential growth and stability under affine rescaling -/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Analysis.SubexponentialGrowth

/-- Canonical sub-exponential growth exponent `Ψ(W) = W * log (log W) / log W`. -/
noncomputable def subexpPsi (W : ℝ) : ℝ :=
  W * Real.log (Real.log W) / Real.log W

/-- Elementary inequality `Real.log w ≤ Real.sqrt w` for `1 ≤ w`. -/
lemma log_le_sqrt_of_one_le {w : ℝ} (hw : 1 ≤ w) : Real.log w ≤ Real.sqrt w := by
  have hsqrt_pos : 0 < Real.sqrt w := Real.sqrt_pos_of_pos (zero_lt_one.trans_le hw)
  have h2 : Real.log w = 2 * Real.log (Real.sqrt w) := by
    rw [Real.sqrt_eq_rpow, Real.log_rpow (zero_lt_one.trans_le hw)]
    ring
  have hu : 0 < Real.sqrt w / 2 := by positivity
  have h3 : Real.log (Real.sqrt w / 2) ≤ Real.sqrt w / 2 - 1 := Real.log_le_sub_one_of_pos hu
  rw [Real.log_div hsqrt_pos.ne' (by norm_num)] at h3
  have hlog2 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp zero_lt_two]
    have hexp := Real.add_one_lt_exp (one_ne_zero)
    linarith
  linarith

lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
    have h := Real.add_one_le_exp (-1 / 2 : ℝ)
    linarith
  have hmul : (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ 1 := by
    calc
      (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ)
        ≤ Real.exp (-1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 1 := by
          rw [← Real.exp_add]
          norm_num
  linarith

lemma self_le_exp (u : ℝ) : u ≤ Real.exp u := by
  linarith [Real.add_one_le_exp u]

/-- For every `W ≥ 16`, `2 ≤ W * Real.log (Real.log W) / Real.log W`. -/
lemma two_le_W_mul_log_log_div_log {W : ℝ} (hW : 16 ≤ W) :
    2 ≤ W * Real.log (Real.log W) / Real.log W := by
  have hW1 : 1 ≤ W := by linarith
  have hW_pos : 0 < W := by linarith
  have hexp2_le16 : Real.exp 2 ≤ 16 := by
    have h4 : Real.exp 2 = (Real.exp (1 / 2 : ℝ)) ^ 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h4]
    calc
      (Real.exp (1 / 2 : ℝ)) ^ 4 ≤ (2 : ℝ) ^ 4 :=
        pow_le_pow_left₀ (Real.exp_pos _).le exp_half_le_two 4
      _ = 16 := by norm_num
  have hlogW_ge2 : 2 ≤ Real.log W := by
    rw [Real.le_log_iff_exp_le hW_pos]
    exact hexp2_le16.trans hW
  have hlogW_pos : 0 < Real.log W := by linarith
  have hlog2_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    exact exp_half_le_two
  have hloglog_ge : (1 / 2 : ℝ) ≤ Real.log (Real.log W) :=
    hlog2_ge_half.trans (Real.log_le_log (by norm_num) hlogW_ge2)
  have hdiv_ge4 : 4 ≤ W / Real.log W := by
    rw [le_div_iff₀ hlogW_pos]
    have h1 : Real.log W ≤ Real.sqrt W := log_le_sqrt_of_one_le hW1
    have h2 : (4 : ℝ) ≤ Real.sqrt W := by
      have h16 : Real.sqrt 16 ≤ Real.sqrt W := Real.sqrt_le_sqrt hW
      have hs16 : Real.sqrt (16 : ℝ) = 4 := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rwa [hs16] at h16
    calc
      4 * Real.log W ≤ Real.sqrt W * Real.sqrt W :=
        mul_le_mul h2 h1 hlogW_pos.le (Real.sqrt_nonneg W)
      _ = W := Real.mul_self_sqrt hW_pos.le
  calc
    (2 : ℝ) = 4 * (1 / 2) := by norm_num
    _ ≤ (W / Real.log W) * Real.log (Real.log W) :=
        mul_le_mul hdiv_ge4 hloglog_ge (by norm_num) (by positivity)
    _ = W * Real.log (Real.log W) / Real.log W := by ring

/-! ### Sub-Exponential Growth Function `subexpPsi W = W * log (log W) / log W` & Affine Shift -/

lemma log_16_ge_2 : (2 : ℝ) ≤ Real.log 16 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h4 : Real.exp 2 = (Real.exp (1 / 2 : ℝ)) ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h4]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le exp_half_le_two 4).trans (by norm_num)

lemma half_le_log_log_of_16_le {W : ℝ} (hW : 16 ≤ W) :
    (1 / 2 : ℝ) ≤ Real.log (Real.log W) := by
  have hlog2 : (2 : ℝ) ≤ Real.log W :=
    log_16_ge_2.trans (Real.log_le_log (by norm_num) hW)
  rw [Real.le_log_iff_exp_le (by linarith)]
  exact exp_half_le_two.trans hlog2

lemma subexpPsi_ge_2 {W : ℝ} (hW : 16 ≤ W) : 2 ≤ subexpPsi W :=
  two_le_W_mul_log_log_div_log hW

lemma subexpPsi_mono {R W : ℝ} (hR : 16 ≤ R) (hRW : R ≤ W) :
    subexpPsi R ≤ subexpPsi W := by
  have hR_pos : 0 < R := by linarith
  have hW_pos : 0 < W := by linarith
  set t₁ : ℝ := Real.log R
  set t₂ : ℝ := Real.log W
  have ht₁_ge2 : 2 ≤ t₁ := log_16_ge_2.trans (Real.log_le_log (by norm_num) hR)
  have ht₁_le_t₂ : t₁ ≤ t₂ := Real.log_le_log hR_pos hRW
  have ht₁_pos : 0 < t₁ := by linarith
  have ht₂_pos : 0 < t₂ := by linarith
  set u : ℝ := t₂ - t₁
  have hu_nn : 0 ≤ u := sub_nonneg.mpr ht₁_le_t₂
  have hW_eq : W = R * Real.exp u := by
    have h1 : Real.exp t₂ = Real.exp (t₁ + u) := by congr 1; dsimp only [u]; ring
    rw [Real.exp_add, Real.exp_log hR_pos, Real.exp_log hW_pos] at h1
    exact h1
  have ht₂_le : t₂ ≤ t₁ * Real.exp u := by
    calc
      t₂ = t₁ + u := by dsimp only [u]; ring
      _ ≤ t₁ + t₁ * u := by nlinarith only [ht₁_ge2, hu_nn]
      _ = t₁ * (1 + u) := by ring
      _ ≤ t₁ * Real.exp u :=
          mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp u]) ht₁_pos.le
  have hdiv_le : R / t₁ ≤ W / t₂ := by
    rw [div_le_div_iff₀ ht₁_pos ht₂_pos, hW_eq]
    have hm := mul_le_mul_of_nonneg_left ht₂_le hR_pos.le
    linarith
  have hlog_le : Real.log t₁ ≤ Real.log t₂ := Real.log_le_log ht₁_pos ht₁_le_t₂
  have hlog_nn : 0 ≤ Real.log t₁ := Real.log_nonneg (by linarith)
  unfold subexpPsi
  have hrw1 : R * Real.log t₁ / t₁ = (R / t₁) * Real.log t₁ := by ring
  have hrw2 : W * Real.log t₂ / t₂ = (W / t₂) * Real.log t₂ := by ring
  change R * Real.log t₁ / t₁ ≤ W * Real.log t₂ / t₂
  rw [hrw1, hrw2]
  exact mul_le_mul hdiv_le hlog_le hlog_nn (div_nonneg hW_pos.le ht₂_pos.le)

lemma subexpPsi_mul_le {W M : ℝ} (hW : 16 ≤ W) (hM : 1 ≤ M) :
    subexpPsi (M * W) ≤ (M * (2 * M + 1)) * subexpPsi W := by
  have hW_pos : 0 < W := by linarith
  have hM_pos : 0 < M := by linarith
  have hMW_pos : 0 < M * W := mul_pos hM_pos hW_pos
  have hlogW_ge2 : 2 ≤ Real.log W := log_16_ge_2.trans (Real.log_le_log (by norm_num) hW)
  have hlogW_pos : 0 < Real.log W := by linarith
  have hW_le_MW : W ≤ M * W := le_mul_of_one_le_left hW_pos.le hM
  have hlogW_le_MW : Real.log W ≤ Real.log (M * W) := Real.log_le_log hW_pos hW_le_MW
  have hlogMW_pos : 0 < Real.log (M * W) := hlogW_pos.trans_le hlogW_le_MW
  have hlogMW_le : Real.log (M * W) ≤ (M + 1) * Real.log W := by
    rw [Real.log_mul hM_pos.ne' hW_pos.ne']
    have hlogM_le : Real.log M ≤ M := by
      rw [Real.log_le_iff_le_exp hM_pos]
      exact self_le_exp M
    nlinarith only [hlogM_le, hlogW_ge2, hM]
  have hloglogMW_le :
      Real.log (Real.log (M * W)) ≤ (2 * M + 1) * Real.log (Real.log W) := by
    have h1 := Real.log_le_log hlogMW_pos hlogMW_le
    rw [Real.log_mul (by linarith) hlogW_pos.ne'] at h1
    have hlogM1 : Real.log (M + 1) ≤ M := by
      rw [Real.log_le_iff_le_exp (by linarith)]
      linarith [Real.add_one_le_exp M]
    have hhalf := half_le_log_log_of_16_le hW
    nlinarith only [h1, hlogM1, hhalf, hM]
  have hdiv_le : (M * W) / Real.log (M * W) ≤ M * (W / Real.log W) := by
    calc
      (M * W) / Real.log (M * W)
        ≤ (M * W) / Real.log W :=
          div_le_div_of_nonneg_left hMW_pos.le hlogW_pos hlogW_le_MW
      _ = M * (W / Real.log W) := mul_div_assoc M W _
  have hloglogMW_nn : 0 ≤ Real.log (Real.log (M * W)) :=
    Real.log_nonneg (by linarith)
  unfold subexpPsi
  calc
    (M * W) * Real.log (Real.log (M * W)) / Real.log (M * W)
      = ((M * W) / Real.log (M * W)) * Real.log (Real.log (M * W)) := by ring
    _ ≤ (M * (W / Real.log W)) * ((2 * M + 1) * Real.log (Real.log W)) :=
        mul_le_mul hdiv_le hloglogMW_le hloglogMW_nn (by positivity)
    _ = (M * (2 * M + 1)) * (W * Real.log (Real.log W) / Real.log W) := by ring

/-- **Affine Shift Bound for `subexpPsi`**:
Whenever `R ≤ A * W + B` with `0 ≤ A` and `0 ≤ B`, setting `R₀ = max R 16` and `W₀ = max W 16`,
`subexpPsi R₀ ≤ ((A + B + 1) * (2 * (A + B + 1) + 1)) * subexpPsi W₀`. -/
lemma subexpPsi_affine_le {R W A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : R ≤ A * W + B) :
    subexpPsi (max R 16) ≤
      ((A + B + 1) * (2 * (A + B + 1) + 1)) * subexpPsi (max W 16) := by
  set R₀ : ℝ := max R 16
  set W₀ : ℝ := max W 16
  set M : ℝ := A + B + 1
  have hR₀_ge16 : 16 ≤ R₀ := le_max_right _ _
  have hW₀_ge16 : 16 ≤ W₀ := le_max_right _ _
  have hM_ge1 : 1 ≤ M := by dsimp only [M]; linarith
  have hR₀_le : R₀ ≤ M * W₀ := by
    refine max_le ?_ ?_
    · have hW_le : W ≤ W₀ := le_max_left _ _
      calc
        R ≤ A * W + B := hR
        _ ≤ A * W₀ + B * 1 := add_le_add (mul_le_mul_of_nonneg_left hW_le hA) (by linarith)
        _ ≤ A * W₀ + B * W₀ + 1 * W₀ := by nlinarith only [hA, hB, hW₀_ge16]
        _ = M * W₀ := by dsimp only [M]; ring
    · nlinarith only [hW₀_ge16, hM_ge1]
  exact (subexpPsi_mono hR₀_ge16 hR₀_le).trans (subexpPsi_mul_le hW₀_ge16 hM_ge1)

end TruthMines.Core.Analysis.SubexponentialGrowth
