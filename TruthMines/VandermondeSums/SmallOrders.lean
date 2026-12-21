module

public import TruthMines.VandermondeSums.Rates
public import TruthMines.Core.InformationTheory.DyadicLog

/-!
# Explicit base-2 rate records for orders 6, 8, 10, and 15
-/

@[expose] public section

noncomputable section

namespace TruthMines.VandermondeSums

open Finset Function Real
open scoped Classical

open TruthMines.Core.InformationTheory.SubsetSum TruthMines.Core.InformationTheory TruthMines.Core.InformationTheory.Grid

private theorem base_vals :
    base 2 = 8 / 3 ∧ base 3 = 16 / 5 ∧ base 4 = 128 / 35 ∧
      base 5 = 256 / 63 ∧ base 7 = 2048 / 429 ∧
      base 8 = 32768 / 6435 ∧ base 10 = 262144 / 46189 := by
  have h1 := base_one
  have h2 := base_succ 1; rw [h1] at h2; norm_num at h2
  have h3 := base_succ 2; rw [h2] at h3; norm_num at h3
  have h4 := base_succ 3; rw [h3] at h4; norm_num at h4
  have h5 := base_succ 4; rw [h4] at h5; norm_num at h5
  have h6 := base_succ 5; rw [h5] at h6; norm_num at h6
  have h7 := base_succ 6; rw [h6] at h7; norm_num at h7
  have h8 := base_succ 7; rw [h7] at h8; norm_num at h8
  have h9 := base_succ 8; rw [h8] at h9; norm_num at h9
  have h10 := base_succ 9; rw [h9] at h10; norm_num at h10
  exact ⟨h2, h3, h4, h5, h7, h8, h10⟩

private theorem six_slack : vandermondeEvenBound 3 1 < 0.30949 * log 2 := by
  rcases base_vals with ⟨_, hb3, hb4, _, _, _, _⟩
  have hu16 := log_upper (n := 16) (d := 5) (x := 1163150810) (by decide +kernel)
  have hl7 := log_lower (n := 7) (d := 2) (x := 1252762968) (by decide +kernel)
  norm_num [Grid.val, Grid.scale] at hu16 hl7
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  have hden_eq : log (16 / 5 : ℝ) + 2 * log 2 - log (128 / 35 : ℝ) = log (7 / 2 : ℝ) := by
    symm
    have hmul : (7 / 2 : ℝ) = (16 / 5 : ℝ) * 2 ^ 2 / (128 / 35 : ℝ) := by norm_num
    rw [hmul, log_div (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num),
      log_pow]
    push_cast
    ring
  have hsub_eq : log (128 / 35 : ℝ) - log 2 = log (64 / 35 : ℝ) := by
    rw [← log_div (by norm_num) (by norm_num)]
    norm_num
  have hu64 : log (64 / 35 : ℝ) < 3 * (0.30949 * log 2) := by
    have hl2 := log_lower (n := 2) (d := 1) (x := 693147180) (by decide +kernel)
    have h64 : log (64 / 35 : ℝ) ≤ 64 / 35 - 1 := log_le_sub_one_of_pos (by norm_num)
    norm_num [Grid.val, Grid.scale] at hl2
    linarith
  unfold vandermondeEvenBound
  rw [hb3, base_one, hb4, hden_eq, hsub_eq]
  apply max_lt
  · rw [div_lt_iff₀ (by push_cast; linarith)]
    push_cast
    nlinarith
  · rw [div_lt_iff₀ (by norm_num)]
    push_cast
    linarith

/-- Binary 6-subset-sum designs have asymptotic rate at most `0.30949` bits per coordinate. -/
theorem six_design_rate :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Type) [Fintype A] (f : A → Word n),
      Design 3 f → (Fintype.card A : ℝ) ≤ exp ((n : ℝ) * (0.30949 * log 2)) :=
  even_vandermonde_rate (by decide : 2 ≤ 3) (by decide : 1 ≤ 1) six_slack

private theorem eight_slack : vandermondeEvenBound 4 1 < 0.255681 * log 2 := by
  rcases base_vals with ⟨_, _, hb4, hb5, _, _, _⟩
  have hu128_63 := log_upper (n := 128) (d := 63) (x := 708895538) (by decide +kernel)
  have hl2 := log_lower (n := 2) (d := 1) (x := 693147180) (by decide +kernel)
  norm_num [Grid.val, Grid.scale] at hu128_63 hl2
  have hden_eq : log (128 / 35 : ℝ) + 2 * log 2 - log (256 / 63 : ℝ) = log (18 / 5 : ℝ) := by
    symm
    have hmul : (18 / 5 : ℝ) = (128 / 35 : ℝ) * 2 ^ 2 / (256 / 63 : ℝ) := by norm_num
    rw [hmul, log_div (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num),
      log_pow]
    push_cast
    ring
  have hsub_eq : log (256 / 63 : ℝ) - log 2 = log (128 / 63 : ℝ) := by
    rw [← log_div (by norm_num) (by norm_num)]
    norm_num
  have hSb_lt_Pb : log 2 < log (128 / 63 : ℝ) := log_lt_log (by norm_num) (by norm_num)
  have hPb_lt_P : log (128 / 63 : ℝ) < log (128 / 35 : ℝ) :=
    log_lt_log (by norm_num) (by norm_num)
  have hlg18 : 0 < log (18 / 5 : ℝ) := log_pos (by norm_num)
  have hbranch :
      log (128 / 35 : ℝ) * log 2 / ((4 : ℕ) * log (18 / 5 : ℝ)) ≤
        log (128 / 63 : ℝ) / (4 : ℕ) := by
    have hden_pos : (0 : ℝ) < (4 : ℕ) * log (18 / 5 : ℝ) := by positivity
    rw [div_le_div_iff₀ hden_pos (by norm_num)]
    have hid : log (128 / 63 : ℝ) * ((4 : ℕ) * log (18 / 5 : ℝ)) -
        log (128 / 35 : ℝ) * log 2 * (4 : ℕ) =
        4 * (log (128 / 35 : ℝ) - log (128 / 63 : ℝ)) *
          (log (128 / 63 : ℝ) - log 2) := by
      rw [← hden_eq, ← hsub_eq]
      push_cast
      ring
    nlinarith
  have hcorner : log (128 / 63 : ℝ) / (4 : ℕ) < 0.255681 * log 2 := by
    rw [div_lt_iff₀ (by norm_num)]
    push_cast
    linarith
  unfold vandermondeEvenBound
  rw [hb4, base_one, hb5, hden_eq, hsub_eq]
  exact max_lt (hbranch.trans_lt hcorner) hcorner

/-- Binary 8-subset-sum designs have asymptotic rate at most `0.255681` bits per coordinate. -/
theorem eight_design_rate :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Type) [Fintype A] (f : A → Word n),
      Design 4 f → (Fintype.card A : ℝ) ≤ exp ((n : ℝ) * (0.255681 * log 2)) :=
  even_vandermonde_rate (by decide : 2 ≤ 4) (by decide : 1 ≤ 1) eight_slack

private theorem ten_slack : vandermondeEvenBound 5 2 < 0.220373 * log 2 := by
  rcases base_vals with ⟨hb2, _, _, hb5, hb7, _, _⟩
  have hu256 := log_upper (n := 256) (d := 63) (x := 1402042719) (by decide +kernel)
  have hu8 := log_upper (n := 8) (d := 3) (x := 980829254) (by decide +kernel)
  have hl1144 := log_lower (n := 1144) (d := 189) (x := 1800539156) (by decide +kernel)
  have hl2 := log_lower (n := 2) (d := 1) (x := 693147180) (by decide +kernel)
  norm_num [Grid.val, Grid.scale] at hu256 hu8 hl1144 hl2
  have hden_eq : log (256 / 63 : ℝ) + 2 * log (8 / 3 : ℝ) - log (2048 / 429 : ℝ) =
      log (1144 / 189 : ℝ) := by
    symm
    have hmul : (1144 / 189 : ℝ) = (256 / 63 : ℝ) * (8 / 3 : ℝ) ^ 2 / (2048 / 429 : ℝ) := by
      norm_num
    rw [hmul, log_div (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num),
      log_pow]
    push_cast
    ring
  have hsub_eq : log (2048 / 429 : ℝ) - log (8 / 3 : ℝ) = log (256 / 143 : ℝ) := by
    rw [← log_div (by norm_num) (by norm_num)]
    norm_num
  have h256_143 : log (256 / 143 : ℝ) ≤ 256 / 143 - 1 := log_le_sub_one_of_pos (by norm_num)
  have hlog256_0 : 0 ≤ log (256 / 63 : ℝ) := log_nonneg (by norm_num)
  have hlog8_0 : 0 ≤ log (8 / 3 : ℝ) := log_nonneg (by norm_num)
  unfold vandermondeEvenBound
  rw [hb5, hb2, hb7, hden_eq, hsub_eq]
  apply max_lt
  · rw [div_lt_iff₀ (by push_cast; linarith)]
    push_cast
    nlinarith
  · rw [div_lt_iff₀ (by norm_num)]
    push_cast
    linarith

/-- Binary 10-subset-sum designs have asymptotic rate at most `0.220373` bits per coordinate. -/
theorem ten_design_rate :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Type) [Fintype A] (f : A → Word n),
      Design 5 f → (Fintype.card A : ℝ) ≤ exp ((n : ℝ) * (0.220373 * log 2)) :=
  even_vandermonde_rate (by decide : 2 ≤ 5) (by decide : 1 ≤ 2) ten_slack

private theorem fifteen_slack : vandermondeOddBound 8 2 < 0.16507 * log 2 := by
  rcases base_vals with ⟨hb2, _, _, _, _, hb8, hb10⟩
  have huB8 := log_upper (n := 32768) (d := 6435) (x := 1627700589) (by decide +kernel)
  have hu8 := log_upper (n := 8) (d := 3) (x := 980829254) (by decide +kernel)
  have hl8 := log_lower (n := 8) (d := 3) (x := 980829252) (by decide +kernel)
  have hu360 := log_upper (n := 360) (d := 323) (x := 108451709) (by decide +kernel)
  have hl2 := log_lower (n := 2) (d := 1) (x := 693147180) (by decide +kernel)
  norm_num [Grid.val, Grid.scale] at huB8 hu8 hl8 hu360 hl2
  have hrat : log (262144 / 46189 : ℝ) - log (32768 / 6435 : ℝ) = log (360 / 323 : ℝ) := by
    rw [← log_div (by norm_num) (by norm_num)]
    norm_num
  have hden_eq : ((8 : ℕ) - 1 : ℝ) * log (32768 / 6435 : ℝ) +
      (2 * (8 : ℕ) - 1 : ℝ) * log (8 / 3 : ℝ) -
      ((8 : ℕ) - 1 : ℝ) * log (262144 / 46189 : ℝ) =
      15 * log (8 / 3 : ℝ) - 7 * log (360 / 323 : ℝ) := by
    push_cast
    linarith [hrat]
  have hsub_eq : log (262144 / 46189 : ℝ) - log (8 / 3 : ℝ) =
      log (32768 / 6435 : ℝ) + log (360 / 323 : ℝ) - log (8 / 3 : ℝ) := by
    linarith [hrat]
  have hlogB8_0 : 0 ≤ log (32768 / 6435 : ℝ) := log_nonneg (by norm_num)
  have hlog8_0 : 0 ≤ log (8 / 3 : ℝ) := log_nonneg (by norm_num)
  unfold vandermondeOddBound
  rw [hb8, hb2, hb10, hden_eq, hsub_eq]
  apply max_lt
  · rw [div_lt_iff₀ (by linarith)]
    nlinarith
  · rw [div_lt_iff₀ (by norm_num)]
    push_cast
    linarith

/-- Binary 15-subset-sum designs have asymptotic rate at most `0.16507` bits per coordinate. -/
theorem fifteen_tests_rate :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Type) [Fintype A] (f : A → Word n),
      Tests 15 f → (Fintype.card A : ℝ) ≤ exp ((n : ℝ) * (0.16507 * log 2)) :=
  odd_vandermonde_rate (s := 8) (m := 2) (by decide) (by decide) fifteen_slack

end TruthMines.VandermondeSums
