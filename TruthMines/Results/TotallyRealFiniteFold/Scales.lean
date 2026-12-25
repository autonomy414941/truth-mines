module

public import TruthMines.Results.TotallyRealFiniteFold.IndexLimit

/-!
# Choosing the scales in the two Pell tests

First choose the elliptic index multiplier k. Then fix the power r used
for the allowance and the power q in the Pell comparison. Only after these
choices do we need to impose a lower threshold on the large conjugate.
Finally translate the natural-number input by a constant offset.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.TotallyRealFiniteFold

open Real

theorem choose_scales {a B D : ℝ} (ha : 0 < a) (hb : 1 ≤ B) (hd : 1 ≤ D) :
    ∃ k r q : ℕ, ∀ n : ℕ, 1 ≤ n →
      exp (B * (((k * n : ℕ) : ℝ) + 1)) ≤ exp (2 * n) ^ r ∧
      exp (D * n) ^ 2 ≤ ((2 : ℝ) ^ n) ^ q ∧
      4 ≤ exp (a * ((k * n : ℕ) : ℝ) ^ 2) ∧
      ((8 * exp (D * n)) ^ n) ^ 2 ≤ exp (a * ((k * n : ℕ) : ℝ) ^ 2) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max 1 ((2 * (log 8 + D) + 4) / a))
  have hk1 := (le_max_left ..).trans hk.le
  have hk2 := (div_le_iff₀ ha).mp ((le_max_right ..).trans hk.le)
  have hk3 : 2 * (log 8 + D) + 4 ≤ a * k ^ 2 := by
    nlinarith only [hk2, mul_le_mul_of_nonneg_left
      (le_self_pow₀ (n := 2) hk1 (by decide)) ha.le]
  obtain ⟨r, hr⟩ := exists_nat_gt (B * (k + 1 : ℝ))
  have h2 : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨q, hq⟩ := exists_nat_gt (2 * D / log 2)
  have hq' := (div_lt_iff₀ h2).mp hq
  refine ⟨k, r, q, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 := zero_le_one.trans hn1
  have h8 : 0 ≤ log 8 := log_nonneg (by norm_num)
  have hh := mul_le_mul_of_nonneg_right hk3 (sq_nonneg (n : ℝ))
  have hn2 : (n : ℝ) ≤ n ^ 2 := le_self_pow₀ hn1 (by decide)
  have hn3 : 1 ≤ (n : ℝ) ^ 2 := hn1.trans hn2
  simp only [Nat.cast_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← exp_nat_mul, exp_le_exp]
    nlinarith only [mul_le_mul_of_nonneg_right hr.le hn0,
      mul_le_mul_of_nonneg_left hn1 (zero_le_one.trans hb),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) r) hn0]
  · have he : (2 : ℝ) ^ n = exp (n * log 2) := by
      rw [exp_nat_mul, exp_log (by norm_num)]
    rw [he, ← exp_nat_mul, ← exp_nat_mul, exp_le_exp]
    norm_num
    nlinarith only [mul_le_mul_of_nonneg_right hq'.le hn0]
  · apply le_trans _ (add_one_le_exp _)
    nlinarith only [hh, hn3, mul_nonneg (add_nonneg h8 (zero_le_one.trans hd))
      (sq_nonneg (n : ℝ))]
  · rw [show (8 : ℝ) = exp (log 8) from (exp_log (by norm_num)).symm,
      ← exp_add, ← exp_nat_mul, sq, ← exp_add, exp_le_exp]
    nlinarith only [hh, mul_le_mul_of_nonneg_left hn2 h8, sq_nonneg (n : ℝ)]

theorem choose_offset (N d : ℕ) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → (N : ℝ) ≤ exp n ∧
      (d : ℝ) * (16 * (1 + (n : ℝ) ^ 2)) ^ d ≤ exp (2 * n) := by
  obtain ⟨x₀, hx, hh⟩ := exp_dominates (d * (32 : ℝ) ^ d) (2 * d)
  obtain ⟨n₀, hn⟩ := exists_nat_gt (max x₀ (N : ℝ))
  have hl := (le_max_left ..).trans hn.le
  refine ⟨n₀, by exact_mod_cast hx.trans hl, fun n he => ?_⟩
  have hm : (n₀ : ℝ) ≤ n := by exact_mod_cast he
  have hn' := hx.trans (hl.trans hm)
  refine ⟨le_trans ((le_max_right ..).trans (hn.le.trans hm)) (by linarith [add_one_le_exp n]), ?_⟩
  have hc : 16 * (1 + (n : ℝ) ^ 2) ≤ 32 * (n : ℝ) ^ 2 := by nlinarith
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hc d) (Nat.cast_nonneg d)).trans
  rw [mul_pow, ← pow_mul, ← mul_assoc]
  exact (hh n (hl.trans hm)).le.trans (exp_le_exp.mpr (by linarith))

end TruthMines.Results.TotallyRealFiniteFold
