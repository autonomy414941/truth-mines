/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.MultiWordShiftLowerBound

/-!
# Extended Sub-Threshold Blackburn Plateaus and Exact `1 / 6` Exceptional Alphabet Density

Open Problem 2 of Yeow Meng Chee (*"A Proof of Blackburn's Conjecture on Non-Overlapping Codes"*,
`arXiv:2611.28776`, Section IV) asks to determine all pairs `(q, n)` with `S_n(q) > B_n(q)`, and
`CheeExceptionalAlphabetDensityQuestion` asks whether the quadratic density
`lim_{n → ∞} |ℰ_n| / n^2` of the exceptional alphabet set `ℰ_n = {q ≥ 2 : S_n(q) > B_n(q)}` exists.

In `SubThresholdBands.lean`, single-word shifts and fixed-width plateaus established the sandwich
`1 / 8 ≤ liminf |ℰ_n| / n^2 ≤ limsup |ℰ_n| / n^2 ≤ 7 / 24`. Together with the wide multi-word-shift
exceptional bands of `MultiWordShiftLowerBound.lean` (`q ≥ (b - 1)(n - 1) + ⌊√(2 b n)⌋ + 3 ⌊√n⌋`),
this module settles `CheeExceptionalAlphabetDensityQuestion` completely by proving that the limit
exists and equals `1 / 6`:

1. **Extended Sub-Threshold Blackburn Plateaus (`maxNonOverlappingCard_eq_blackburnBound_of_sqrtPlateau`)**:
   for every `n ≥ 6`, every `4 ⌊√n⌋ + 12 ≤ b ≤ ⌊n / 2⌋ - 1`, and every `q` satisfying
   `(b - 1)(n - 1) ≤ q` and `q + 3 ⌊√(n ⌊√n⌋ + 1)⌋ + 6 ≤ (b - 1)(n - 1) + ⌊√(2 b n)⌋`, one has
   `q < q_0(n)` and `S_n(q) = B_n(q)`, proved by a three-regime partition-profile analysis:
   - `F.r 1 ≤ b - 1`: skewed cumulative-excess bound (`profile_size_le_blackburnBound_of_skewed`),
   - `F.r 1 = b`: multi-level `cumS`/`cumT` negative-definite quadratic form collapsed to a single
     weighted linear combination via `2 (M_{k,j} c_2^2 - M_{2,2} c_k c_j) ≥ 0`,
   - `b + 1 ≤ F.r 1 ≤ F.l 1`: parameterized overlap-free root-tail inequality at
     `λ = (q - b - 1) / q`.
2. **Pure-`ℕ` Fubini Summation of `⌊√(2 b n)⌋` (`three_mul_sum_sqrt_bounds`)**:
   counting lattice pairs `(b, t)` with `t^2 ≤ 2 b n` yields
   `n^2 ≤ 3 ∑_{b=1}^{⌊n/2⌋ - 1} ⌊√(2 b n)⌋ + 6 n` and `3 ∑_{b=1}^{⌊n/2⌋ - 1} ⌊√(2 b n)⌋ ≤ n^2`
   for all `n ≥ 6` without integrals or `Real.sqrt`.
3. **Explicit Non-Asymptotic Two-Sided `n^2 / 6` Bounds (`card_exceptionalAlphabets_sixth_bounds`)
   and Exact Asymptotic Limit (`tendsto_exceptionalAlphabets_density`)**:
   for every `n ≥ 6`,
   `n^2 / 6 - 5 n (⌊√n⌋ + 1) ≤ |ℰ_n| ≤ n^2 / 6 + 9 n (⌊√(n ⌊√n⌋ + 1)⌋ + 1)`,
   whence `lim_{n → ∞} |ℰ_n| / n^2 = 1 / 6`.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes

open scoped BigOperators

/-! ### 1. Exact Top-Band Identity and Plateau Domain Estimates -/

/-- For every `n ≥ 6`, the top sub-threshold band ceiling `(n / 2 - 1) * (n - 1)` coincides
identically with `blackburnThreshold n`. -/
lemma pred_half_mul_pred_eq_blackburnThreshold {n : ℕ} (hn : 6 ≤ n) :
    (n / 2 - 1) * (n - 1) = blackburnThreshold n := by
  rw [blackburnThreshold_of_ge_five (by omega)]
  by_cases hpar : n % 2 = 0
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    have hk3 : 3 ≤ k := by omega
    have h1 : 2 * k / 2 = k := by omega
    have h2 : (2 * k + 1) / 2 = k := by omega
    rw [h1, h2]
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
    simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega,
      show 2 * (m + 3) - 1 = 2 * m + 5 by omega]
    ring
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    have hk3 : 3 ≤ k := by omega
    have h1 : (2 * k + 1) / 2 = k := by omega
    have h2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [h1, h2]
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
    simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega,
      show 2 * (m + 3) + 1 - 1 = 2 * m + 6 by omega]
    ring

/-- For every `n ≥ 7`, `Nat.sqrt (2 * (n / 2 - 1) * n) = n - 2`. -/
lemma sqrt_two_pred_half_mul_eq {n : ℕ} (hn : 7 ≤ n) :
    Nat.sqrt (2 * (n / 2 - 1) * n) = n - 2 := by
  apply le_antisymm
  · by_contra hgt
    have hge : n - 1 ≤ Nat.sqrt (2 * (n / 2 - 1) * n) := by omega
    have hsq := Nat.le_sqrt.mp hge
    have h1 : 2 * (n / 2 - 1) ≤ n - 2 := by omega
    have h2 : 2 * (n / 2 - 1) * n ≤ (n - 2) * n := Nat.mul_le_mul_right n h1
    have h3 : (n - 2) * n < (n - 1) * (n - 1) := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
      simp only [show m + 7 - 2 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega]
      nlinarith
    omega
  · apply Nat.le_sqrt.mpr
    by_cases hpar : n % 2 = 0
    · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
      have h1 : 2 * (m + 4) / 2 - 1 = m + 3 := by omega
      have h2 : 2 * (m + 4) - 2 = 2 * m + 6 := by omega
      rw [h1, h2]; nlinarith
    · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
      have h1 : (2 * (m + 3) + 1) / 2 - 1 = m + 2 := by omega
      have h2 : 2 * (m + 3) + 1 - 2 = 2 * m + 5 := by omega
      rw [h1, h2]; nlinarith

private lemma sqrtPlateau_domain_estimates {q n b : ℕ} (hn : 6 ≤ n)
    (hb_lo : 4 * Nat.sqrt n + 12 ≤ b) (hb_hi : b ≤ n / 2 - 1)
    (hq_lo : (b - 1) * (n - 1) ≤ q)
    (hq_hi : q + 3 * Nat.sqrt (n * Nat.sqrt n + 1) + 6 ≤
      (b - 1) * (n - 1) + Nat.sqrt (2 * b * n)) :
    9 ≤ Nat.sqrt n ∧ 98 ≤ n ∧ 48 ≤ b ∧ 2 * b + 2 ≤ n ∧ 16 * n ≤ b ^ 2 ∧
      q < b * (n - 1) ∧ q < blackburnThreshold n ∧
      (q - (b - 1) * (n - 1)) + 8 ≤ n ∧
      (q - (b - 1) * (n - 1)) ^ 2 ≤ 2 * b * n ∧
      64 * n ≤ 2 * b * n - (q - (b - 1) * (n - 1)) ^ 2 ∧
      36 * n ^ 2 ≤ b * (2 * b * n - (q - (b - 1) * (n - 1)) ^ 2) := by
  obtain ⟨sn, hsn_def⟩ : ∃ sn, sn = Nat.sqrt n := ⟨_, rfl⟩
  have hsn_sq : sn ^ 2 ≤ n := by rw [hsn_def]; simpa [sq] using Nat.sqrt_le n
  have hn_lt : n < (sn + 1) ^ 2 := by rw [hsn_def]; simpa [sq] using Nat.lt_succ_sqrt n
  have h2b2 : 2 * b + 2 ≤ n := by omega
  have hsn9 : 9 ≤ sn := by
    have h1 : 8 * sn + 26 ≤ n := by rw [← hsn_def] at hb_lo; omega
    have h2 : n ≤ sn * sn + 2 * sn := by
      have : (sn + 1) ^ 2 = sn * sn + 2 * sn + 1 := by ring
      omega
    by_contra hlt
    have : sn ≤ 8 := by omega
    interval_cases sn <;> omega
  have hb48 : 48 ≤ b := by rw [← hsn_def] at hb_lo; omega
  have hn98 : 98 ≤ n := by omega
  have hb2_16n : 16 * n ≤ b ^ 2 := by
    have h4 : 4 * (sn + 1) ≤ b := by rw [← hsn_def] at hb_lo; omega
    calc
      16 * n ≤ 16 * (sn + 1) ^ 2 := Nat.mul_le_mul_left 16 (le_of_lt hn_lt)
      _ = (4 * (sn + 1)) ^ 2 := by ring
      _ ≤ b ^ 2 := Nat.pow_le_pow_left h4 2
  have hs2bn_le : Nat.sqrt (2 * b * n) ≤ n - 2 := by
    calc
      Nat.sqrt (2 * b * n) ≤ Nat.sqrt (2 * (n / 2 - 1) * n) :=
        Nat.sqrt_le_sqrt (Nat.mul_le_mul_right n (Nat.mul_le_mul_left 2 hb_hi))
      _ = n - 2 := sqrt_two_pred_half_mul_eq (by omega)
  obtain ⟨s, hs_def⟩ : ∃ s, s = q - (b - 1) * (n - 1) := ⟨_, rfl⟩
  obtain ⟨v, hv_def⟩ : ∃ v, v = Nat.sqrt (n * sn + 1) := ⟨_, rfl⟩
  rw [← hsn_def, ← hv_def] at hq_hi
  have hs_buf : s + (3 * v + 6) ≤ Nat.sqrt (2 * b * n) := by omega
  have hs8 : s + 8 ≤ n := by omega
  have hbn1_eq : (b - 1) * (n - 1) + (n - 1) = b * (n - 1) := by
    obtain ⟨b', hb'⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    rw [hb', Nat.add_sub_cancel]; ring
  have hq_lt_bn1 : q < b * (n - 1) := by omega
  have hq_lt_q0 : q < blackburnThreshold n := by
    rw [← pred_half_mul_pred_eq_blackburnThreshold hn]
    exact lt_of_lt_of_le hq_lt_bn1 (Nat.mul_le_mul_right (n - 1) hb_hi)
  have hs_buf_sq : (s + (3 * v + 6)) ^ 2 ≤ 2 * b * n := by
    calc
      (s + (3 * v + 6)) ^ 2 ≤ (Nat.sqrt (2 * b * n)) ^ 2 := Nat.pow_le_pow_left hs_buf 2
      _ ≤ 2 * b * n := by simpa [sq] using Nat.sqrt_le (2 * b * n)
  have hs2_le : s ^ 2 ≤ 2 * b * n := by
    have : s ^ 2 ≤ (s + (3 * v + 6)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    exact this.trans hs_buf_sq
  have hbuf2_le : (3 * v + 6) ^ 2 ≤ 2 * b * n - s ^ 2 := by
    have hexp : (s + (3 * v + 6)) ^ 2 = s ^ 2 + 2 * s * (3 * v + 6) + (3 * v + 6) ^ 2 := by ring
    omega
  have h9nsn_le_buf2 : 9 * n * sn ≤ (3 * v + 6) ^ 2 := by
    have hv_lt : n * sn + 1 < (v + 1) ^ 2 := by
      rw [hv_def]; simpa [sq] using Nat.lt_succ_sqrt (n * sn + 1)
    have h1 : n * sn ≤ v ^ 2 + 2 * v := by
      have : (v + 1) ^ 2 = v ^ 2 + 2 * v + 1 := by ring
      omega
    calc
      9 * n * sn = 9 * (n * sn) := by ring
      _ ≤ 9 * (v ^ 2 + 2 * v) := Nat.mul_le_mul_left 9 h1
      _ ≤ (3 * v + 6) ^ 2 := by
          have : (3 * v + 6) ^ 2 = 9 * (v ^ 2 + 2 * v) + 18 * v + 36 := by ring
          omega
  have h9nsn_U : 9 * n * sn ≤ 2 * b * n - s ^ 2 := h9nsn_le_buf2.trans hbuf2_le
  have h64n : 64 * n ≤ 2 * b * n - s ^ 2 := by
    have : 64 * n ≤ 9 * n * sn := by
      calc
        64 * n ≤ 81 * n := Nat.mul_le_mul_right n (by norm_num)
        _ = 9 * n * 9 := by ring
        _ ≤ 9 * n * sn := Nat.mul_le_mul_left (9 * n) hsn9
    exact this.trans h9nsn_U
  have h36n2 : 36 * n ^ 2 ≤ b * (2 * b * n - s ^ 2) := by
    have hb_sn : 4 * sn + 12 ≤ b := by rw [hsn_def]; exact hb_lo
    have h1 : (sn + 1) ^ 2 ≤ sn ^ 2 + 3 * sn := by
      have : (sn + 1) ^ 2 = sn ^ 2 + 2 * sn + 1 := by ring
      omega
    calc
      36 * n ^ 2 ≤ 36 * n * (sn + 1) ^ 2 := by
          rw [sq n, ← Nat.mul_assoc]
          exact Nat.mul_le_mul_left (36 * n) (le_of_lt hn_lt)
      _ ≤ 36 * n * (sn ^ 2 + 3 * sn) := Nat.mul_le_mul_left (36 * n) h1
      _ = (4 * sn + 12) * (9 * n * sn) := by ring
      _ ≤ b * (2 * b * n - s ^ 2) := Nat.mul_le_mul hb_sn h9nsn_U
  rw [← hsn_def, ← hs_def]
  exact ⟨hsn9, hn98, hb48, h2b2, hb2_16n, hq_lt_bn1, hq_lt_q0, hs8, hs2_le, h64n, h36n2⟩

/-! ### 2. Case 2 (`F.r 1 = b`): Multi-Level `cumS`/`cumT` Quadratic Form Collapse -/

private lemma pow_add_one_ge_three_term_nat (a m : ℕ) (hm : 2 ≤ m) :
    2 * a ^ m + 2 * m * a ^ (m - 1) + m * (m - 1) * a ^ (m - 2) ≤ 2 * (a + 1) ^ m := by
  induction' m with m ih
  · omega
  · by_cases hm1 : m = 1
    · subst hm1; ring_nf; omega
    · have hm2 : 2 ≤ m := by omega
      obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
      have hstep := Nat.mul_le_mul_right (a + 1) (ih hm2)
      simp only [show j + 2 - 1 = j + 1 by omega, show j + 2 - 2 = j by omega] at hstep
      simp only [show j + 2 + 1 = j + 3 by omega, show j + 3 - 1 = j + 2 by omega,
        show j + 3 - 2 = j + 1 by omega]
      have hrhs : 2 * (a + 1) ^ (j + 2) * (a + 1) = 2 * (a + 1) ^ (j + 3) := by
        rw [show j + 3 = (j + 2) + 1 by omega, pow_succ]; ring
      rw [hrhs] at hstep
      refine le_trans ?_ hstep
      have hdiff : (2 * a ^ (j + 3) + 2 * (j + 3) * a ^ (j + 2) +
            (j + 3) * (j + 2) * a ^ (j + 1)) +
          (j + 2) * (j + 1) * a ^ j =
          (2 * a ^ (j + 2) + 2 * (j + 2) * a ^ (j + 1) +
            (j + 2) * (j + 1) * a ^ j) * (a + 1) := by
        rw [show j + 3 = (j + 2) + 1 by omega, show j + 2 = (j + 1) + 1 by omega]
        simp only [pow_succ]; ring
      omega

private lemma case2_matrix_dom {b m W c2 dk dj : ℝ}
    (hb : 4 ≤ b) (hm : 6 ≤ m) (hW : 0 ≤ W) (hc2_pos : 0 ≤ c2)
    (hmb_2c2 : 2 * c2 ≤ m * b) (hdk : 0 ≤ dk) (hdj : 0 ≤ dj)
    (hS_le : dk + dj ≤ m) (hck : 0 ≤ c2 - dk * b) (hcj : 0 ≤ c2 - dj * b) :
    (m * W) * (c2 - dk * b) * (c2 - dj * b) ≤
      ((m - (dk + dj)) * (W + (dk + dj) * b)) * c2 ^ 2 := by
  suffices h2 : 0 ≤ 2 * (((m - (dk + dj)) * (W + (dk + dj) * b)) * c2 ^ 2 -
      (m * W) * (c2 - dk * b) * (c2 - dj * b)) by linarith
  have hid : 2 * (((m - (dk + dj)) * (W + (dk + dj) * b)) * c2 ^ 2 -
      (m * W) * (c2 - dk * b) * (c2 - dj * b)) =
      2 * b * c2 ^ 2 * (dk + dj) * (m - (dk + dj)) +
      W * m * b * (dk * (c2 - dj * b) + dj * (c2 - dk * b)) +
      W * c2 * (dk + dj) * (m * b - 2 * c2) := by ring
  rw [hid]; clear hid
  have h1 : 0 ≤ 2 * b * c2 ^ 2 * (dk + dj) * (m - (dk + dj)) :=
    mul_nonneg (by positivity) (by linarith)
  have h2 : 0 ≤ W * m * b * (dk * (c2 - dj * b) + dj * (c2 - dk * b)) :=
    mul_nonneg (by positivity) (add_nonneg (mul_nonneg hdk hcj) (mul_nonneg hdj hck))
  have h3 : 0 ≤ W * c2 * (dk + dj) * (m * b - 2 * c2) :=
    mul_nonneg (by positivity) (by linarith)
  linarith

private lemma case2_binom_poly {b n s : ℝ}
    (hb48 : 48 ≤ b) (h2b2 : 2 * b + 2 ≤ n) (hs0 : 0 ≤ s) (hs_le : s ≤ n)
    (hU64 : 64 * n ≤ 2 * b * n - s ^ 2)
    (hbU36 : 36 * n ^ 2 ≤ b * (2 * b * n - s ^ 2)) :
    let a := (b - 1) * (n - 1) - b + s
    let c2 := n - 1 - s
    let M22 := (n - 4) * (2 * a - (n - 3) * b)
    c2 ^ 2 * a ^ 2 <
      M22 * (-2 * a ^ 2 + 2 * (b - 1) * (n - 1) * a + (b - 1) * (n - 1) * (n - 2)) := by
  intro a c2 M22
  have hn98 : 98 ≤ n := by linarith
  obtain ⟨U, hU_def⟩ : ∃ U : ℝ, U = 2 * b * n - s ^ 2 := ⟨_, rfl⟩
  rw [← hU_def] at hU64 hbU36
  have hU_nn : 0 ≤ U := by linarith
  obtain ⟨qc2, hqc2_def⟩ : ∃ qc2 : ℝ, qc2 =
      b ^ 2 * n ^ 2 - 4 * b ^ 2 * n + 4 * b ^ 2 + 2 * b * n * s - 18 * b * n -
        4 * b * s + 44 * b - 2 * n ^ 2 + 28 * n + s ^ 2 - 12 * s - 26 := ⟨_, rfl⟩
  obtain ⟨rc2, hrc2_def⟩ : ∃ rc2 : ℝ, rc2 =
      -6 * b ^ 3 * n ^ 2 + 20 * b ^ 3 * n - 16 * b ^ 3 - 8 * b ^ 2 * n ^ 3 +
        6 * b ^ 2 * n ^ 2 * s + 84 * b ^ 2 * n ^ 2 - 38 * b ^ 2 * n * s -
        172 * b ^ 2 * n + 48 * b ^ 2 * s + 44 * b ^ 2 - b * n ^ 4 +
        2 * b * n ^ 3 * s + 22 * b * n ^ 3 - 38 * b * n ^ 2 * s -
        125 * b * n ^ 2 + 136 * b * n * s + 140 * b * n - 76 * b * s - 36 * b +
        n ^ 4 - 2 * n ^ 3 * s - 12 * n ^ 3 + 26 * n ^ 2 * s + 36 * n ^ 2 -
        52 * n * s - 40 * n + 28 * s + 15 := ⟨_, rfl⟩
  have hdiv_id : M22 * (-2 * a ^ 2 + 2 * (b - 1) * (n - 1) * a +
        (b - 1) * (n - 1) * (n - 2)) - c2 ^ 2 * a ^ 2 = qc2 * U + rc2 := by
    dsimp only [M22, a, c2]
    rw [hqc2_def, hrc2_def, hU_def]; ring
  suffices h4 : 0 < 4 * (qc2 * U + rc2) by linarith
  have h2qc2 : b ^ 2 * n ^ 2 ≤ 2 * qc2 := by
    have hid1 : 2 * qc2 - b ^ 2 * n ^ 2 =
        b * n * (b * n - 8 * b - 36 - n) +
        n * (b * n - 4 * n + 32) +
        4 * b * s * (n - 2) +
        (24 * n - 24 * s) +
        (8 * b ^ 2 + 88 * b + 2 * s ^ 2 - 52) := by
      rw [hqc2_def]; ring
    have hbn1 : 8 * b + 36 + n ≤ b * n := by
      have : 48 * n ≤ b * n := mul_le_mul_of_nonneg_right hb48 (by linarith)
      linarith
    have hbn2 : 4 * n ≤ b * n := mul_le_mul_of_nonneg_right (by linarith : 4 ≤ b) (by linarith)
    have hp1 : 0 ≤ b * n * (b * n - 8 * b - 36 - n) := mul_nonneg (by positivity) (by linarith)
    have hp2 : 0 ≤ n * (b * n - 4 * n + 32) := mul_nonneg (by linarith) (by linarith)
    have hp3 : 0 ≤ 4 * b * s * (n - 2) := mul_nonneg (by positivity) (by linarith)
    have hp4 : 0 ≤ 24 * n - 24 * s := by linarith
    have hp5 : 0 ≤ 8 * b ^ 2 + 88 * b + 2 * s ^ 2 - 52 := by
      have : (0 : ℝ) ≤ b ^ 2 := sq_nonneg b
      have : (0 : ℝ) ≤ s ^ 2 := sq_nonneg s
      linarith
    linarith
  have h4qc2U : 64 * b ^ 2 * n ^ 3 + 36 * b * n ^ 4 ≤ 4 * qc2 * U := by
    have hm1 : 2 * b ^ 2 * n ^ 2 * U ≤ 4 * qc2 * U := by
      have := mul_le_mul_of_nonneg_right h2qc2 (show 0 ≤ 2 * U by linarith)
      linarith
    have hm2 : 64 * b ^ 2 * n ^ 3 ≤ b ^ 2 * n ^ 2 * U := by
      have := mul_le_mul_of_nonneg_left hU64 (show 0 ≤ b ^ 2 * n ^ 2 by positivity)
      linarith [show b ^ 2 * n ^ 2 * (64 * n) = 64 * b ^ 2 * n ^ 3 by ring]
    have hm3 : 36 * b * n ^ 4 ≤ b ^ 2 * n ^ 2 * U := by
      have := mul_le_mul_of_nonneg_left hbU36 (show 0 ≤ b * n ^ 2 by positivity)
      linarith [show b * n ^ 2 * (36 * n ^ 2) = 36 * b * n ^ 4 by ring,
        show b * n ^ 2 * (b * U) = b ^ 2 * n ^ 2 * U by ring]
    linarith
  suffices hcomb : 0 < 64 * b ^ 2 * n ^ 3 + 36 * b * n ^ 4 + 4 * rc2 by linarith
  have hid2 : 64 * b ^ 2 * n ^ 3 + 36 * b * n ^ 4 + 4 * rc2 =
      12 * b ^ 2 * n ^ 2 * (n - 2 * b) +
      16 * b ^ 3 * (5 * n - 4) +
      b ^ 2 * n * (20 * n ^ 2 - 152 * s - 688) +
      b * n ^ 2 * (30 * n ^ 2 - 152 * s - 500) +
      b * (n ^ 4 - 304 * s - 144) +
      n * (b * n ^ 3 + 4 * n ^ 3 - 8 * n ^ 2 * s - 48 * n ^ 2 - 208 * s - 160) +
      (24 * b ^ 2 * n ^ 2 * s + 336 * b ^ 2 * n ^ 2 + 192 * b ^ 2 * s + 176 * b ^ 2 +
        8 * b * n ^ 3 * s + 88 * b * n ^ 3 + 544 * b * n * s + 560 * b * n +
        104 * n ^ 2 * s + 144 * n ^ 2 + 112 * s + 60) := by
    rw [hrc2_def]; ring
  rw [hid2]; clear hqc2_def hrc2_def hdiv_id hid2
  have hn2_ge : 98 * n ≤ n ^ 2 := by
    have := mul_le_mul_of_nonneg_right hn98 (show 0 ≤ n by linarith)
    linarith [show n * n = n ^ 2 by ring]
  have hn4_ge : 98 * n ^ 3 ≤ n ^ 4 := by
    have := mul_le_mul_of_nonneg_right hn98 (show 0 ≤ n ^ 3 by positivity)
    linarith [show 98 * n ^ 3 = 98 * n ^ 3 from rfl, show n * n ^ 3 = n ^ 4 by ring]
  have hn3_ge : 98 * n ^ 2 ≤ n ^ 3 := by
    have := mul_le_mul_of_nonneg_right hn98 (show 0 ≤ n ^ 2 by positivity)
    linarith [show n * n ^ 2 = n ^ 3 by ring]
  have hbn3_ge : 48 * n ^ 3 ≤ b * n ^ 3 :=
    mul_le_mul_of_nonneg_right hb48 (by positivity)
  have hns_le : n ^ 2 * s ≤ n ^ 3 := by
    have := mul_le_mul_of_nonneg_left hs_le (show 0 ≤ n ^ 2 by positivity)
    linarith [show n ^ 2 * n = n ^ 3 by ring]
  have hc1 : 0 ≤ 12 * b ^ 2 * n ^ 2 * (n - 2 * b) := mul_nonneg (by positivity) (by linarith)
  have hc2 : 0 ≤ 16 * b ^ 3 * (5 * n - 4) := mul_nonneg (by positivity) (by linarith)
  have hc3 : 0 ≤ b ^ 2 * n * (20 * n ^ 2 - 152 * s - 688) := mul_nonneg (by positivity) (by linarith)
  have hc4 : 0 ≤ b * n ^ 2 * (30 * n ^ 2 - 152 * s - 500) := mul_nonneg (by positivity) (by linarith)
  have hc5 : 0 ≤ b * (n ^ 4 - 304 * s - 144) := mul_nonneg (by positivity) (by linarith)
  have hc6 : 0 ≤ n * (b * n ^ 3 + 4 * n ^ 3 - 8 * n ^ 2 * s - 48 * n ^ 2 - 208 * s - 160) :=
    mul_nonneg (by linarith) (by linarith)
  have hc7 : 0 < 24 * b ^ 2 * n ^ 2 * s + 336 * b ^ 2 * n ^ 2 + 192 * b ^ 2 * s + 176 * b ^ 2 +
      8 * b * n ^ 3 * s + 88 * b * n ^ 3 + 544 * b * n * s + 560 * b * n +
      104 * n ^ 2 * s + 144 * n ^ 2 + 112 * s + 60 := by positivity
  linarith

private lemma case2_cumST_quad_bound {q n b : ℕ}
    (hn98 : 98 ≤ n) (hb48 : 48 ≤ b) (hq_lo : (b - 1) * (n - 1) ≤ q)
    (F : FeasibleProfile q n) (hrb : F.r 1 = b) :
    let a := F.l 1
    let Aset := (Finset.Icc 2 (n - 1)).filter (fun k => a < (n - k) * b)
    a + (n - 1) = (n - 2) * b + (q - (b - 1) * (n - 1)) ∧
    (n - 3) * b + 3 * b ≤ 2 * a ∧
    1 ≤ a ∧
    (∀ k ∈ Aset, ∀ j ∈ Aset, k + j ≤ n - 1 ∧ j ≤ n - k - 1) ∧
    2 * ((F.size : ℤ) - (a : ℤ) ^ (n - 1) * (b : ℤ)) ≤
      2 * ∑ k ∈ Aset, (F.l k : ℤ) * (a : ℤ) ^ (n - k - 1) * (((n - k : ℕ) : ℤ) * (b : ℤ) - (a : ℤ)) -
      ∑ k ∈ Aset, ∑ j ∈ Aset,
        (F.l k : ℤ) * (F.l j : ℤ) * ((n - k - j : ℕ) : ℤ) * (a : ℤ) ^ (n - k - j - 1) *
          (2 * (a : ℤ) - (((n - k - j : ℕ) : ℤ) + 1) * (b : ℤ)) := by
  intro a Aset
  obtain ⟨s, hs_def⟩ : ∃ s, s = q - (b - 1) * (n - 1) := ⟨_, rfl⟩
  have hsum1 : a + b = q := by dsimp only [a]; rw [← hrb]; exact F.level1_sum
  have hbn1_id : (b - 1) * (n - 1) + b + (n - 1) = (n - 2) * b + 2 * b := by
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
    have hb_sub : b' + 1 - 1 = b' := by omega
    have hn_sub1 : n' + 2 - 1 = n' + 1 := by omega
    have hn_sub2 : n' + 2 - 2 = n' := by omega
    rw [hb_sub, hn_sub1, hn_sub2]; ring
  have ha_id : a + (n - 1) = (n - 2) * b + s := by omega
  have h48_n2 : (n - 2) * 48 ≤ (n - 2) * b := Nat.mul_le_mul_left (n - 2) hb48
  have h96_b : 96 * b ≤ (n - 2) * b := Nat.mul_le_mul_right b (by omega)
  have ha_ge : 4000 ≤ a := by omega
  have h2a_gt : (n - 3) * b + 3 * b ≤ 2 * a := by
    have hn3 : (n - 2) * b = (n - 3) * b + b := by
      conv_lhs => rw [show n - 2 = (n - 3) + 1 by omega, Nat.add_mul, Nat.one_mul]
    omega
  have hT_ind : ∀ v : ℕ, v ≤ n - 3 →
      2 * (a : ℤ) * cumT F v ≤
        (a : ℤ) ^ v * ((v : ℤ) * ((v : ℤ) + 1) * (b : ℤ) - 2 * ((v : ℤ) + 1) * (a : ℤ)) := by
    intro v
    induction' v using Nat.strong_induction_on with v ih
    intro hvn
    by_cases hv0 : v = 0
    · subst hv0; simp [cumT]
    · obtain ⟨u, rfl⟩ : ∃ u, v = u + 1 := ⟨v - 1, by omega⟩
      have hT_le0 : ∀ w : ℕ, w ≤ u → cumT F w ≤ 0 := by
        intro w hwu
        have hw_ih := ih w (by omega) (by omega)
        have hwb : w * b ≤ 2 * a := by
          have : w * b ≤ (n - 3) * b := Nat.mul_le_mul_right b (by omega)
          omega
        have hwbZ : (w : ℤ) * (b : ℤ) ≤ 2 * (a : ℤ) := by exact_mod_cast hwb
        have hfac_np : (w : ℤ) * ((w : ℤ) + 1) * (b : ℤ) - 2 * ((w : ℤ) + 1) * (a : ℤ) ≤ 0 := by
          have hid : (w : ℤ) * ((w : ℤ) + 1) * (b : ℤ) - 2 * ((w : ℤ) + 1) * (a : ℤ) =
              ((w : ℤ) + 1) * ((w : ℤ) * (b : ℤ) - 2 * (a : ℤ)) := by ring
          rw [hid]
          exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
        have hrhs_np : (a : ℤ) ^ w *
            ((w : ℤ) * ((w : ℤ) + 1) * (b : ℤ) - 2 * ((w : ℤ) + 1) * (a : ℤ)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (Nat.cast_nonneg a) _) hfac_np
        have h2a_T : 2 * (a : ℤ) * cumT F w ≤ 0 := hw_ih.trans hrhs_np
        have ha_posZ : (0 : ℤ) < 2 * (a : ℤ) := by omega
        exact nonpos_of_mul_nonpos_right h2a_T ha_posZ
      have hS_u1 : cumS F (u + 1) ≤
          (a : ℤ) ^ u * (((u + 1 : ℕ) : ℤ) * (b : ℤ) - (a : ℤ)) := by
        have heq := cumS_eq_linear_add_sum_cumT F (u + 1) (by omega) (by omega)
        change cumS F (u + 1) = (a : ℤ) ^ (u + 1 - 1) * (((u + 1 : ℕ) : ℤ) * (F.r 1 : ℤ) - (a : ℤ)) -
          (if 2 ≤ u + 1 then (F.l (u + 1) : ℤ) else 0) +
          ∑ k ∈ Finset.Icc 2 (u + 1 - 1), (F.l k : ℤ) * cumT F (u + 1 - k) at heq
        rw [hrb, Nat.add_sub_cancel] at heq
        have hmid : (0 : ℤ) ≤ if 2 ≤ u + 1 then (F.l (u + 1) : ℤ) else 0 := by
          split_ifs <;> positivity
        have hsum_np : ∑ k ∈ Finset.Icc 2 u, (F.l k : ℤ) * cumT F (u + 1 - k) ≤ 0 := by
          apply Finset.sum_nonpos
          intro k hk
          rcases Finset.mem_Icc.mp hk with ⟨_, _⟩
          exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hT_le0 (u + 1 - k) (by omega))
        linarith
      rw [cumT]
      change 2 * (a : ℤ) * ((a : ℤ) * cumT F u + cumS F (u + 1)) ≤ _
      have hu_ih := ih u (by omega) (by omega)
      have hm1 : 2 * (a : ℤ) * ((a : ℤ) * cumT F u) ≤
          (a : ℤ) ^ (u + 1) *
            ((u : ℤ) * ((u : ℤ) + 1) * (b : ℤ) - 2 * ((u : ℤ) + 1) * (a : ℤ)) := by
        have hp : (a : ℤ) ^ (u + 1) = (a : ℤ) * (a : ℤ) ^ u := by rw [pow_succ]; ring
        rw [hp]
        calc
          2 * (a : ℤ) * ((a : ℤ) * cumT F u) = (a : ℤ) * (2 * (a : ℤ) * cumT F u) := by ring
          _ ≤ (a : ℤ) * ((a : ℤ) ^ u *
                ((u : ℤ) * ((u : ℤ) + 1) * (b : ℤ) - 2 * ((u : ℤ) + 1) * (a : ℤ))) :=
              mul_le_mul_of_nonneg_left hu_ih (Nat.cast_nonneg a)
          _ = _ := by ring
      have hm2 : 2 * (a : ℤ) * cumS F (u + 1) ≤
          2 * (a : ℤ) ^ (u + 1) * (((u + 1 : ℕ) : ℤ) * (b : ℤ) - (a : ℤ)) := by
        have hp : (a : ℤ) ^ (u + 1) = (a : ℤ) * (a : ℤ) ^ u := by rw [pow_succ]; ring
        rw [hp]
        calc
          2 * (a : ℤ) * cumS F (u + 1)
            ≤ 2 * (a : ℤ) * ((a : ℤ) ^ u * (((u + 1 : ℕ) : ℤ) * (b : ℤ) - (a : ℤ))) :=
              mul_le_mul_of_nonneg_left hS_u1 (by omega)
          _ = _ := by ring
      push_cast at hm2 ⊢
      linarith
  have hT_nonpos : ∀ u : ℕ, u ≤ n - 3 → cumT F u ≤ 0 := by
    intro u hun
    have hraw := hT_ind u hun
    have hubZ : (u : ℤ) * (b : ℤ) ≤ 2 * (a : ℤ) := by
      have : u * b ≤ 2 * a := le_trans (Nat.mul_le_mul_right b hun) (by omega)
      exact_mod_cast this
    have hrhs : (a : ℤ) ^ u * ((u : ℤ) * ((u : ℤ) + 1) * (b : ℤ) - 2 * ((u : ℤ) + 1) * (a : ℤ)) ≤ 0 := by
      apply mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (Nat.cast_nonneg a) _)
      have hid : (u : ℤ) * ((u : ℤ) + 1) * (b : ℤ) - 2 * ((u : ℤ) + 1) * (a : ℤ) =
          ((u : ℤ) + 1) * ((u : ℤ) * (b : ℤ) - 2 * (a : ℤ)) := by ring
      rw [hid]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    exact nonpos_of_mul_nonpos_right (hraw.trans hrhs) (by omega : (0 : ℤ) < 2 * (a : ℤ))
  have hT_quad_u : ∀ u : ℕ, 1 ≤ u → u ≤ n - 3 →
      2 * cumT F u ≤ -(u : ℤ) * (a : ℤ) ^ (u - 1) * (2 * (a : ℤ) - ((u : ℤ) + 1) * (b : ℤ)) := by
    intro u hu1 hun
    have hraw := hT_ind u hun
    have hp : (a : ℤ) ^ u = (a : ℤ) * (a : ℤ) ^ (u - 1) := by
      conv_lhs => rw [show u = (u - 1) + 1 by omega, pow_succ]
      ring
    rw [hp] at hraw
    have hstep : (u : ℤ) * ((u : ℤ) + 1) * (b : ℤ) - 2 * ((u : ℤ) + 1) * (a : ℤ) ≤
        -(u : ℤ) * (2 * (a : ℤ) - ((u : ℤ) + 1) * (b : ℤ)) := by
      have : (0 : ℤ) ≤ 2 * (a : ℤ) := by omega
      linarith [show -(u : ℤ) * (2 * (a : ℤ) - ((u : ℤ) + 1) * (b : ℤ)) -
          ((u : ℤ) * ((u : ℤ) + 1) * (b : ℤ) - 2 * ((u : ℤ) + 1) * (a : ℤ)) =
        2 * (a : ℤ) by ring]
    have hmul := mul_le_mul_of_nonneg_left hstep
      (mul_nonneg (Nat.cast_nonneg a) (pow_nonneg (Nat.cast_nonneg a) (u - 1)))
    have hcomb : (a : ℤ) * (2 * cumT F u) ≤
        (a : ℤ) * (-(u : ℤ) * (a : ℤ) ^ (u - 1) * (2 * (a : ℤ) - ((u : ℤ) + 1) * (b : ℤ))) := by
      linarith [show (a : ℤ) * (a : ℤ) ^ (u - 1) * (-(u : ℤ) * (2 * (a : ℤ) - ((u : ℤ) + 1) * (b : ℤ))) =
        (a : ℤ) * (-(u : ℤ) * (a : ℤ) ^ (u - 1) * (2 * (a : ℤ) - ((u : ℤ) + 1) * (b : ℤ))) by ring]
    exact le_of_mul_le_mul_left hcomb (by omega : (0 : ℤ) < (a : ℤ))
  have hA_bound : ∀ k ∈ Aset, (k - 2) * b < n - 1 := by
    intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hkI, hgt⟩
    rcases Finset.mem_Icc.mp hkI with ⟨hk2, hkn⟩
    have h1 : (n - k) * b + (k - 2) * b = (n - 2) * b := by
      rw [← Nat.add_mul]; congr 1; omega
    omega
  have hA_pair : ∀ k ∈ Aset, ∀ j ∈ Aset, k + j ≤ n - 1 ∧ j ≤ n - k - 1 := by
    intro k hk j hj
    have h1 := hA_bound k hk
    have h2 := hA_bound j hj
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
    have h48_k : (k - 2) * 48 ≤ (k - 2) * b := Nat.mul_le_mul_left (k - 2) hb48
    have h48_j : (j - 2) * 48 ≤ (j - 2) * b := Nat.mul_le_mul_left (j - 2) hb48
    omega
  refine ⟨by rw [← hs_def]; exact ha_id, h2a_gt, by omega, hA_pair, ?_⟩
  have hsz := size_sub_pow_eq_sum_cumS (by omega) F
  change (F.size : ℤ) - (a : ℤ) ^ (n - 1) * (F.r 1 : ℤ) =
    ∑ k ∈ Finset.Icc 2 (n - 1), (F.l k : ℤ) * cumS F (n - k) at hsz
  rw [hrb] at hsz
  have hsplit : ∑ k ∈ Finset.Icc 2 (n - 1), (F.l k : ℤ) * cumS F (n - k) =
      (∑ k ∈ Aset, (F.l k : ℤ) * cumS F (n - k)) +
      (∑ k ∈ (Finset.Icc 2 (n - 1)).filter (fun k => ¬(a < (n - k) * b)),
        (F.l k : ℤ) * cumS F (n - k)) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hinact_np : ∑ k ∈ (Finset.Icc 2 (n - 1)).filter (fun k => ¬(a < (n - k) * b)),
      (F.l k : ℤ) * cumS F (n - k) ≤ 0 := by
    apply Finset.sum_nonpos
    intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hkI, hle_ab⟩
    rcases Finset.mem_Icc.mp hkI with ⟨hk2, hkn⟩
    apply mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
    have heq := cumS_eq_linear_add_sum_cumT F (n - k) (by omega) (by omega)
    change cumS F (n - k) = (a : ℤ) ^ (n - k - 1) * (((n - k : ℕ) : ℤ) * (F.r 1 : ℤ) - (a : ℤ)) -
      (if 2 ≤ n - k then (F.l (n - k) : ℤ) else 0) +
      ∑ j ∈ Finset.Icc 2 (n - k - 1), (F.l j : ℤ) * cumT F (n - k - j) at heq
    rw [hrb] at heq
    have hlead : (a : ℤ) ^ (n - k - 1) * (((n - k : ℕ) : ℤ) * (b : ℤ) - (a : ℤ)) ≤ 0 := by
      apply mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (Nat.cast_nonneg a) _)
      have : (n - k) * b ≤ a := by omega
      have hZ : ((n - k : ℕ) : ℤ) * (b : ℤ) ≤ (a : ℤ) := by exact_mod_cast this
      linarith
    have hmid : (0 : ℤ) ≤ if 2 ≤ n - k then (F.l (n - k) : ℤ) else 0 := by
      split_ifs <;> positivity
    have hsumT : ∑ j ∈ Finset.Icc 2 (n - k - 1), (F.l j : ℤ) * cumT F (n - k - j) ≤ 0 := by
      apply Finset.sum_nonpos
      intro j hj
      rcases Finset.mem_Icc.mp hj with ⟨_, _⟩
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hT_nonpos (n - k - j) (by omega))
    linarith
  have hstep1 : 2 * ((F.size : ℤ) - (a : ℤ) ^ (n - 1) * (b : ℤ)) ≤
      ∑ k ∈ Aset, 2 * ((F.l k : ℤ) * cumS F (n - k)) := by
    rw [← Finset.mul_sum]; linarith
  refine hstep1.trans ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro k hk
  have hkI := (Finset.mem_filter.mp hk).1
  rcases Finset.mem_Icc.mp hkI with ⟨hk2, hkn⟩
  have heq := cumS_eq_linear_add_sum_cumT F (n - k) (by omega) (by omega)
  change cumS F (n - k) = (a : ℤ) ^ (n - k - 1) * (((n - k : ℕ) : ℤ) * (F.r 1 : ℤ) - (a : ℤ)) -
    (if 2 ≤ n - k then (F.l (n - k) : ℤ) else 0) +
    ∑ j ∈ Finset.Icc 2 (n - k - 1), (F.l j : ℤ) * cumT F (n - k - j) at heq
  rw [hrb] at heq
  have hmid : (0 : ℤ) ≤ if 2 ≤ n - k then (F.l (n - k) : ℤ) else 0 := by
    split_ifs <;> positivity
  have hsub_A : Aset ⊆ Finset.Icc 2 (n - k - 1) := by
    intro j hj
    have hj2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
    exact Finset.mem_Icc.mpr ⟨hj2, (hA_pair k hk j hj).2⟩
  have hsum_drop : ∑ j ∈ Finset.Icc 2 (n - k - 1), (F.l j : ℤ) * cumT F (n - k - j) ≤
      ∑ j ∈ Aset, (F.l j : ℤ) * cumT F (n - k - j) := by
    apply Finset.sum_le_sum_of_subset_of_nonpos hsub_A
    intro j hj _
    rcases Finset.mem_Icc.mp hj with ⟨_, _⟩
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hT_nonpos (n - k - j) (by omega))
  have h2T_sum : ∑ j ∈ Aset, 2 * ((F.l k : ℤ) * ((F.l j : ℤ) * cumT F (n - k - j))) ≤
      ∑ j ∈ Aset, -(
        (F.l k : ℤ) * (F.l j : ℤ) * ((n - k - j : ℕ) : ℤ) * (a : ℤ) ^ (n - k - j - 1) *
          (2 * (a : ℤ) - (((n - k - j : ℕ) : ℤ) + 1) * (b : ℤ))) := by
    apply Finset.sum_le_sum
    intro j hj
    have hj2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
    have hp_kj := hA_pair k hk j hj
    have hTq := hT_quad_u (n - k - j) (by omega) (by omega)
    have hm := mul_le_mul_of_nonneg_left hTq
      (mul_nonneg (Nat.cast_nonneg (F.l k)) (Nat.cast_nonneg (F.l j)))
    linarith [show (F.l k : ℤ) * (F.l j : ℤ) * (2 * cumT F (n - k - j)) =
      2 * ((F.l k : ℤ) * ((F.l j : ℤ) * cumT F (n - k - j))) by ring,
      show (F.l k : ℤ) * (F.l j : ℤ) *
        (-((n - k - j : ℕ) : ℤ) * (a : ℤ) ^ (n - k - j - 1) *
          (2 * (a : ℤ) - (((n - k - j : ℕ) : ℤ) + 1) * (b : ℤ))) =
      -((F.l k : ℤ) * (F.l j : ℤ) * ((n - k - j : ℕ) : ℤ) * (a : ℤ) ^ (n - k - j - 1) *
        (2 * (a : ℤ) - (((n - k - j : ℕ) : ℤ) + 1) * (b : ℤ))) by ring]
  have h1 : 2 * ((F.l k : ℤ) * cumS F (n - k)) ≤
      2 * ((F.l k : ℤ) * ((a : ℤ) ^ (n - k - 1) * (((n - k : ℕ) : ℤ) * (b : ℤ) - (a : ℤ)))) +
      2 * ((F.l k : ℤ) * ∑ j ∈ Aset, (F.l j : ℤ) * cumT F (n - k - j)) := by
    have hS_le : cumS F (n - k) ≤
        (a : ℤ) ^ (n - k - 1) * (((n - k : ℕ) : ℤ) * (b : ℤ) - (a : ℤ)) +
        ∑ j ∈ Aset, (F.l j : ℤ) * cumT F (n - k - j) := by linarith
    have hm := mul_le_mul_of_nonneg_left hS_le (show (0 : ℤ) ≤ 2 * (F.l k : ℤ) by positivity)
    linarith
  have h2 : 2 * ((F.l k : ℤ) * ∑ j ∈ Aset, (F.l j : ℤ) * cumT F (n - k - j)) =
      ∑ j ∈ Aset, 2 * ((F.l k : ℤ) * ((F.l j : ℤ) * cumT F (n - k - j))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
  rw [Finset.sum_neg_distrib] at h2T_sum
  linarith [show 2 * ((F.l k : ℤ) * ((a : ℤ) ^ (n - k - 1) * (((n - k : ℕ) : ℤ) * (b : ℤ) - (a : ℤ)))) =
    2 * ((F.l k : ℤ) * (a : ℤ) ^ (n - k - 1) * (((n - k : ℕ) : ℤ) * (b : ℤ) - (a : ℤ))) by ring]

private lemma profile_size_le_blackburnBound_of_eq_b {q n b : ℕ}
    (hn98 : 98 ≤ n) (hb48 : 48 ≤ b) (h2b2 : 2 * b + 2 ≤ n)
    (hq_lo : (b - 1) * (n - 1) ≤ q) (hs8 : (q - (b - 1) * (n - 1)) + 8 ≤ n)
    (hs2_le : (q - (b - 1) * (n - 1)) ^ 2 ≤ 2 * b * n)
    (hU64 : 64 * n ≤ 2 * b * n - (q - (b - 1) * (n - 1)) ^ 2)
    (hbU36 : 36 * n ^ 2 ≤ b * (2 * b * n - (q - (b - 1) * (n - 1)) ^ 2))
    (F : FeasibleProfile q n) (hrb : F.r 1 = b) :
    F.size ≤ blackburnBound n q := by
  have hquad := case2_cumST_quad_bound hn98 hb48 hq_lo F hrb
  dsimp only at hquad
  rcases hquad with ⟨ha_id, h2a_gt, ha1, hA_pair, hsz_A⟩
  obtain ⟨s, hs_def⟩ : ∃ s, s = q - (b - 1) * (n - 1) := ⟨_, rfl⟩
  rw [← hs_def] at hs8 hs2_le hU64 hbU36 ha_id
  obtain ⟨a, ha_def⟩ : ∃ a, a = F.l 1 := ⟨_, rfl⟩
  have hsum1 : a + b = q := by rw [ha_def, ← hrb]; exact F.level1_sum
  have ha_eq_s : a + b = (b - 1) * (n - 1) + s := by omega
  rw [← ha_def] at ha_id h2a_gt ha1 hA_pair hsz_A
  let Aset : Finset ℕ := (Finset.Icc 2 (n - 1)).filter (fun k => a < (n - k) * b)
  change ∀ k ∈ Aset, ∀ j ∈ Aset, k + j ≤ n - 1 ∧ j ≤ n - k - 1 at hA_pair
  change 2 * ((F.size : ℤ) - (a : ℤ) ^ (n - 1) * (b : ℤ)) ≤
      2 * ∑ k ∈ Aset, (F.l k : ℤ) * (a : ℤ) ^ (n - k - 1) * (((n - k : ℕ) : ℤ) * (b : ℤ) - (a : ℤ)) -
      ∑ k ∈ Aset, ∑ j ∈ Aset,
        (F.l k : ℤ) * (F.l j : ℤ) * ((n - k - j : ℕ) : ℤ) * (a : ℤ) ^ (n - k - j - 1) *
          (2 * (a : ℤ) - (((n - k - j : ℕ) : ℤ) + 1) * (b : ℤ)) at hsz_A
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨c2, hc2_def⟩ : ∃ c2 : ℝ, c2 = ((n : ℝ) - 1 - (s : ℝ)) := ⟨_, rfl⟩
  have hc2_eq : c2 = ((n : ℝ) - 2) * (b : ℝ) - (a : ℝ) := by
    rw [hc2_def]
    have hR : ((a + (n - 1) : ℕ) : ℝ) = (((n - 2) * b + s : ℕ) : ℝ) := by rw [ha_id]
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul,
      Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega),
      Nat.cast_one, Nat.cast_two] at hR
    linarith
  have hc2_pos : 0 < c2 := by
    rw [hc2_def]
    have : (s : ℝ) + 8 ≤ (n : ℝ) := by exact_mod_cast hs8
    linarith
  obtain ⟨W, hW_def⟩ : ∃ W : ℝ, W = 2 * (a : ℝ) - ((n : ℝ) - 3) * (b : ℝ) := ⟨_, rfl⟩
  have hW_pos : 0 < W := by
    rw [hW_def]
    have hR : ((n - 3 : ℕ) : ℝ) * (b : ℝ) + 3 * (b : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast h2a_gt
    rw [Nat.cast_sub (show 3 ≤ n by omega)] at hR; push_cast at hR
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
    linarith
  obtain ⟨m, hm_def⟩ : ∃ m : ℝ, m = (n : ℝ) - 4 := ⟨_, rfl⟩
  have hm_ge6 : 6 ≤ m := by
    rw [hm_def]; have : (98 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn98
    linarith
  have hM22_pos : 0 < m * W := mul_pos (by linarith) hW_pos
  let z : ℕ → ℝ := fun k => (F.l k : ℝ) / (a : ℝ) ^ (k - 2)
  let c : ℕ → ℝ := fun k => ((n - k : ℕ) : ℝ) * (b : ℝ) - (a : ℝ)
  let Zsum : ℝ := ∑ k ∈ Aset, c k * z k
  have hz_nn : ∀ k, 0 ≤ z k := fun k => by
    dsimp only [z]
    exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg (le_of_lt ha_pos) _)
  have hsz_R : 2 * ((F.size : ℝ) - (a : ℝ) ^ (n - 1) * (b : ℝ)) ≤
      2 * (a : ℝ) ^ (n - 3) * Zsum -
      (a : ℝ) ^ (n - 5) *
        ∑ k ∈ Aset, ∑ j ∈ Aset,
          z k * z j * (((n - k - j : ℕ) : ℝ) * (2 * (a : ℝ) - (((n - k - j : ℕ) : ℝ) + 1) * (b : ℝ))) := by
    have hcastZ : (2 * ((F.size : ℤ) - (a : ℤ) ^ (n - 1) * (b : ℤ)) : ℝ) ≤
        ((2 * ∑ k ∈ Aset, (F.l k : ℤ) * (a : ℤ) ^ (n - k - 1) * (((n - k : ℕ) : ℤ) * (b : ℤ) - (a : ℤ)) -
          ∑ k ∈ Aset, ∑ j ∈ Aset,
            (F.l k : ℤ) * (F.l j : ℤ) * ((n - k - j : ℕ) : ℤ) * (a : ℤ) ^ (n - k - j - 1) *
              (2 * (a : ℤ) - (((n - k - j : ℕ) : ℤ) + 1) * (b : ℤ))) : ℝ) := by
      exact_mod_cast hsz_A
    push_cast at hcastZ
    refine hcastZ.trans (le_of_eq ?_)
    have hlin_eq : 2 * ∑ k ∈ Aset, (F.l k : ℝ) * (a : ℝ) ^ (n - k - 1) *
          (((n - k : ℕ) : ℝ) * (b : ℝ) - (a : ℝ)) = 2 * (a : ℝ) ^ (n - 3) * Zsum := by
      dsimp only [Zsum, z, c]
      rw [mul_assoc 2 ((a : ℝ) ^ (n - 3))]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hkI := (Finset.mem_filter.mp hk).1
      rcases Finset.mem_Icc.mp hkI with ⟨hk2, hkn⟩
      have hp : (a : ℝ) ^ (n - 3) = (a : ℝ) ^ (n - k - 1) * (a : ℝ) ^ (k - 2) := by
        rw [← pow_add]; congr 1; omega
      rw [hp]
      have hne : (a : ℝ) ^ (k - 2) ≠ 0 := pow_ne_zero _ (ne_of_gt ha_pos)
      calc
        (F.l k : ℝ) * (a : ℝ) ^ (n - k - 1) * (((n - k : ℕ) : ℝ) * (b : ℝ) - (a : ℝ))
          = ((a : ℝ) ^ (n - k - 1) * (((n - k : ℕ) : ℝ) * (b : ℝ) - (a : ℝ))) *
              (((F.l k : ℝ) / (a : ℝ) ^ (k - 2)) * (a : ℝ) ^ (k - 2)) := by
                rw [div_mul_cancel₀ _ hne]; ring
        _ = (a : ℝ) ^ (n - k - 1) * (a : ℝ) ^ (k - 2) *
              ((((n - k : ℕ) : ℝ) * (b : ℝ) - (a : ℝ)) * ((F.l k : ℝ) / (a : ℝ) ^ (k - 2))) := by
                ring
    have hquad_eq : ∑ k ∈ Aset, ∑ j ∈ Aset,
          (F.l k : ℝ) * (F.l j : ℝ) * ((n - k - j : ℕ) : ℝ) * (a : ℝ) ^ (n - k - j - 1) *
            (2 * (a : ℝ) - (((n - k - j : ℕ) : ℝ) + 1) * (b : ℝ)) =
        (a : ℝ) ^ (n - 5) * ∑ k ∈ Aset, ∑ j ∈ Aset,
          z k * z j * (((n - k - j : ℕ) : ℝ) *
            (2 * (a : ℝ) - (((n - k - j : ℕ) : ℝ) + 1) * (b : ℝ))) := by
      dsimp only [z]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hk2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
      have hj2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
      have hkj := (hA_pair k hk j hj).1
      have hp : (a : ℝ) ^ (n - 5) =
          (a : ℝ) ^ (n - k - j - 1) * (a : ℝ) ^ (k - 2) * (a : ℝ) ^ (j - 2) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have hnek : (a : ℝ) ^ (k - 2) ≠ 0 := pow_ne_zero _ (ne_of_gt ha_pos)
      have hnej : (a : ℝ) ^ (j - 2) ≠ 0 := pow_ne_zero _ (ne_of_gt ha_pos)
      rw [hp]
      calc
        (F.l k : ℝ) * (F.l j : ℝ) * ((n - k - j : ℕ) : ℝ) * (a : ℝ) ^ (n - k - j - 1) *
            (2 * (a : ℝ) - (((n - k - j : ℕ) : ℝ) + 1) * (b : ℝ))
          = (((F.l k : ℝ) / (a : ℝ) ^ (k - 2)) * (a : ℝ) ^ (k - 2)) *
              (((F.l j : ℝ) / (a : ℝ) ^ (j - 2)) * (a : ℝ) ^ (j - 2)) *
              (((n - k - j : ℕ) : ℝ) * (a : ℝ) ^ (n - k - j - 1) *
                (2 * (a : ℝ) - (((n - k - j : ℕ) : ℝ) + 1) * (b : ℝ))) := by
                rw [div_mul_cancel₀ _ hnek, div_mul_cancel₀ _ hnej]; ring
        _ = (a : ℝ) ^ (n - k - j - 1) * (a : ℝ) ^ (k - 2) * (a : ℝ) ^ (j - 2) *
              ((F.l k : ℝ) / (a : ℝ) ^ (k - 2) * ((F.l j : ℝ) / (a : ℝ) ^ (j - 2)) *
                (((n - k - j : ℕ) : ℝ) *
                  (2 * (a : ℝ) - (((n - k - j : ℕ) : ℝ) + 1) * (b : ℝ)))) := by ring
    rw [hlin_eq, hquad_eq]
  have hdom_sum : m * W * Zsum ^ 2 ≤
      c2 ^ 2 * ∑ k ∈ Aset, ∑ j ∈ Aset,
        z k * z j * (((n - k - j : ℕ) : ℝ) *
          (2 * (a : ℝ) - (((n - k - j : ℕ) : ℝ) + 1) * (b : ℝ))) := by
    have hZ2 : Zsum ^ 2 = ∑ k ∈ Aset, ∑ j ∈ Aset, (c k * z k) * (c j * z j) := by
      dsimp only [Zsum]; rw [sq, Finset.sum_mul_sum]
    rw [hZ2, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hk2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
    have hj2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
    have hk_gt := (Finset.mem_filter.mp hk).2
    have hj_gt := (Finset.mem_filter.mp hj).2
    have hkj := (hA_pair k hk j hj).1
    let dk : ℝ := ((k - 2 : ℕ) : ℝ)
    let dj : ℝ := ((j - 2 : ℕ) : ℝ)
    have hck_eq : c k = c2 - dk * (b : ℝ) := by
      dsimp only [c, dk]; rw [hc2_eq]
      rw [Nat.cast_sub (by omega : k ≤ n), Nat.cast_sub hk2, Nat.cast_two]; ring
    have hcj_eq : c j = c2 - dj * (b : ℝ) := by
      dsimp only [c, dj]; rw [hc2_eq]
      rw [Nat.cast_sub (by omega : j ≤ n), Nat.cast_sub hj2, Nat.cast_two]; ring
    have hu_eq : ((n - k - j : ℕ) : ℝ) = m - (dk + dj) := by
      dsimp only [dk, dj]; rw [hm_def]
      rw [Nat.cast_sub (by omega : j ≤ n - k), Nat.cast_sub (by omega : k ≤ n),
        Nat.cast_sub hk2, Nat.cast_sub hj2, Nat.cast_two]; ring
    have hWu_eq : 2 * (a : ℝ) - (((n - k - j : ℕ) : ℝ) + 1) * (b : ℝ) = W + (dk + dj) * (b : ℝ) := by
      rw [hu_eq, hW_def, hm_def]; ring
    have hmb_2c2 : 2 * c2 ≤ m * (b : ℝ) := by
      rw [hc2_def, hm_def]
      have hb4 : (4 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show 4 ≤ b by omega)
      have hn98R : (98 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn98
      have hs0R : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
      have : ((n : ℝ) - 4) * 4 ≤ ((n : ℝ) - 4) * (b : ℝ) :=
        mul_le_mul_of_nonneg_left hb4 (by linarith)
      linarith
    have hS_le : dk + dj ≤ m := by
      have : (0 : ℝ) ≤ ((n - k - j : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have hck_nn : 0 ≤ c2 - dk * (b : ℝ) := by
      rw [← hck_eq]; dsimp only [c]
      have : (a : ℝ) < ((n - k : ℕ) : ℝ) * (b : ℝ) := by exact_mod_cast hk_gt
      linarith
    have hcj_nn : 0 ≤ c2 - dj * (b : ℝ) := by
      rw [← hcj_eq]; dsimp only [c]
      have : (a : ℝ) < ((n - j : ℕ) : ℝ) * (b : ℝ) := by exact_mod_cast hj_gt
      linarith
    have hmat := case2_matrix_dom (by exact_mod_cast (show 4 ≤ b by omega)) hm_ge6
      (le_of_lt hW_pos) (le_of_lt hc2_pos) hmb_2c2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      hS_le hck_nn hcj_nn
    rw [← hck_eq, ← hcj_eq, ← hu_eq, ← hWu_eq] at hmat
    have hm_zz := mul_le_mul_of_nonneg_right hmat (mul_nonneg (hz_nn k) (hz_nn j))
    linarith [show (m * W * (c k * c j)) * (z k * z j) = m * W * (c k * z k * (c j * z j)) by ring,
      show (((n - k - j : ℕ) : ℝ) * (2 * (a : ℝ) - (((n - k - j : ℕ) : ℝ) + 1) * (b : ℝ)) * c2 ^ 2) *
          (z k * z j) =
        c2 ^ 2 * (z k * z j * (((n - k - j : ℕ) : ℝ) *
          (2 * (a : ℝ) - (((n - k - j : ℕ) : ℝ) + 1) * (b : ℝ)))) by ring]
  have hvertex : 2 * (m * W) * ((F.size : ℝ) - (a : ℝ) ^ (n - 1) * (b : ℝ)) ≤
      c2 ^ 2 * (a : ℝ) ^ (n - 1) := by
    have hc22_pos : 0 < c2 ^ 2 := sq_pos_of_pos hc2_pos
    have hm1 := mul_le_mul_of_nonneg_left hsz_R (le_of_lt (mul_pos hM22_pos hc22_pos))
    have hm2 := mul_le_mul_of_nonneg_left hdom_sum (pow_nonneg (le_of_lt ha_pos) (n - 5))
    have hp_n3 : (a : ℝ) ^ (n - 3) = (a : ℝ) ^ (n - 5) * (a : ℝ) ^ 2 := by
      rw [← pow_add]; congr 1; omega
    have hp_n1 : (a : ℝ) ^ (n - 1) = (a : ℝ) ^ (n - 5) * (a : ℝ) ^ 4 := by
      rw [← pow_add]; congr 1; omega
    have hsq_nn : 0 ≤ (a : ℝ) ^ (n - 5) * (m * W * Zsum - c2 ^ 2 * (a : ℝ) ^ 2) ^ 2 :=
      mul_nonneg (pow_nonneg (le_of_lt ha_pos) _) (sq_nonneg _)
    have hid_sq : (m * W * c2 ^ 2) * (2 * (a : ℝ) ^ (n - 3) * Zsum) -
          (a : ℝ) ^ (n - 5) * (m * W * Zsum ^ 2) * (m * W) +
          (a : ℝ) ^ (n - 5) * (m * W * Zsum - c2 ^ 2 * (a : ℝ) ^ 2) ^ 2 =
        c2 ^ 2 * (c2 ^ 2 * (a : ℝ) ^ (n - 1)) := by
      rw [hp_n3, hp_n1]; ring
    have hle_c2 : c2 ^ 2 * (2 * (m * W) * ((F.size : ℝ) - (a : ℝ) ^ (n - 1) * (b : ℝ))) ≤
        c2 ^ 2 * (c2 ^ 2 * (a : ℝ) ^ (n - 1)) := by
      have hm2' : (m * W) * ((a : ℝ) ^ (n - 5) * (m * W * Zsum ^ 2)) ≤
          (m * W) * ((a : ℝ) ^ (n - 5) * (c2 ^ 2 * ∑ k ∈ Aset, ∑ j ∈ Aset,
            z k * z j * (((n - k - j : ℕ) : ℝ) *
              (2 * (a : ℝ) - (((n - k - j : ℕ) : ℝ) + 1) * (b : ℝ))))) :=
        mul_le_mul_of_nonneg_left hm2 (le_of_lt hM22_pos)
      linarith [show (m * W * c2 ^ 2) *
          (2 * (a : ℝ) ^ (n - 3) * Zsum -
            (a : ℝ) ^ (n - 5) * ∑ k ∈ Aset, ∑ j ∈ Aset,
              z k * z j * (((n - k - j : ℕ) : ℝ) *
                (2 * (a : ℝ) - (((n - k - j : ℕ) : ℝ) + 1) * (b : ℝ)))) =
        (m * W * c2 ^ 2) * (2 * (a : ℝ) ^ (n - 3) * Zsum) -
          (m * W) * ((a : ℝ) ^ (n - 5) * (c2 ^ 2 * ∑ k ∈ Aset, ∑ j ∈ Aset,
            z k * z j * (((n - k - j : ℕ) : ℝ) *
              (2 * (a : ℝ) - (((n - k - j : ℕ) : ℝ) + 1) * (b : ℝ))))) by ring,
        show (m * W * c2 ^ 2) * (2 * ((F.size : ℝ) - (a : ℝ) ^ (n - 1) * (b : ℝ))) =
          c2 ^ 2 * (2 * (m * W) * ((F.size : ℝ) - (a : ℝ) ^ (n - 1) * (b : ℝ))) by ring]
    exact le_of_mul_le_mul_left hle_c2 hc22_pos
  clear hsz_R hdom_sum hsz_A
  have hbinom_nat := pow_add_one_ge_three_term_nat a (n - 1) (by omega)
  simp only [show n - 1 - 1 = n - 2 by omega, show n - 1 - 2 = n - 3 by omega] at hbinom_nat
  have hbinom_R : 2 * (a : ℝ) ^ (n - 1) + 2 * ((n : ℝ) - 1) * (a : ℝ) ^ (n - 2) +
      ((n : ℝ) - 1) * ((n : ℝ) - 2) * (a : ℝ) ^ (n - 3) ≤ 2 * ((a : ℝ) + 1) ^ (n - 1) := by
    have hR : ((2 * a ^ (n - 1) + 2 * (n - 1) * a ^ (n - 2) +
        (n - 1) * (n - 2) * a ^ (n - 3) : ℕ) : ℝ) ≤ ((2 * (a + 1) ^ (n - 1) : ℕ) : ℝ) := by
      exact_mod_cast hbinom_nat
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_add, Nat.cast_one, Nat.cast_two,
      Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega),
      Nat.cast_one, Nat.cast_two] at hR
    linarith
  have ha_s_R : (a : ℝ) = ((b : ℝ) - 1) * ((n : ℝ) - 1) - (b : ℝ) + (s : ℝ) := by
    have h1 : (a : ℝ) + (b : ℝ) = ((b - 1 : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ) + (s : ℝ) := by
      have := congrArg (Nat.cast : ℕ → ℝ) ha_eq_s
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul] at this
      exact this
    rw [Nat.cast_sub (show 1 ≤ b by omega), Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one] at h1
    linarith
  have hU_cast : ((2 * b * n - s ^ 2 : ℕ) : ℝ) = 2 * (b : ℝ) * (n : ℝ) - (s : ℝ) ^ 2 := by
    rw [Nat.cast_sub hs2_le, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_two]
  have hU64_R : 64 * (n : ℝ) ≤ 2 * (b : ℝ) * (n : ℝ) - (s : ℝ) ^ 2 := by
    rw [← hU_cast]; exact_mod_cast hU64
  have hbU36_R : 36 * (n : ℝ) ^ 2 ≤ (b : ℝ) * (2 * (b : ℝ) * (n : ℝ) - (s : ℝ) ^ 2) := by
    rw [← hU_cast]; exact_mod_cast hbU36
  have hpoly2 := case2_binom_poly (b := (b : ℝ)) (n := (n : ℝ)) (s := (s : ℝ))
    (by exact_mod_cast hb48) (by exact_mod_cast h2b2) (Nat.cast_nonneg s)
    (by exact_mod_cast (show s ≤ n by omega)) hU64_R hbU36_R
  dsimp only at hpoly2
  rw [← ha_s_R, ← hc2_def, ← hm_def, ← hW_def] at hpoly2
  have hapow_pos : 0 < (a : ℝ) ^ (n - 3) := pow_pos ha_pos _
  have hm_a := mul_lt_mul_of_pos_right hpoly2 hapow_pos
  have hp1 : (a : ℝ) ^ (n - 1) = (a : ℝ) ^ 2 * (a : ℝ) ^ (n - 3) := by
    rw [← pow_add]; congr 1; omega
  have hp2 : (a : ℝ) ^ (n - 2) = (a : ℝ) * (a : ℝ) ^ (n - 3) := by
    conv_lhs => rw [show n - 2 = 1 + (n - 3) by omega, pow_add, pow_one]
  have hb1_nn : (0 : ℝ) ≤ (b : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
    linarith
  have hgap_lb : (-2 * (a : ℝ) ^ 2 + 2 * ((b : ℝ) - 1) * ((n : ℝ) - 1) * (a : ℝ) +
      ((b : ℝ) - 1) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) * (a : ℝ) ^ (n - 3) ≤
      2 * (((b : ℝ) - 1) * ((a : ℝ) + 1) ^ (n - 1) - (a : ℝ) ^ (n - 1) * (b : ℝ)) := by
    have hm_b := mul_le_mul_of_nonneg_left hbinom_R hb1_nn
    rw [hp1, hp2] at hm_b
    rw [hp1]
    linarith [show ((b : ℝ) - 1) *
        (2 * ((a : ℝ) ^ 2 * (a : ℝ) ^ (n - 3)) +
          2 * ((n : ℝ) - 1) * ((a : ℝ) * (a : ℝ) ^ (n - 3)) +
          ((n : ℝ) - 1) * ((n : ℝ) - 2) * (a : ℝ) ^ (n - 3)) -
        2 * (((a : ℝ) ^ 2 * (a : ℝ) ^ (n - 3)) * (b : ℝ)) =
      (-2 * (a : ℝ) ^ 2 + 2 * ((b : ℝ) - 1) * ((n : ℝ) - 1) * (a : ℝ) +
        ((b : ℝ) - 1) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) * (a : ℝ) ^ (n - 3) by ring]
  have hm_M22 := mul_le_mul_of_nonneg_left hgap_lb (le_of_lt hM22_pos)
  have hlt_comb : 2 * (m * W) * ((F.size : ℝ) - (a : ℝ) ^ (n - 1) * (b : ℝ)) <
      2 * (m * W) * (((b : ℝ) - 1) * ((a : ℝ) + 1) ^ (n - 1) - (a : ℝ) ^ (n - 1) * (b : ℝ)) := by
    have h1 : c2 ^ 2 * (a : ℝ) ^ (n - 1) = c2 ^ 2 * (a : ℝ) ^ 2 * (a : ℝ) ^ (n - 3) := by
      rw [hp1]; ring
    rw [h1] at hvertex
    linarith [show m * W *
        (2 * (((b : ℝ) - 1) * ((a : ℝ) + 1) ^ (n - 1) - (a : ℝ) ^ (n - 1) * (b : ℝ))) =
      2 * (m * W) * (((b : ℝ) - 1) * ((a : ℝ) + 1) ^ (n - 1) - (a : ℝ) ^ (n - 1) * (b : ℝ)) by ring]
  have hlt_2M := lt_of_mul_lt_mul_left hlt_comb (le_of_lt (mul_pos zero_lt_two hM22_pos))
  have hF_lt_R : (F.size : ℝ) < (((a + 1) ^ (n - 1) * (b - 1) : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one,
      Nat.cast_sub (show 1 ≤ b by omega), Nat.cast_one]
    linarith
  have hF_lt : F.size < (a + 1) ^ (n - 1) * (b - 1) := by exact_mod_cast hF_lt_R
  refine (le_of_lt hF_lt).trans ?_
  have hsub_q : q - (a + 1) = b - 1 := by omega
  simpa [hsub_q] using le_blackburnBound n q (a + 1) (by omega) (by omega)

/-! ### 3. Case 3 (`b + 1 ≤ F.r 1 ≤ F.l 1`): Parameterized Overlap-Free Root-Tail Bound -/

/-- Parameterized overlap-free root-tail inequality (`n ≥ 6`, `λ < 1`):
whenever `lBar F 1 ≤ λ`, `rBar F 1 ≤ λ`, and `0 < F.size`, there exists a root `t ∈ (0, 1)` with
`MBar F ≤ t^{n - 1} (1 - t)` and, whenever `λ ≤ t`,
`MBar F * (1 + (1 / 2) * min (t - λ) (((1 - λ) * λ / 4) / t)) ≤ t^{n - 1} (1 - t)`. -/
private lemma parameterized_overlap_free_bound {q n : ℕ} {lam : ℝ}
    (hq : 2 ≤ q) (hn : 6 ≤ n) (hlam_lt1 : lam < 1)
    (F : FeasibleProfile q n) (hpos : 0 < F.size)
    (hl_mod : lBar F 1 ≤ lam) (hr_mod : rBar F 1 ≤ lam) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      MBar F ≤ t ^ (n - 1) * (1 - t) ∧
      (lam ≤ t →
        MBar F * (1 + (1 / 2 : ℝ) * min (t - lam) (((1 - lam) * lam / 4) / t)) ≤
          t ^ (n - 1) * (1 - t)) := by
  have h_orient : ∃ G : FeasibleProfile q n,
      MBar G = MBar F ∧ 0 < G.size ∧
      lBar G 1 ≤ lam ∧ rBar G 1 ≤ lam ∧
      MBar G - FintBar G ≤ rBar G (n - 1) := by
    have hM_decomp : ∀ H : FeasibleProfile q n,
        MBar H - FintBar H = lBar H 1 * rBar H (n - 1) + lBar H (n - 1) * rBar H 1 := by
      intro H
      rw [MBar_eq_sum H]
      unfold FintBar
      have h1 : Finset.Icc 1 (n - 1) = insert 1 (Finset.Icc 2 (n - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h2 : Finset.Icc 2 (n - 1) = insert (n - 1) (Finset.Icc 2 (n - 2)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h1, Finset.sum_insert (by simp), h2, Finset.sum_insert (by simp; omega)]
      have hsub : n - (n - 1) = 1 := by omega
      rw [hsub]; ring
    by_cases hcmp : lBar F (n - 1) ≤ rBar F (n - 1)
    · refine ⟨F, rfl, hpos, hl_mod, hr_mod, ?_⟩
      rw [hM_decomp F]
      have hsum1 := lBar_add_rBar_one hq F
      have hmul := mul_le_mul_of_nonneg_right hcmp (rBar_nonneg F 1)
      calc
        lBar F 1 * rBar F (n - 1) + lBar F (n - 1) * rBar F 1
          ≤ lBar F 1 * rBar F (n - 1) + rBar F (n - 1) * rBar F 1 := by linarith
        _ = (lBar F 1 + rBar F 1) * rBar F (n - 1) := by ring
        _ = rBar F (n - 1) := by rw [hsum1, one_mul]
    · refine ⟨F.symm, ?_, ?_, ?_, ?_, ?_⟩
      · unfold MBar; rw [F.size_symm]
      · rw [F.size_symm]; exact hpos
      · simpa [lBar, rBar, FeasibleProfile.symm] using hr_mod
      · simpa [lBar, rBar, FeasibleProfile.symm] using hl_mod
      · rw [hM_decomp F.symm]
        have hsum1 := lBar_add_rBar_one hq F.symm
        have hcmp' : lBar F.symm (n - 1) ≤ rBar F.symm (n - 1) :=
          le_of_not_ge hcmp
        have hmul := mul_le_mul_of_nonneg_right hcmp' (rBar_nonneg F.symm 1)
        calc
          lBar F.symm 1 * rBar F.symm (n - 1) + lBar F.symm (n - 1) * rBar F.symm 1
            ≤ lBar F.symm 1 * rBar F.symm (n - 1) + rBar F.symm (n - 1) * rBar F.symm 1 := by linarith
          _ = (lBar F.symm 1 + rBar F.symm 1) * rBar F.symm (n - 1) := by ring
          _ = rBar F.symm (n - 1) := by rw [hsum1, one_mul]
  rcases h_orient with ⟨G, hMG, hGpos, hlG, hrG, hr_end⟩
  rw [← hMG]
  obtain ⟨t, ht_ge_l1, ht_lt1, ht_root⟩ := exists_chee_root hq (by omega) G hGpos
  have hl1_pos : 0 < lBar G 1 := by unfold lBar; have := G.l1_pos; positivity
  have ht_pos : 0 < t := lt_of_lt_of_le hl1_pos ht_ge_l1
  have hid := polyL_sub_mul_polyR_sub hq (by omega) G t
  rw [ht_root, sub_self, zero_mul] at hid
  have hroot_eq : t ^ (n - 2) * MBar G + polyTail G t = t ^ (n - 2) * (t ^ (n - 1) * (1 - t)) := by
    linarith
  let w : ℕ × ℕ → ℝ := fun p => lBar G p.1 * rBar G p.2 * t ^ ((2 * n - 2) - (p.1 + p.2))
  have hw_nn : ∀ p, 0 ≤ w p := fun p =>
    mul_nonneg (mul_nonneg (lBar_nonneg G p.1) (rBar_nonneg G p.2)) (pow_nonneg (le_of_lt ht_pos) _)
  have htail_nn : 0 ≤ polyTail G t := Finset.sum_nonneg fun p _ => hw_nn p
  have hM_le_beta : MBar G ≤ t ^ (n - 1) * (1 - t) := by
    have : t ^ (n - 2) * MBar G ≤ t ^ (n - 2) * (t ^ (n - 1) * (1 - t)) := by linarith
    exact le_of_mul_le_mul_left this (pow_pos ht_pos _)
  refine ⟨t, ht_pos, ht_lt1, hM_le_beta, ?_⟩
  intro ht_ge_lam
  let kap : ℝ := (1 - lam) * lam / 4
  let Eset : Finset (ℕ × ℕ) := (Finset.Icc 2 (n - 1)).image (fun i => (i, n - 1))
  have hE_sub : Eset ⊆ tailIndexSet n := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
    rcases Finset.mem_Icc.mp hi with ⟨hi2, hin1⟩
    simp only [tailIndexSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    omega
  have hE_sum : ∑ p ∈ Eset, w p = rBar G (n - 1) * t ^ (n - 2) * (t - lBar G 1) := by
    have hinj : Set.InjOn (fun i : ℕ => (i, n - 1)) (Finset.Icc 2 (n - 1)) :=
      fun i1 _ i2 _ h => (Prod.mk.inj h).1
    rw [Finset.sum_image hinj]
    have hpoly : polyL G t = lBar G 1 * t ^ (n - 2) +
        ∑ i ∈ Finset.Icc 2 (n - 1), lBar G i * t ^ (n - 1 - i) := by
      unfold polyL
      have hfirst : Finset.Icc 1 (n - 1) = insert 1 (Finset.Icc 2 (n - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hfirst, Finset.sum_insert (by simp)]
      have : n - 1 - 1 = n - 2 := by omega
      rw [this]
    have hsum_i : ∑ i ∈ Finset.Icc 2 (n - 1), w (i, n - 1) =
        rBar G (n - 1) * ∑ i ∈ Finset.Icc 2 (n - 1), lBar G i * t ^ (n - 1 - i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rcases Finset.mem_Icc.mp hi with ⟨_, hin1⟩
      dsimp only [w]
      have : (2 * n - 2) - (i + (n - 1)) = n - 1 - i := by omega
      rw [this]; ring
    rw [hsum_i]
    have hdiff_L : ∑ i ∈ Finset.Icc 2 (n - 1), lBar G i * t ^ (n - 1 - i) =
        t ^ (n - 2) * (t - lBar G 1) := by
      have hp : t ^ (n - 1) = t ^ (n - 2) * t := by
        rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
      linarith [ht_root]
    rw [hdiff_L]; ring
  let Iset := Finset.Icc 2 (n - 2)
  let phi : ℕ → ℕ × ℕ := fun i =>
    if rBar G 1 * lBar G i / 2 ≤ lBar G (i + 1) then (i + 1, n - i)
    else if lBar G 1 * rBar G (n - i) / 2 ≤ rBar G (n - i + 1) then (i, n - i + 1)
    else (n - i + 1, i + 1)
  have hphi_maps : ∀ i ∈ Iset, phi i ∈ tailIndexSet n := by
    intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨hi2, hin2⟩
    dsimp only [phi]
    split_ifs <;>
      (simp only [tailIndexSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]; omega)
  have hl1r1_lb : kap ≤ lBar G 1 * rBar G 1 / 4 := by
    have hsum1 := lBar_add_rBar_one hq G
    have hl_ge : 1 - lam ≤ lBar G 1 := by linarith
    have hconc : 0 ≤ (lBar G 1 - (1 - lam)) * (lam - lBar G 1) :=
      mul_nonneg (by linarith) (by linarith)
    have hr_eq : rBar G 1 = 1 - lBar G 1 := by linarith
    dsimp only [kap]; rw [hr_eq]
    linarith [show lBar G 1 * (1 - lBar G 1) - (1 - lam) * lam =
      (lBar G 1 - (1 - lam)) * (lam - lBar G 1) by ring]
  have hphi_weight : ∀ i ∈ Iset,
      (kap / t) * (lBar G i * rBar G (n - i)) * t ^ (n - 2) ≤ w (phi i) := by
    intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨hi2, hin2⟩
    have hpow_split : (kap / t) * (lBar G i * rBar G (n - i)) * t ^ (n - 2) =
        kap * (lBar G i * rBar G (n - i)) * t ^ (n - 3) := by
      rw [show n - 2 = (n - 3) + 1 by omega, pow_succ]
      field_simp [ne_of_gt ht_pos]
    rw [hpow_split]
    have hl1_le1 : lBar G 1 ≤ 1 := by have := lBar_add_rBar_one hq G; linarith [rBar_nonneg G 1]
    have hr1_le1 : rBar G 1 ≤ 1 := by have := lBar_add_rBar_one hq G; linarith [lBar_nonneg G 1]
    dsimp only [phi]
    split_ifs with hc1 hc2
    · dsimp only [w]
      rw [show (2 * n - 2) - ((i + 1) + (n - i)) = n - 3 by omega]
      have hkap_r1 : kap ≤ rBar G 1 / 2 := by
        refine hl1r1_lb.trans ?_
        have := mul_le_mul_of_nonneg_right hl1_le1 (rBar_nonneg G 1)
        linarith [rBar_nonneg G 1]
      calc
        kap * (lBar G i * rBar G (n - i)) * t ^ (n - 3)
          ≤ (rBar G 1 / 2) * (lBar G i * rBar G (n - i)) * t ^ (n - 3) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hkap_r1
                  (mul_nonneg (lBar_nonneg G i) (rBar_nonneg G (n - i))))
                (pow_nonneg (le_of_lt ht_pos) _)
        _ = (rBar G 1 * lBar G i / 2) * rBar G (n - i) * t ^ (n - 3) := by ring
        _ ≤ lBar G (i + 1) * rBar G (n - i) * t ^ (n - 3) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hc1 (rBar_nonneg G (n - i)))
              (pow_nonneg (le_of_lt ht_pos) _)
    · dsimp only [w]
      rw [show (2 * n - 2) - (i + (n - i + 1)) = n - 3 by omega]
      have hkap_l1 : kap ≤ lBar G 1 / 2 := by
        refine hl1r1_lb.trans ?_
        have := mul_le_mul_of_nonneg_left hr1_le1 (lBar_nonneg G 1)
        linarith [lBar_nonneg G 1]
      calc
        kap * (lBar G i * rBar G (n - i)) * t ^ (n - 3)
          ≤ (lBar G 1 / 2) * (lBar G i * rBar G (n - i)) * t ^ (n - 3) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hkap_l1
                  (mul_nonneg (lBar_nonneg G i) (rBar_nonneg G (n - i))))
                (pow_nonneg (le_of_lt ht_pos) _)
        _ = lBar G i * (lBar G 1 * rBar G (n - i) / 2) * t ^ (n - 3) := by ring
        _ ≤ lBar G i * rBar G (n - i + 1) * t ^ (n - 3) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hc2 (lBar_nonneg G i))
              (pow_nonneg (le_of_lt ht_pos) _)
    · replace hc1 := lt_of_not_ge hc1
      replace hc2 := lt_of_not_ge hc2
      dsimp only [w]
      rw [show (2 * n - 2) - ((n - i + 1) + (i + 1)) = n - 4 by omega]
      have hstep_i : lBar G i * rBar G 1 ≤ lBar G (i + 1) + rBar G (i + 1) := by
        rw [lBar_add_rBar_step hq G (by omega) (by omega)]
        have hmem : i ∈ Finset.Icc 1 (i + 1 - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        simpa [show i + 1 - i = 1 by omega] using Finset.single_le_sum
          (fun k _ => mul_nonneg (lBar_nonneg G k) (rBar_nonneg G (i + 1 - k))) hmem
      have hstep_j : lBar G 1 * rBar G (n - i) ≤ lBar G (n - i + 1) + rBar G (n - i + 1) := by
        rw [lBar_add_rBar_step hq G (by omega) (by omega)]
        have hmem : 1 ∈ Finset.Icc 1 (n - i + 1 - 1) := Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩
        simpa [show n - i + 1 - 1 = n - i by omega] using Finset.single_le_sum
          (fun k _ => mul_nonneg (lBar_nonneg G k) (rBar_nonneg G (n - i + 1 - k))) hmem
      have hr_lb : rBar G 1 * lBar G i / 2 ≤ rBar G (i + 1) := by linarith
      have hl_lb : lBar G 1 * rBar G (n - i) / 2 ≤ lBar G (n - i + 1) := by linarith
      have hpow_ge : t ^ (n - 3) ≤ t ^ (n - 4) :=
        pow_le_pow_of_le_one (le_of_lt ht_pos) (le_of_lt ht_lt1) (by omega)
      have hprod_lb : (lBar G 1 * rBar G 1 / 4) * (lBar G i * rBar G (n - i)) ≤
          lBar G (n - i + 1) * rBar G (i + 1) := by
        calc
          (lBar G 1 * rBar G 1 / 4) * (lBar G i * rBar G (n - i))
            = (lBar G 1 * rBar G (n - i) / 2) * (rBar G 1 * lBar G i / 2) := by ring
          _ ≤ lBar G (n - i + 1) * rBar G (i + 1) :=
              mul_le_mul hl_lb hr_lb
                (div_nonneg (mul_nonneg (rBar_nonneg G 1) (lBar_nonneg G i)) (by norm_num))
                (lBar_nonneg G (n - i + 1))
      calc
        kap * (lBar G i * rBar G (n - i)) * t ^ (n - 3)
          ≤ (lBar G 1 * rBar G 1 / 4) * (lBar G i * rBar G (n - i)) * t ^ (n - 3) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hl1r1_lb
                  (mul_nonneg (lBar_nonneg G i) (rBar_nonneg G (n - i))))
                (pow_nonneg (le_of_lt ht_pos) _)
        _ ≤ lBar G (n - i + 1) * rBar G (i + 1) * t ^ (n - 3) :=
              mul_le_mul_of_nonneg_right hprod_lb (pow_nonneg (le_of_lt ht_pos) _)
        _ ≤ lBar G (n - i + 1) * rBar G (i + 1) * t ^ (n - 4) :=
              mul_le_mul_of_nonneg_left hpow_ge
                (mul_nonneg (lBar_nonneg G (n - i + 1)) (rBar_nonneg G (i + 1)))
  have hmult_bound : (1 / 2 : ℝ) * (∑ p ∈ Eset, w p) + (1 / 2 : ℝ) * (∑ i ∈ Iset, w (phi i)) ≤
      polyTail G t := by
    have hE_rewrite : ∑ p ∈ Eset, w p =
        ∑ p ∈ tailIndexSet n, (if p ∈ Eset then (1 : ℝ) else 0) * w p := by
      have hfilt : Eset = (tailIndexSet n).filter (fun p => p ∈ Eset) := by
        ext p; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨hE_sub h, h⟩, fun h => h.2⟩
      conv_lhs => rw [hfilt, Finset.sum_filter]
      exact Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
    have hI_rewrite : ∑ i ∈ Iset, w (phi i) =
        ∑ p ∈ tailIndexSet n, ((Iset.filter (fun i => phi i = p)).card : ℝ) * w p := by
      rw [← Finset.sum_fiberwise_of_maps_to hphi_maps]
      apply Finset.sum_congr rfl
      intro p _
      calc
        ∑ i ∈ Iset.filter (fun i => phi i = p), w (phi i)
          = ∑ _i ∈ Iset.filter (fun i => phi i = p), w p :=
              Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
        _ = ((Iset.filter (fun i => phi i = p)).card : ℝ) * w p := by
              rw [Finset.sum_const, nsmul_eq_mul]
    unfold polyTail
    change (1 / 2 : ℝ) * (∑ p ∈ Eset, w p) + (1 / 2 : ℝ) * (∑ i ∈ Iset, w (phi i)) ≤
      ∑ p ∈ tailIndexSet n, w p
    rw [hE_rewrite, hI_rewrite, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p _
    suffices hcoef : (1 / 2 : ℝ) * (if p ∈ Eset then (1 : ℝ) else 0) +
        (1 / 2 : ℝ) * ((Iset.filter (fun i => phi i = p)).card : ℝ) ≤ 1 by
      calc
        (1 / 2 : ℝ) * ((if p ∈ Eset then (1 : ℝ) else 0) * w p) +
            (1 / 2 : ℝ) * (((Iset.filter (fun i => phi i = p)).card : ℝ) * w p)
          = ((1 / 2 : ℝ) * (if p ∈ Eset then (1 : ℝ) else 0) +
              (1 / 2 : ℝ) * ((Iset.filter (fun i => phi i = p)).card : ℝ)) * w p := by ring
        _ ≤ 1 * w p := mul_le_mul_of_nonneg_right hcoef (hw_nn p)
        _ = w p := one_mul _
    by_cases hpE : p ∈ Eset
    · simp only [hpE, ↓reduceIte]
      rcases Finset.mem_image.mp hpE with ⟨u0, _, rfl⟩
      have hcard1 : (Iset.filter (fun i => phi i = (u0, n - 1))).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro i1 hi1 i2 hi2
        rcases Finset.mem_filter.mp hi1 with ⟨hi1_I, hphi1⟩
        rcases Finset.mem_filter.mp hi2 with ⟨hi2_I, hphi2⟩
        rcases Finset.mem_Icc.mp hi1_I with ⟨_, _⟩
        rcases Finset.mem_Icc.mp hi2_I with ⟨_, _⟩
        dsimp only [phi] at hphi1 hphi2
        split_ifs at hphi1 <;> split_ifs at hphi2 <;>
          (rcases Prod.mk.inj hphi1 with ⟨_, _⟩; rcases Prod.mk.inj hphi2 with ⟨_, _⟩; omega)
      have hcardR : ((Iset.filter (fun i => phi i = (u0, n - 1))).card : ℝ) ≤ 1 := by
        exact_mod_cast hcard1
      linarith
    · simp only [hpE, ↓reduceIte]
      have hcard2 : (Iset.filter (fun i => phi i = p)).card ≤ 2 := by
        by_cases hdeg : p.1 + p.2 = n + 1
        · have hsub : Iset.filter (fun i => phi i = p) ⊆ {p.1 - 1, p.1} := by
            intro i hi
            rcases Finset.mem_filter.mp hi with ⟨hi_I, hphi_eq⟩
            rcases Finset.mem_Icc.mp hi_I with ⟨_, _⟩
            rw [Finset.mem_insert, Finset.mem_singleton]
            dsimp only [phi] at hphi_eq
            split_ifs at hphi_eq
            · left; have := (Prod.mk.inj hphi_eq).1; omega
            · right; have := (Prod.mk.inj hphi_eq).1; omega
            · exfalso
              have h1 := (Prod.mk.inj hphi_eq).1
              have h2 := (Prod.mk.inj hphi_eq).2
              omega
          exact (Finset.card_le_card hsub).trans Finset.card_le_two
        · have hsub : Iset.filter (fun i => phi i = p) ⊆ {p.2 - 1} := by
            intro i hi
            rcases Finset.mem_filter.mp hi with ⟨hi_I, hphi_eq⟩
            rcases Finset.mem_Icc.mp hi_I with ⟨_, _⟩
            rw [Finset.mem_singleton]
            dsimp only [phi] at hphi_eq
            split_ifs at hphi_eq
            · exfalso; have h1 := (Prod.mk.inj hphi_eq).1; have h2 := (Prod.mk.inj hphi_eq).2; omega
            · exfalso; have h1 := (Prod.mk.inj hphi_eq).1; have h2 := (Prod.mk.inj hphi_eq).2; omega
            · have := (Prod.mk.inj hphi_eq).2; omega
          exact (Finset.card_le_card hsub).trans (by simp)
      have hcardR : ((Iset.filter (fun i => phi i = p)).card : ℝ) ≤ 2 := by
        exact_mod_cast hcard2
      linarith
  have hI_sum_lb : (kap / t) * FintBar G * t ^ (n - 2) ≤ ∑ i ∈ Iset, w (phi i) := by
    unfold FintBar
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_le_sum hphi_weight
  have ht_sub_l1 : t - lam ≤ t - lBar G 1 := by linarith
  have hMF_nn : 0 ≤ MBar G - FintBar G := by
    rw [MBar_eq_sum G]
    unfold FintBar
    apply sub_nonneg.mpr
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi; rcases Finset.mem_Icc.mp hi with ⟨_, _⟩; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i _ _; exact mul_nonneg (lBar_nonneg G i) (rBar_nonneg G (n - i))
  have hF_nn : 0 ≤ FintBar G :=
    Finset.sum_nonneg fun i _ => mul_nonneg (lBar_nonneg G i) (rBar_nonneg G (n - i))
  have hE_lb : (MBar G - FintBar G) * (t - lam) * t ^ (n - 2) ≤ ∑ p ∈ Eset, w p := by
    rw [hE_sum]
    have h1 : (MBar G - FintBar G) * (t - lam) ≤ rBar G (n - 1) * (t - lBar G 1) :=
      mul_le_mul hr_end ht_sub_l1 (by linarith) (rBar_nonneg G (n - 1))
    calc
      (MBar G - FintBar G) * (t - lam) * t ^ (n - 2)
        ≤ (rBar G (n - 1) * (t - lBar G 1)) * t ^ (n - 2) :=
            mul_le_mul_of_nonneg_right h1 (pow_nonneg (le_of_lt ht_pos) _)
      _ = rBar G (n - 1) * t ^ (n - 2) * (t - lBar G 1) := by ring
  let gMin : ℝ := min (t - lam) (kap / t)
  have hg1 : gMin ≤ t - lam := min_le_left _ _
  have hg2 : gMin ≤ kap / t := min_le_right _ _
  have hcomb_tail : (1 / 2 : ℝ) * gMin * MBar G * t ^ (n - 2) ≤ polyTail G t := by
    have h1 : gMin * (MBar G - FintBar G) ≤ (MBar G - FintBar G) * (t - lam) := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hg1 hMF_nn
    have h2 : gMin * FintBar G ≤ (kap / t) * FintBar G :=
      mul_le_mul_of_nonneg_right hg2 hF_nn
    have h3 : ((1 / 2 : ℝ) * gMin * MBar G) * t ^ (n - 2) ≤
        (1 / 2 : ℝ) * ((MBar G - FintBar G) * (t - lam) * t ^ (n - 2)) +
          (1 / 2 : ℝ) * ((kap / t) * FintBar G * t ^ (n - 2)) := by
      have hp_nn : 0 ≤ t ^ (n - 2) := pow_nonneg (le_of_lt ht_pos) _
      have hlin : (1 / 2 : ℝ) * gMin * MBar G ≤
          (1 / 2 : ℝ) * ((MBar G - FintBar G) * (t - lam)) +
            (1 / 2 : ℝ) * ((kap / t) * FintBar G) := by linarith
      calc
        ((1 / 2 : ℝ) * gMin * MBar G) * t ^ (n - 2)
          ≤ ((1 / 2 : ℝ) * ((MBar G - FintBar G) * (t - lam)) +
              (1 / 2 : ℝ) * ((kap / t) * FintBar G)) * t ^ (n - 2) :=
              mul_le_mul_of_nonneg_right hlin hp_nn
        _ = _ := by ring
    exact h3.trans ((add_le_add
      (mul_le_mul_of_nonneg_left hE_lb (by norm_num))
      (mul_le_mul_of_nonneg_left hI_sum_lb (by norm_num))).trans hmult_bound)
  have hmul_pow : t ^ (n - 2) * (MBar G * (1 + (1 / 2 : ℝ) * gMin)) ≤
      t ^ (n - 2) * (t ^ (n - 1) * (1 - t)) := by
    linarith [hroot_eq, hcomb_tail]
  exact le_of_mul_le_mul_left hmul_pow (pow_pos ht_pos _)

private lemma telescoping_sub_pow_ed (m : ℕ) (w : ℝ) :
    1 - (1 - w) ^ m * (1 + (m : ℝ) * w) =
      ∑ k ∈ Finset.range m, ((k + 1 : ℕ) : ℝ) * w ^ 2 * (1 - w) ^ k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih, pow_succ]; push_cast; ring

private lemma telescoping_add_pow_ed (m : ℕ) (w : ℝ) :
    1 - (1 + w) ^ m * (1 - (m : ℝ) * w) =
      ∑ k ∈ Finset.range m, ((k + 1 : ℕ) : ℝ) * w ^ 2 * (1 + w) ^ k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih, pow_succ]; push_cast; ring

private lemma one_sub_pow_ge_one_sub_mul_ed (k : ℕ) {w : ℝ} (_hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    1 - (k : ℝ) * w ≤ (1 - w) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have h1 : (1 - (k : ℝ) * w) * (1 - w) ≤ (1 - w) ^ k * (1 - w) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have h2 : 1 - ((k + 1 : ℕ) : ℝ) * w ≤ (1 - (k : ℝ) * w) * (1 - w) := by
      push_cast; have : 0 ≤ (k : ℝ) * w ^ 2 := by positivity
      linarith
    exact h2.trans h1

private lemma sum_range_succ_cast_ed (m : ℕ) :
    ∑ k ∈ Finset.range m, ((k + 1 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_range_mul_succ_cast_ed (m : ℕ) :
    ∑ k ∈ Finset.range m, (k : ℝ) * ((k + 1 : ℕ) : ℝ) =
      ((m : ℝ) - 1) * (m : ℝ) * ((m : ℝ) + 1) / 3 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma beta_eq_left_ed {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    let c := ((n : ℝ) - 1) / (n : ℝ)
    let w := (c - t) / c
    t ^ (n - 1) * (1 - t) =
      betaPeak n * ((1 - w) ^ (n - 1) * (1 + ((n - 1 : ℕ) : ℝ) * w)) := by
  intro c w
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hc_ne : c ≠ 0 := div_ne_zero hn1_ne hn_ne
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have ht : t = c * (1 - w) := by dsimp only [w]; field_simp [hc_ne]; ring
  have h1t : 1 - t = (1 / (n : ℝ)) * (1 + ((n - 1 : ℕ) : ℝ) * w) := by
    rw [hcast]; dsimp only [w, c]; field_simp [hn_ne, hn1_ne]; ring
  rw [h1t, show t ^ (n - 1) = (c * (1 - w)) ^ (n - 1) by rw [ht], mul_pow]
  unfold betaPeak; dsimp only [c]; ring

private lemma beta_eq_right_ed {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    let c := ((n : ℝ) - 1) / (n : ℝ)
    let w := (t - c) / c
    t ^ (n - 1) * (1 - t) =
      betaPeak n * ((1 + w) ^ (n - 1) * (1 - ((n - 1 : ℕ) : ℝ) * w)) := by
  intro c w
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hc_ne : c ≠ 0 := div_ne_zero hn1_ne hn_ne
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have ht : t = c * (1 + w) := by dsimp only [w]; field_simp [hc_ne]; ring
  have h1t : 1 - t = (1 / (n : ℝ)) * (1 - ((n - 1 : ℕ) : ℝ) * w) := by
    rw [hcast]; dsimp only [w, c]; field_simp [hn_ne, hn1_ne]; ring
  rw [h1t, show t ^ (n - 1) = (c * (1 + w)) ^ (n - 1) by rw [ht], mul_pow]
  unfold betaPeak; dsimp only [c]; ring

/-- Monotonicity of `t ↦ t^{n - 1} (1 - t)` on `[0, (n - 1) / n]`. -/
private lemma beta_mono_left_ed {n : ℕ} (hn : 2 ≤ n) {t t0 : ℝ}
    (ht0 : 0 ≤ t) (htt0 : t ≤ t0) (ht0_c : t0 ≤ ((n : ℝ) - 1) / (n : ℝ)) :
    t ^ (n - 1) * (1 - t) ≤ t0 ^ (n - 1) * (1 - t0) := by
  let c : ℝ := ((n : ℝ) - 1) / (n : ℝ)
  have hc_pos : 0 < c := by
    dsimp only [c]; have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact div_pos (by linarith) (by positivity)
  have hbp_nn : 0 ≤ betaPeak n := by unfold betaPeak; positivity
  rw [beta_eq_left_ed hn t, beta_eq_left_ed hn t0]
  apply mul_le_mul_of_nonneg_left _ hbp_nn
  let w : ℝ := (c - t) / c
  let w0 : ℝ := (c - t0) / c
  change (1 - w) ^ (n - 1) * (1 + ((n - 1 : ℕ) : ℝ) * w) ≤
    (1 - w0) ^ (n - 1) * (1 + ((n - 1 : ℕ) : ℝ) * w0)
  have hw0_nn : 0 ≤ w0 := div_nonneg (by dsimp only [c] at *; linarith) (le_of_lt hc_pos)
  have hw0_le_w : w0 ≤ w := div_le_div_of_nonneg_right (by linarith) (le_of_lt hc_pos)
  have hw_le1 : w ≤ 1 := by dsimp only [w]; rw [div_le_one hc_pos]; linarith
  by_cases hw0_eq1 : w0 = 1
  · have hw_eq1 : w = 1 := le_antisymm hw_le1 (hw0_eq1 ▸ hw0_le_w)
    rw [hw0_eq1, hw_eq1]
  · have hw0_lt1 : w0 < 1 := lt_of_le_of_ne (hw0_le_w.trans hw_le1) hw0_eq1
    let z : ℝ := (w - w0) / (1 - w0)
    have hz0 : 0 ≤ z := div_nonneg (by linarith) (by linarith)
    have hz1 : z ≤ 1 := by dsimp only [z]; rw [div_le_one (by linarith)]; linarith
    have h1w : 1 - w = (1 - w0) * (1 - z) := by
      dsimp only [z]; field_simp [show 1 - w0 ≠ 0 by linarith]; ring
    have hw_eq : w = w0 + z * (1 - w0) := by linarith
    let m : ℕ := n - 1
    have hlin_le : 1 + (m : ℝ) * w ≤ (1 + (m : ℝ) * w0) * (1 + (m : ℝ) * z) := by
      rw [hw_eq]
      have : 0 ≤ (m : ℝ) * ((m : ℝ) + 1) * w0 * z := by positivity
      linarith
    have hz_tel : (1 - z) ^ m * (1 + (m : ℝ) * z) ≤ 1 := by
      have htel := telescoping_sub_pow_ed m z
      have hnn : 0 ≤ ∑ k ∈ Finset.range m, ((k + 1 : ℕ) : ℝ) * z ^ 2 * (1 - z) ^ k :=
        Finset.sum_nonneg fun k _ =>
          mul_nonneg (mul_nonneg (by positivity) (sq_nonneg z)) (pow_nonneg (by linarith) _)
      linarith
    calc
      (1 - w) ^ m * (1 + (m : ℝ) * w)
        = (1 - w0) ^ m * (1 - z) ^ m * (1 + (m : ℝ) * w) := by rw [h1w, mul_pow]
      _ ≤ (1 - w0) ^ m * (1 - z) ^ m * ((1 + (m : ℝ) * w0) * (1 + (m : ℝ) * z)) :=
          mul_le_mul_of_nonneg_left hlin_le
            (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _))
      _ = ((1 - w0) ^ m * (1 + (m : ℝ) * w0)) * ((1 - z) ^ m * (1 + (m : ℝ) * z)) := by ring
      _ ≤ ((1 - w0) ^ m * (1 + (m : ℝ) * w0)) * 1 :=
          mul_le_mul_of_nonneg_left hz_tel
            (mul_nonneg (pow_nonneg (by linarith) _) (by positivity))
      _ = (1 - w0) ^ m * (1 + (m : ℝ) * w0) := mul_one _

/-- Concave quadratic envelope on `[c - 1 / (2 n), 1]` (`c = (n - 1) / n`, `n ≥ 6`):
`t^{n - 1} (1 - t) ≤ (1 - n^3 / (3 (n - 1)) * (t - c)^2) * betaPeak n`. -/
private lemma beta_quad_envelope_half {n : ℕ} (hn : 6 ≤ n) {t : ℝ}
    (ht_lo : ((n : ℝ) - 1) / (n : ℝ) - 1 / (2 * (n : ℝ)) ≤ t) (ht1 : t ≤ 1) :
    t ^ (n - 1) * (1 - t) ≤
      (1 - (n : ℝ) ^ 3 / (3 * ((n : ℝ) - 1)) * (t - ((n : ℝ) - 1) / (n : ℝ)) ^ 2) *
        betaPeak n := by
  let c : ℝ := ((n : ℝ) - 1) / (n : ℝ)
  have hn6 : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hc_pos : 0 < c := by dsimp only [c]; exact div_pos (by linarith) (by linarith)
  have hbp_pos : 0 < betaPeak n := by unfold betaPeak; positivity
  by_cases htc : t ≤ c
  · rw [beta_eq_left_ed (by omega) t]
    let w : ℝ := (c - t) / c
    change betaPeak n * ((1 - w) ^ (n - 1) * (1 + ((n - 1 : ℕ) : ℝ) * w)) ≤
      (1 - (n : ℝ) ^ 3 / (3 * ((n : ℝ) - 1)) * (t - c) ^ 2) * betaPeak n
    have hw0 : 0 ≤ w := div_nonneg (by linarith) (le_of_lt hc_pos)
    have hw_ub : w ≤ 1 / (2 * ((n : ℝ) - 1)) := by
      dsimp only [w, c]
      have h1 : ((n : ℝ) - 1) / (n : ℝ) - t ≤ 1 / (2 * (n : ℝ)) := by linarith
      have h2 : (1 / (2 * (n : ℝ))) / (((n : ℝ) - 1) / (n : ℝ)) = 1 / (2 * ((n : ℝ) - 1)) := by
        field_simp [show (n : ℝ) ≠ 0 by linarith, show (n : ℝ) - 1 ≠ 0 by linarith]
      rw [← h2]
      exact div_le_div_of_nonneg_right h1 (le_of_lt hc_pos)
    have hw1 : w ≤ 1 := hw_ub.trans (by rw [div_le_one (by linarith)]; linarith)
    have htel := telescoping_sub_pow_ed (n - 1) w
    have hsum_lb : w ^ 2 * (∑ k ∈ Finset.range (n - 1),
          (((k + 1 : ℕ) : ℝ) - (k : ℝ) * ((k + 1 : ℕ) : ℝ) * w)) ≤
        ∑ k ∈ Finset.range (n - 1), ((k + 1 : ℕ) : ℝ) * w ^ 2 * (1 - w) ^ k := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k _
      have hbern := one_sub_pow_ge_one_sub_mul_ed k hw0 hw1
      calc
        w ^ 2 * (((k + 1 : ℕ) : ℝ) - (k : ℝ) * ((k + 1 : ℕ) : ℝ) * w)
          = ((k + 1 : ℕ) : ℝ) * w ^ 2 * (1 - (k : ℝ) * w) := by ring
        _ ≤ ((k + 1 : ℕ) : ℝ) * w ^ 2 * (1 - w) ^ k :=
            mul_le_mul_of_nonneg_left hbern (by positivity)
    have hsum_eval : ∑ k ∈ Finset.range (n - 1),
          (((k + 1 : ℕ) : ℝ) - (k : ℝ) * ((k + 1 : ℕ) : ℝ) * w) =
        ((n : ℝ) * ((n : ℝ) - 1) / 2) * (1 - 2 * ((n : ℝ) - 2) / 3 * w) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_range_succ_cast_ed (n - 1),
        sum_range_mul_succ_cast_ed (n - 1)]
      rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
    have halpha : (2 / 3 : ℝ) ≤ 1 - 2 * ((n : ℝ) - 2) / 3 * w := by
      have hmul : 2 * ((n : ℝ) - 2) / 3 * w ≤
          (2 * ((n : ℝ) - 2) / 3) * (1 / (2 * ((n : ℝ) - 1))) :=
        mul_le_mul_of_nonneg_left hw_ub (by linarith)
      have hle_third : (2 * ((n : ℝ) - 2) / 3) * (1 / (2 * ((n : ℝ) - 1))) ≤ 1 / 3 := by
        rw [mul_one_div, div_le_iff₀ (by linarith)]
        linarith
      linarith
    have hA_eq : w ^ 2 * (((n : ℝ) * ((n : ℝ) - 1) / 2) * (2 / 3 : ℝ)) =
        (n : ℝ) ^ 3 / (3 * ((n : ℝ) - 1)) * (t - c) ^ 2 := by
      dsimp only [w, c]
      field_simp [show (n : ℝ) ≠ 0 by linarith, show (n : ℝ) - 1 ≠ 0 by linarith]
      ring
    have hA_lb : (n : ℝ) ^ 3 / (3 * ((n : ℝ) - 1)) * (t - c) ^ 2 ≤
        ∑ k ∈ Finset.range (n - 1), ((k + 1 : ℕ) : ℝ) * w ^ 2 * (1 - w) ^ k := by
      rw [← hA_eq]
      refine le_trans ?_ hsum_lb
      rw [hsum_eval]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left halpha (by nlinarith)) (sq_nonneg w)
    have hfac : (1 - w) ^ (n - 1) * (1 + ((n - 1 : ℕ) : ℝ) * w) ≤
        1 - (n : ℝ) ^ 3 / (3 * ((n : ℝ) - 1)) * (t - c) ^ 2 := by linarith
    calc
      betaPeak n * ((1 - w) ^ (n - 1) * (1 + ((n - 1 : ℕ) : ℝ) * w))
        ≤ betaPeak n * (1 - (n : ℝ) ^ 3 / (3 * ((n : ℝ) - 1)) * (t - c) ^ 2) :=
          mul_le_mul_of_nonneg_left hfac (le_of_lt hbp_pos)
      _ = _ := mul_comm _ _
  · have hct : c ≤ t := le_of_not_ge htc
    rw [beta_eq_right_ed (by omega) t]
    let w : ℝ := (t - c) / c
    change betaPeak n * ((1 + w) ^ (n - 1) * (1 - ((n - 1 : ℕ) : ℝ) * w)) ≤
      (1 - (n : ℝ) ^ 3 / (3 * ((n : ℝ) - 1)) * (t - c) ^ 2) * betaPeak n
    have hw0 : 0 ≤ w := div_nonneg (by linarith) (le_of_lt hc_pos)
    have htel := telescoping_add_pow_ed (n - 1) w
    have hsum_lb : ((n : ℝ) * ((n : ℝ) - 1) / 2) * w ^ 2 ≤
        ∑ k ∈ Finset.range (n - 1), ((k + 1 : ℕ) : ℝ) * w ^ 2 * (1 + w) ^ k := by
      have h1 : ∀ k ∈ Finset.range (n - 1),
          ((k + 1 : ℕ) : ℝ) * w ^ 2 ≤ ((k + 1 : ℕ) : ℝ) * w ^ 2 * (1 + w) ^ k := by
        intro k _
        have hpow : (1 : ℝ) ≤ (1 + w) ^ k := one_le_pow₀ (by linarith)
        calc
          ((k + 1 : ℕ) : ℝ) * w ^ 2 = ((k + 1 : ℕ) : ℝ) * w ^ 2 * 1 := (mul_one _).symm
          _ ≤ ((k + 1 : ℕ) : ℝ) * w ^ 2 * (1 + w) ^ k :=
              mul_le_mul_of_nonneg_left hpow (by positivity)
      refine le_trans ?_ (Finset.sum_le_sum h1)
      rw [← Finset.sum_mul, sum_range_succ_cast_ed (n - 1),
        Nat.cast_sub (by omega), Nat.cast_one]
      linarith [show ((n : ℝ) - 1) * ((n : ℝ) - 1 + 1) / 2 * w ^ 2 =
        ((n : ℝ) * ((n : ℝ) - 1) / 2) * w ^ 2 by ring]
    have hw_sq : (n : ℝ) ^ 3 / (3 * ((n : ℝ) - 1)) * (t - c) ^ 2 ≤
        ((n : ℝ) * ((n : ℝ) - 1) / 2) * w ^ 2 := by
      have heq : ((n : ℝ) * ((n : ℝ) - 1) / 2) * w ^ 2 =
          (n : ℝ) ^ 3 / (2 * ((n : ℝ) - 1)) * (t - c) ^ 2 := by
        dsimp only [w, c]
        field_simp [show (n : ℝ) ≠ 0 by linarith, show (n : ℝ) - 1 ≠ 0 by linarith]
      rw [heq]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg (t - c))
      exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
    have hfac : (1 + w) ^ (n - 1) * (1 - ((n - 1 : ℕ) : ℝ) * w) ≤
        1 - (n : ℝ) ^ 3 / (3 * ((n : ℝ) - 1)) * (t - c) ^ 2 := by linarith
    calc
      betaPeak n * ((1 + w) ^ (n - 1) * (1 - ((n - 1 : ℕ) : ℝ) * w))
        ≤ betaPeak n * (1 - (n : ℝ) ^ 3 / (3 * ((n : ℝ) - 1)) * (t - c) ^ 2) :=
          mul_le_mul_of_nonneg_left hfac (le_of_lt hbp_pos)
      _ = _ := mul_comm _ _

private lemma telescoping_sub_pow_quad_lb_ed (m : ℕ) {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    1 - (m : ℝ) * ((m : ℝ) + 1) / 2 * w ^ 2 ≤ (1 - w) ^ m * (1 + (m : ℝ) * w) := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hpow_le : (1 - w) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hstep : (1 - w) ^ (k + 1) * (1 + ((k + 1 : ℕ) : ℝ) * w) =
        (1 - w) ^ k * (1 + (k : ℝ) * w) - ((k : ℝ) + 1) * w ^ 2 * (1 - w) ^ k := by
      rw [pow_succ]; push_cast; ring
    rw [hstep]; push_cast
    have hrem : ((k : ℝ) + 1) * w ^ 2 * (1 - w) ^ k ≤ ((k : ℝ) + 1) * w ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left hpow_le (by positivity)
    linarith [show 1 - ((k : ℝ) + 1) * ((k : ℝ) + 1 + 1) / 2 * w ^ 2 =
      (1 - (k : ℝ) * ((k : ℝ) + 1) / 2 * w ^ 2) - ((k : ℝ) + 1) * w ^ 2 by ring]

private lemma one_add_pow_le_inv_bernoulli_ed (k : ℕ) {w : ℝ} (hw0 : 0 ≤ w)
    (hkw : (k : ℝ) * w < 1) :
    (1 + w) ^ k ≤ 1 / (1 - (k : ℝ) * w) := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    have hw_lt1 : w < 1 := by nlinarith
    have hprod_le : (1 + w) ^ k * (1 - w) ^ k ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith [sq_nonneg w])
    have hbern := one_sub_pow_ge_one_sub_mul_ed k hw0 (le_of_lt hw_lt1)
    rw [le_div_iff₀ (by linarith)]
    exact (mul_le_mul_of_nonneg_left hbern (by positivity)).trans hprod_le

private lemma telescoping_add_pow_quad_lb_ed (m : ℕ) {w : ℝ} (hw0 : 0 ≤ w)
    (hmw : (m : ℝ) * w < 1) :
    1 - (m : ℝ) * ((m : ℝ) + 1) / (2 * (1 - (m : ℝ) * w)) * w ^ 2 ≤
      (1 + w) ^ m * (1 - (m : ℝ) * w) := by
  let M : ℝ := 1 / (1 - (m : ℝ) * w)
  suffices hgen : ∀ j : ℕ, j ≤ m →
      1 - (j : ℝ) * ((j : ℝ) + 1) / 2 * M * w ^ 2 ≤ (1 + w) ^ j * (1 - (j : ℝ) * w) by
    have hfin := hgen m (le_refl m)
    have heq : 1 - (m : ℝ) * ((m : ℝ) + 1) / (2 * (1 - (m : ℝ) * w)) * w ^ 2 =
        1 - (m : ℝ) * ((m : ℝ) + 1) / 2 * M * w ^ 2 := by
      dsimp only [M]; field_simp [show 1 - (m : ℝ) * w ≠ 0 by linarith]
    rw [heq]; exact hfin
  intro j
  induction j with
  | zero => intro _; simp
  | succ k ih =>
    intro hkm
    have hkm_R : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show k ≤ m by omega)
    have hk_lt : (k : ℝ) * w < 1 := by nlinarith
    have hpow := one_add_pow_le_inv_bernoulli_ed k hw0 hk_lt
    have hinv_le : 1 / (1 - (k : ℝ) * w) ≤ M :=
      one_div_le_one_div_of_le (by linarith) (by nlinarith)
    have hpow_M : (1 + w) ^ k ≤ M := hpow.trans hinv_le
    have hstep : (1 + w) ^ (k + 1) * (1 - ((k + 1 : ℕ) : ℝ) * w) =
        (1 + w) ^ k * (1 - (k : ℝ) * w) - ((k : ℝ) + 1) * w ^ 2 * (1 + w) ^ k := by
      rw [pow_succ]; push_cast; ring
    rw [hstep]
    have hprev := ih (by omega)
    have hrem : ((k : ℝ) + 1) * w ^ 2 * (1 + w) ^ k ≤ ((k : ℝ) + 1) * w ^ 2 * M :=
      mul_le_mul_of_nonneg_left hpow_M (by positivity)
    push_cast
    linarith [show 1 - ((k : ℝ) + 1) * ((k : ℝ) + 1 + 1) / 2 * M * w ^ 2 =
      (1 - (k : ℝ) * ((k : ℝ) + 1) / 2 * M * w ^ 2) - ((k : ℝ) + 1) * w ^ 2 * M by ring]

/-- Unified lower bound on `((q - b + 1) / q)^{n - 1} * ((b - 1) / q) / betaPeak n`:
across both `q ≤ (b - 1) * n` and `(b - 1) * n < q`, the normalized `(r = b - 1)` Blackburn split
is at least `1 - n * (s - b + 1)^2 / (2 * (n - 1)^2 * (b - 1) * q)` (`s = q - (b - 1)(n - 1)`). -/
private lemma blackburn_target_ratio_lb {q n b : ℕ}
    (hn98 : 98 ≤ n) (hb48 : 48 ≤ b) (hq_lo : (b - 1) * (n - 1) ≤ q) :
    let s : ℝ := ((q - (b - 1) * (n - 1) : ℕ) : ℝ)
    let Lu : ℝ := (n : ℝ) * (s - (b : ℝ) + 1) ^ 2 /
      (2 * ((n : ℝ) - 1) ^ 2 * ((b : ℝ) - 1) * (q : ℝ))
    (1 - Lu) * betaPeak n ≤
      (((q - b + 1 : ℕ) : ℝ) / (q : ℝ)) ^ (n - 1) *
        (1 - ((q - b + 1 : ℕ) : ℝ) / (q : ℝ)) := by
  intro s Lu
  have hn_R : (98 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn98
  have hb_R : (48 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb48
  have hq_ge : (b - 1) * (n - 1) ≤ q := hq_lo
  have hq_pos : (0 : ℝ) < (q : ℝ) := by
    have : 47 * 97 ≤ q := le_trans (Nat.mul_le_mul (by omega) (by omega)) hq_lo
    exact Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hb1_pos : (0 : ℝ) < (b : ℝ) - 1 := by linarith
  have hc_pos_bp : (0 : ℝ) < ((n : ℝ) - 1) / (n : ℝ) := div_pos hn1_pos (by linarith)
  have hbp_pos : 0 < betaPeak n := by unfold betaPeak; positivity
  have hs_eq : (q : ℝ) = ((b : ℝ) - 1) * ((n : ℝ) - 1) + s := by
    dsimp only [s]
    rw [Nat.cast_sub hq_lo, Nat.cast_mul,
      Nat.cast_sub (show 1 ≤ b by omega), Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
    ring
  have hqb_le : b ≤ q + 1 := by
    have hbq : b ≤ q := le_trans (by omega : b ≤ (b - 1) * 97)
      (le_trans (Nat.mul_le_mul_left (b - 1) (by omega)) hq_lo)
    omega
  let tB : ℝ := ((q - b + 1 : ℕ) : ℝ) / (q : ℝ)
  let c : ℝ := ((n : ℝ) - 1) / (n : ℝ)
  have hc_pos : 0 < c := div_pos hn1_pos (by linarith)
  have htB_eq : tB = 1 - ((b : ℝ) - 1) / (q : ℝ) := by
    dsimp only [tB]
    have hcast : ((q - b + 1 : ℕ) : ℝ) = (q : ℝ) - ((b : ℝ) - 1) := by
      have h1 : q - b + 1 = q + 1 - b := by
        have hbq : b ≤ q := le_trans (by omega : b ≤ (b - 1) * 97)
          (le_trans (Nat.mul_le_mul_left (b - 1) (by omega)) hq_lo)
        omega
      rw [h1, Nat.cast_sub hqb_le, Nat.cast_add, Nat.cast_one]; ring
    rw [hcast, sub_div, div_self (ne_of_gt hq_pos)]
  have hcast_n1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  by_cases hq_bn : q ≤ (b - 1) * n
  · -- Left side `tB ≤ c`
    let w : ℝ := (c - tB) / c
    have hw_eq : w = (((b : ℝ) - 1) * (n : ℝ) - (q : ℝ)) / (((n : ℝ) - 1) * (q : ℝ)) := by
      dsimp only [w, c]; rw [htB_eq]
      field_simp [ne_of_gt hq_pos, hn_ne, ne_of_gt hn1_pos]; ring
    have hw0 : 0 ≤ w := by
      rw [hw_eq]
      have : (q : ℝ) ≤ ((b : ℝ) - 1) * (n : ℝ) := by
        have hR : (q : ℝ) ≤ (((b - 1) * n : ℕ) : ℝ) := by exact_mod_cast hq_bn
        rw [Nat.cast_mul, Nat.cast_sub (show 1 ≤ b by omega), Nat.cast_one] at hR
        exact hR
      exact div_nonneg (by linarith) (mul_nonneg (le_of_lt hn1_pos) (le_of_lt hq_pos))
    have hw1 : w ≤ 1 := by
      rw [hw_eq, div_le_one (mul_pos hn1_pos hq_pos)]
      rw [hs_eq]
      have hs0 : 0 ≤ s := by dsimp only [s]; exact Nat.cast_nonneg _
      nlinarith
    have hbeta : tB ^ (n - 1) * (1 - tB) =
        betaPeak n * ((1 - w) ^ (n - 1) * (1 + ((n - 1 : ℕ) : ℝ) * w)) :=
      beta_eq_left_ed (by omega) tB
    change (1 - Lu) * betaPeak n ≤ tB ^ (n - 1) * (1 - tB)
    rw [hbeta, mul_comm (1 - Lu) (betaPeak n)]
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hbp_pos)
    refine le_trans ?_ (telescoping_sub_pow_quad_lb_ed (n - 1) hw0 hw1)
    rw [hcast_n1]
    suffices hloss : ((n : ℝ) - 1) * ((n : ℝ) - 1 + 1) / 2 * w ^ 2 ≤ Lu by linarith
    dsimp only [Lu]; rw [hw_eq]
    have hnum_eq : (((b : ℝ) - 1) * (n : ℝ) - (q : ℝ)) ^ 2 = (s - (b : ℝ) + 1) ^ 2 := by
      rw [hs_eq]; ring
    have hlhs_simp : ((n : ℝ) - 1) * ((n : ℝ) - 1 + 1) / 2 *
        ((((b : ℝ) - 1) * (n : ℝ) - (q : ℝ)) / (((n : ℝ) - 1) * (q : ℝ))) ^ 2 =
        (n : ℝ) * (s - (b : ℝ) + 1) ^ 2 / (2 * ((n : ℝ) - 1) * (q : ℝ) ^ 2) := by
      rw [div_pow, hnum_eq]
      field_simp [ne_of_gt hn1_pos, ne_of_gt hq_pos]; ring
    rw [hlhs_simp]
    have hden_lu : 0 < 2 * ((n : ℝ) - 1) ^ 2 * ((b : ℝ) - 1) * (q : ℝ) :=
      mul_pos (mul_pos (mul_pos zero_lt_two (sq_pos_of_pos hn1_pos)) hb1_pos) hq_pos
    apply div_le_div_of_nonneg_left (mul_nonneg (by linarith) (sq_nonneg _)) hden_lu
    have hq_lb_R : ((b : ℝ) - 1) * ((n : ℝ) - 1) ≤ (q : ℝ) := by
      rw [hs_eq]; have : 0 ≤ s := by dsimp only [s]; exact Nat.cast_nonneg _
      linarith
    have hm_den := mul_le_mul_of_nonneg_left hq_lb_R
      (le_of_lt (mul_pos (mul_pos zero_lt_two hn1_pos) hq_pos))
    linarith [show 2 * ((n : ℝ) - 1) * (q : ℝ) * (((b : ℝ) - 1) * ((n : ℝ) - 1)) =
        2 * ((n : ℝ) - 1) ^ 2 * ((b : ℝ) - 1) * (q : ℝ) by ring,
      show 2 * ((n : ℝ) - 1) * (q : ℝ) * (q : ℝ) =
        2 * ((n : ℝ) - 1) * (q : ℝ) ^ 2 by ring]
  · -- Right side `c < tB`
    have hbn_lt : (b - 1) * n < q := lt_of_not_ge hq_bn
    let w : ℝ := (tB - c) / c
    have hw_eq : w = ((q : ℝ) - ((b : ℝ) - 1) * (n : ℝ)) / (((n : ℝ) - 1) * (q : ℝ)) := by
      dsimp only [w, c]; rw [htB_eq]
      field_simp [ne_of_gt hq_pos, hn_ne, ne_of_gt hn1_pos]; ring
    have hw0 : 0 ≤ w := by
      rw [hw_eq]
      have hR : (((b - 1) * n : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast (le_of_lt hbn_lt)
      rw [Nat.cast_mul, Nat.cast_sub (show 1 ≤ b by omega), Nat.cast_one] at hR
      exact div_nonneg (by linarith) (mul_nonneg (le_of_lt hn1_pos) (le_of_lt hq_pos))
    have h1mw_eq : 1 - ((n : ℝ) - 1) * w = ((b : ℝ) - 1) * (n : ℝ) / (q : ℝ) := by
      rw [hw_eq]
      field_simp [ne_of_gt hn1_pos, ne_of_gt hq_pos]; ring
    have hmw : ((n - 1 : ℕ) : ℝ) * w < 1 := by
      rw [hcast_n1]
      have : 0 < ((b : ℝ) - 1) * (n : ℝ) / (q : ℝ) :=
        div_pos (mul_pos hb1_pos (by linarith)) hq_pos
      linarith
    have hbeta : tB ^ (n - 1) * (1 - tB) =
        betaPeak n * ((1 + w) ^ (n - 1) * (1 - ((n - 1 : ℕ) : ℝ) * w)) :=
      beta_eq_right_ed (by omega) tB
    change (1 - Lu) * betaPeak n ≤ tB ^ (n - 1) * (1 - tB)
    rw [hbeta, mul_comm (1 - Lu) (betaPeak n)]
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hbp_pos)
    refine le_trans ?_ (telescoping_add_pow_quad_lb_ed (n - 1) hw0 hmw)
    rw [hcast_n1]
    suffices hloss : ((n : ℝ) - 1) * ((n : ℝ) - 1 + 1) / (2 * (1 - ((n : ℝ) - 1) * w)) * w ^ 2 ≤
        Lu by linarith
    dsimp only [Lu]
    have hnum_eq : ((q : ℝ) - ((b : ℝ) - 1) * (n : ℝ)) ^ 2 = (s - (b : ℝ) + 1) ^ 2 := by
      rw [hs_eq]; ring
    have hlhs_simp : ((n : ℝ) - 1) * ((n : ℝ) - 1 + 1) / (2 * (1 - ((n : ℝ) - 1) * w)) * w ^ 2 =
        (s - (b : ℝ) + 1) ^ 2 / (2 * ((b : ℝ) - 1) * ((n : ℝ) - 1) * (q : ℝ)) := by
      rw [h1mw_eq, hw_eq, div_pow, hnum_eq]
      field_simp [ne_of_gt hn1_pos, ne_of_gt hb1_pos, ne_of_gt hq_pos, hn_ne]; ring
    have hden1 : 0 < 2 * ((b : ℝ) - 1) * ((n : ℝ) - 1) * (q : ℝ) :=
      mul_pos (mul_pos (mul_pos zero_lt_two hb1_pos) hn1_pos) hq_pos
    have hden2 : 0 < 2 * ((n : ℝ) - 1) ^ 2 * ((b : ℝ) - 1) * (q : ℝ) :=
      mul_pos (mul_pos (mul_pos zero_lt_two (sq_pos_of_pos hn1_pos)) hb1_pos) hq_pos
    rw [hlhs_simp, div_le_div_iff₀ hden1 hden2]
    have hnn : 0 ≤ (s - (b : ℝ) + 1) ^ 2 * (2 * ((b : ℝ) - 1) * ((n : ℝ) - 1) * (q : ℝ)) :=
      mul_nonneg (sq_nonneg _) (le_of_lt hden1)
    nlinarith

private lemma case3_quad_poly {b n s : ℝ}
    (hb48 : 48 ≤ b) (h2b2 : 2 * b + 2 ≤ n) (hb2_16n : 16 * n ≤ b ^ 2)
    (hs0 : 0 ≤ s) (hs2_2bn : s ^ 2 ≤ 2 * b * n) :
    let q := (b - 1) * (n - 1) + s
    let cml := (2 * n + b - 1 - s) / (n * q)
    let Lu := n * (s - b + 1) ^ 2 / (2 * (n - 1) ^ 2 * (b - 1) * q)
    0 < (1 / 2 : ℝ) * cml - 3 * (n - 1) / (16 * n ^ 3) - (1 + 1 / n) * Lu := by
  intro q cml Lu
  have hn98 : 98 ≤ n := by linarith
  have hq_pos : 0 < q := by
    dsimp only [q]
    have : 47 * 97 ≤ (b - 1) * (n - 1) := mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    linarith
  have hn_pos : 0 < n := by linarith
  have hn1_pos : 0 < n - 1 := by linarith
  have hb1_pos : 0 < b - 1 := by linarith
  have hden : 0 < 16 * n ^ 3 * (b - 1) * (n - 1) ^ 2 * q := by positivity
  suffices hnum : 0 < (16 * n ^ 3 * (b - 1) * (n - 1) ^ 2 * q) *
      ((1 / 2 : ℝ) * cml - 3 * (n - 1) / (16 * n ^ 3) - (1 + 1 / n) * Lu) by
    exact pos_of_mul_pos_right hnum (le_of_lt hden)
  obtain ⟨re, hre_def⟩ : ∃ re : ℝ, re =
      -3 * b ^ 2 * n ^ 4 - 12 * b ^ 2 * n ^ 3 - 10 * b ^ 2 * n ^ 2 +
        12 * b ^ 2 * n - 3 * b ^ 2 + 8 * b * n ^ 4 * s - 42 * b * n ^ 4 +
        29 * b * n ^ 3 * s + 40 * b * n ^ 3 + b * n ^ 2 * s + 20 * b * n ^ 2 -
        9 * b * n * s - 24 * b * n + 3 * b * s + 6 * b - 16 * n ^ 5 -
        8 * n ^ 4 * s + 29 * n ^ 4 - 29 * n ^ 3 * s - 28 * n ^ 3 - n ^ 2 * s -
        10 * n ^ 2 + 9 * n * s + 12 * n - 3 * s - 3 := ⟨_, rfl⟩
  have hclear : (16 * n ^ 3 * (b - 1) * (n - 1) ^ 2 * q) *
      ((1 / 2 : ℝ) * cml - 3 * (n - 1) / (16 * n ^ 3) - (1 + 1 / n) * Lu) =
      (8 * n ^ 4 + 8 * n ^ 3) * (2 * b * n - s ^ 2) + re := by
    dsimp only [cml, Lu]
    have hq_ne : q ≠ 0 := ne_of_gt hq_pos
    have hn_ne : n ≠ 0 := ne_of_gt hn_pos
    have hn1_ne : n - 1 ≠ 0 := ne_of_gt hn1_pos
    have hb1_ne : b - 1 ≠ 0 := ne_of_gt hb1_pos
    have h1 : (16 * n ^ 3 * (b - 1) * (n - 1) ^ 2 * q) *
        ((1 / 2 : ℝ) * ((2 * n + b - 1 - s) / (n * q)) -
          3 * (n - 1) / (16 * n ^ 3) -
          (1 + 1 / n) * (n * (s - b + 1) ^ 2 / (2 * (n - 1) ^ 2 * (b - 1) * q))) =
        8 * n ^ 2 * (b - 1) * (n - 1) ^ 2 * (2 * n + b - 1 - s) -
          3 * (b - 1) * (n - 1) ^ 3 * q -
          8 * n ^ 3 * (n + 1) * (s - b + 1) ^ 2 := by
      field_simp [hq_ne, hn_ne, hn1_ne, hb1_ne]; ring
    rw [h1, hre_def]; dsimp only [q]; ring
  rw [hclear]; clear hclear
  have hre_lb : 7 * b * n ^ 4 * s - 5 * b ^ 2 * n ^ 4 - 17 * n ^ 5 < re := by
    have hid_re : re - (7 * b * n ^ 4 * s - 5 * b ^ 2 * n ^ 4 - 17 * n ^ 5) =
        b * n ^ 4 * (b - 42) +
        b ^ 2 * n ^ 2 * (n ^ 2 - 12 * n - 10) +
        3 * b ^ 2 * (4 * n - 1) +
        b * (40 * n ^ 3 + 20 * n ^ 2 - 24 * n + 6) +
        n ^ 4 * s * (b - 8) +
        29 * n ^ 3 * s * (b - 1) +
        n * s * ((b - 1) * n - 9 * b + 9) +
        3 * s * (b - 1) +
        (n ^ 5 + 29 * n ^ 4 - 28 * n ^ 3 - 10 * n ^ 2 + 12 * n - 3) := by
      rw [hre_def]; ring
    have hn2_dom : 0 ≤ n ^ 2 - 12 * n - 10 := by
      have : 98 * n ≤ n ^ 2 := by
        have := mul_le_mul_of_nonneg_right hn98 (le_of_lt hn_pos)
        linarith [show n * n = n ^ 2 by ring]
      linarith
    have hbn_dom : 0 ≤ (b - 1) * n - 9 * b + 9 := by
      have : (b - 1) * 98 ≤ (b - 1) * n := mul_le_mul_of_nonneg_left hn98 (by linarith)
      linarith
    have hb_poly : 0 ≤ 40 * n ^ 3 + 20 * n ^ 2 - 24 * n + 6 := by
      have : 24 * n ≤ 20 * n ^ 2 := by nlinarith
      have : 0 ≤ 40 * n ^ 3 := by positivity
      linarith
    have hn5_poly : 0 < n ^ 5 + 29 * n ^ 4 - 28 * n ^ 3 - 10 * n ^ 2 + 12 * n - 3 := by
      have h43 : 28 * n ^ 3 ≤ 28 * n ^ 4 := by
        have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ n by linarith) (show 0 ≤ 28 * n ^ 3 by positivity)
        linarith [show n * (28 * n ^ 3) = 28 * n ^ 4 by ring]
      have h42 : 10 * n ^ 2 ≤ n ^ 4 := by
        have h1 : (10 : ℝ) ≤ n ^ 2 := by nlinarith
        have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ n ^ 2 by positivity)
        linarith [show n ^ 2 * n ^ 2 = n ^ 4 by ring]
      have h5pos : 0 < n ^ 5 := by positivity
      linarith
    have hp1 : 0 ≤ b * n ^ 4 * (b - 42) := mul_nonneg (by positivity) (by linarith)
    have hp2 : 0 ≤ b ^ 2 * n ^ 2 * (n ^ 2 - 12 * n - 10) := mul_nonneg (by positivity) hn2_dom
    have hp3 : 0 ≤ 3 * b ^ 2 * (4 * n - 1) := mul_nonneg (by positivity) (by linarith)
    have hp4 : 0 ≤ b * (40 * n ^ 3 + 20 * n ^ 2 - 24 * n + 6) := mul_nonneg (by linarith) hb_poly
    have hp5 : 0 ≤ n ^ 4 * s * (b - 8) := mul_nonneg (by positivity) (by linarith)
    have hp6 : 0 ≤ 29 * n ^ 3 * s * (b - 1) := mul_nonneg (by positivity) (by linarith)
    have hp7 : 0 ≤ n * s * ((b - 1) * n - 9 * b + 9) := mul_nonneg (by positivity) hbn_dom
    have hp8 : 0 ≤ 3 * s * (b - 1) := mul_nonneg (by positivity) (by linarith)
    linarith
  clear hre_def
  by_cases hsb : s ≤ b
  · -- When `s ≤ b`, `2 * b * n - s^2 ≥ (3 / 2) * b * n`:
    have hs2_b2 : s ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hs0 hsb 2
    have h2b_n : 2 * b ≤ n := by linarith
    have hb2_half : 2 * b ^ 2 ≤ b * n := by
      have := mul_le_mul_of_nonneg_left h2b_n (show 0 ≤ b by linarith)
      linarith [show b * (2 * b) = 2 * b ^ 2 by ring]
    have hU_lb : 3 * b * n ≤ 2 * (2 * b * n - s ^ 2) := by linarith
    have hqU_lb : 12 * b * n ^ 5 ≤ (8 * n ^ 4 + 8 * n ^ 3) * (2 * b * n - s ^ 2) := by
      have h8n3 : 0 ≤ 8 * n ^ 3 := by positivity
      have h1 : 8 * n ^ 4 * (2 * b * n - s ^ 2) ≤ (8 * n ^ 4 + 8 * n ^ 3) * (2 * b * n - s ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have h2 : 12 * b * n ^ 5 ≤ 8 * n ^ 4 * (2 * b * n - s ^ 2) := by
        have := mul_le_mul_of_nonneg_left hU_lb (show 0 ≤ 4 * n ^ 4 by positivity)
        linarith [show 4 * n ^ 4 * (3 * b * n) = 12 * b * n ^ 5 by ring,
          show 4 * n ^ 4 * (2 * (2 * b * n - s ^ 2)) = 8 * n ^ 4 * (2 * b * n - s ^ 2) by ring]
      exact h2.trans h1
    have h5b2 : 5 * b ^ 2 * n ^ 4 ≤ 3 * b * n ^ 5 := by
      have := mul_le_mul_of_nonneg_left hb2_half (show 0 ≤ 5 * n ^ 4 by positivity)
      have : 0 ≤ b * n ^ 5 := by positivity
      linarith [show 5 * n ^ 4 * (2 * b ^ 2) = 10 * b ^ 2 * n ^ 4 by ring,
        show 5 * n ^ 4 * (b * n) = 5 * b * n ^ 5 by ring]
    have h17n5 : 17 * n ^ 5 ≤ b * n ^ 5 :=
      mul_le_mul_of_nonneg_right (by linarith : 17 ≤ b) (by positivity)
    have h7bs : 0 ≤ 7 * b * n ^ 4 * s := by positivity
    have hbn5_nn : 0 ≤ b * n ^ 5 := mul_nonneg (by linarith) (pow_nonneg (le_of_lt hn_pos) 5)
    linarith
  · -- When `b < s`, `7 * b * n^4 * s ≥ 7 * b^2 * n^4 = 5 * b^2 * n^4 + 2 * b^2 * n^4 ≥ 5 * b^2 * n^4 + 32 * n^5`:
    have hbs : b ≤ s := le_of_lt (lt_of_not_ge hsb)
    have hqU_nn : 0 ≤ (8 * n ^ 4 + 8 * n ^ 3) * (2 * b * n - s ^ 2) :=
      mul_nonneg (by positivity) (by linarith)
    have h7bs_lb : 7 * b ^ 2 * n ^ 4 ≤ 7 * b * n ^ 4 * s := by
      have := mul_le_mul_of_nonneg_left hbs (show 0 ≤ 7 * b * n ^ 4 by positivity)
      linarith [show 7 * b * n ^ 4 * b = 7 * b ^ 2 * n ^ 4 by ring]
    have h2b2_32 : 32 * n ^ 5 ≤ 2 * b ^ 2 * n ^ 4 := by
      have := mul_le_mul_of_nonneg_right hb2_16n (show 0 ≤ 2 * n ^ 4 by positivity)
      linarith [show 16 * n * (2 * n ^ 4) = 32 * n ^ 5 by ring,
        show b ^ 2 * (2 * n ^ 4) = 2 * b ^ 2 * n ^ 4 by ring]
    have hn5_pos : 0 < n ^ 5 := by positivity
    linarith

private lemma case3_tail_lt_target {b n s t M B : ℝ}
    (hb48 : 48 ≤ b) (h2b2 : 2 * b + 2 ≤ n) (hb2_16n : 16 * n ≤ b ^ 2)
    (hs0 : 0 ≤ s) (hs2_le : s ^ 2 ≤ 2 * b * n)
    (hB_pos : 0 < B)
    (ht_ge : 1 - (b + 1) / ((b - 1) * (n - 1) + s) ≤ t)
    (htail : M * (1 + (1 / 2 : ℝ) * min
        (t - (1 - (b + 1) / ((b - 1) * (n - 1) + s)))
        ((1 - (1 - (b + 1) / ((b - 1) * (n - 1) + s))) *
          (1 - (b + 1) / ((b - 1) * (n - 1) + s)) / 4)) ≤
      (1 - n ^ 3 / (3 * (n - 1)) * (t - (n - 1) / n) ^ 2) * B) :
    M < (1 - n * (s - b + 1) ^ 2 /
      (2 * (n - 1) ^ 2 * (b - 1) * ((b - 1) * (n - 1) + s))) * B := by
  have hn98 : 98 ≤ n := by linarith
  have hn_pos : 0 < n := by linarith
  have hn1_pos : 0 < n - 1 := by linarith
  have hb1_pos : 0 < b - 1 := by linarith
  obtain ⟨q, hq_def⟩ : ∃ q, q = (b - 1) * (n - 1) + s := ⟨_, rfl⟩
  rw [← hq_def] at ht_ge htail ⊢
  have hbn1_ge : 47 * 97 ≤ (b - 1) * (n - 1) :=
    mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  have hq_pos : 0 < q := by rw [hq_def]; linarith
  obtain ⟨lam, hlam_def⟩ : ∃ lam, lam = 1 - (b + 1) / q := ⟨_, rfl⟩
  rw [← hlam_def] at ht_ge htail
  obtain ⟨kap, hkap_def⟩ : ∃ kap, kap = (1 - lam) * lam / 4 := ⟨_, rfl⟩
  rw [← hkap_def] at htail
  obtain ⟨c, hc_def⟩ : ∃ c, c = (n - 1) / n := ⟨_, rfl⟩
  obtain ⟨A, hA_def⟩ : ∃ A, A = n ^ 3 / (3 * (n - 1)) := ⟨_, rfl⟩
  rw [← hc_def, ← hA_def] at htail
  obtain ⟨Lu, hLu_def⟩ : ∃ Lu, Lu = n * (s - b + 1) ^ 2 / (2 * (n - 1) ^ 2 * (b - 1) * q) :=
    ⟨_, rfl⟩
  rw [← hLu_def]
  have hlam_half : (1 / 2 : ℝ) ≤ lam := by
    rw [hlam_def]
    suffices h : (b + 1) / q ≤ 1 / 2 by linarith
    rw [div_le_div_iff₀ hq_pos zero_lt_two, hq_def]
    have hbn97 : (b - 1) * 97 ≤ (b - 1) * (n - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hb1_pos)
    linarith
  have hlam_lt1 : lam < 1 := by
    rw [hlam_def]
    have : 0 < (b + 1) / q := div_pos (by linarith) hq_pos
    linarith
  have hkap_pos : 0 < kap := by
    rw [hkap_def]
    exact div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
  have hA_pos : 0 < A := by
    rw [hA_def]
    exact div_pos (pow_pos hn_pos 3) (by linarith)
  have hcml_eq : c - lam = (2 * n + b - 1 - s) / (n * q) := by
    rw [hc_def, hlam_def]
    have h1 : (n - 1) / n - (1 - (b + 1) / q) = ((b + 1) * n - q) / (n * q) := by
      field_simp [ne_of_gt hn_pos, ne_of_gt hq_pos]; ring
    rw [h1, hq_def]; congr 1; ring
  have hcml_le_2n : c - lam ≤ 2 / n := by
    rw [hcml_eq, div_le_div_iff₀ (mul_pos hn_pos hq_pos) hn_pos]
    have hsub : 2 * n + b - 1 - s ≤ 2 * q := by
      rw [hq_def]
      have h1 : 47 * (n - 1) ≤ (b - 1) * (n - 1) :=
        mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hn1_pos)
      have h2 : (b - 1) * 97 ≤ (b - 1) * (n - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hb1_pos)
      linarith
    have hm := mul_le_mul_of_nonneg_right hsub (le_of_lt hn_pos)
    linarith [show 2 * q * n = 2 * (n * q) by ring]
  have hpoly3 : 0 < (1 / 2 : ℝ) * (c - lam) - 3 * (n - 1) / (16 * n ^ 3) - (1 + 1 / n) * Lu := by
    have hp := case3_quad_poly hb48 h2b2 hb2_16n hs0 hs2_le
    dsimp only at hp
    rwa [← hq_def, ← hcml_eq, ← hLu_def] at hp
  have hLu_nn : 0 ≤ Lu := by
    rw [hLu_def]
    exact div_nonneg (mul_nonneg (le_of_lt hn_pos) (sq_nonneg _))
      (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (le_of_lt hb1_pos))
        (le_of_lt hq_pos))
  have h3pos : 0 < 3 * (n - 1) / (16 * n ^ 3) :=
    div_pos (by linarith) (mul_pos (by norm_num) (pow_pos hn_pos 3))
  have hLu_lt1 : Lu < 1 := by
    have h1 : (1 + 1 / n) * Lu < (1 / 2 : ℝ) * (c - lam) := by linarith
    have h2 : (1 / 2 : ℝ) * (c - lam) ≤ 1 / n := by
      have hm := mul_le_mul_of_nonneg_left hcml_le_2n (by norm_num : (0 : ℝ) ≤ 1 / 2)
      linarith [show (1 / 2 : ℝ) * (2 / n) = 1 / n by ring]
    have h3 : Lu ≤ (1 + 1 / n) * Lu := by
      have : 0 ≤ (1 / n) * Lu := mul_nonneg (div_nonneg zero_le_one (le_of_lt hn_pos)) hLu_nn
      linarith
    have h4 : 1 / n < 1 := (div_lt_one hn_pos).mpr (by linarith)
    linarith
  have hLu_cml : (1 / 2 : ℝ) * Lu * (c - lam) ≤ (1 / n) * Lu := by
    have hm := mul_le_mul_of_nonneg_left hcml_le_2n
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hLu_nn)
    linarith [show (1 / 2 : ℝ) * Lu * (2 / n) = (1 / n) * Lu by ring]
  by_cases htkap : t - lam ≤ kap
  · rw [min_eq_left htkap] at htail
    have hden_pos : 0 < 1 + (1 / 2 : ℝ) * (t - lam) := by linarith
    have hA_ne : A ≠ 0 := ne_of_gt hA_pos
    have hid_q : (1 - Lu) * (1 + (1 / 2 : ℝ) * (t - lam)) - (1 - A * (t - c) ^ 2) =
        A * ((t - c) + (1 - Lu) / (4 * A)) ^ 2 +
        ((1 / 2 : ℝ) * (1 - Lu) * (c - lam) - (1 - Lu) ^ 2 / (16 * A) - Lu) := by
      field_simp [hA_ne]; ring
    have hinv_16A : (1 - Lu) ^ 2 / (16 * A) ≤ 3 * (n - 1) / (16 * n ^ 3) := by
      have h1Lu_sq : (1 - Lu) ^ 2 ≤ 1 := by
        have : 0 ≤ Lu * (2 - Lu) := mul_nonneg hLu_nn (by linarith)
        linarith [show 1 - (1 - Lu) ^ 2 = Lu * (2 - Lu) by ring]
      have h1 : (1 - Lu) ^ 2 / (16 * A) ≤ 1 / (16 * A) :=
        div_le_div_of_nonneg_right h1Lu_sq (by linarith)
      have h2 : 1 / (16 * A) = 3 * (n - 1) / (16 * n ^ 3) := by
        rw [hA_def]; field_simp [ne_of_gt hn_pos, ne_of_gt hn1_pos]
      rwa [h2] at h1
    have hsq : 0 ≤ A * ((t - c) + (1 - Lu) / (4 * A)) ^ 2 :=
      mul_nonneg (le_of_lt hA_pos) (sq_nonneg _)
    have hfac : 1 - A * (t - c) ^ 2 < (1 - Lu) * (1 + (1 / 2 : ℝ) * (t - lam)) := by
      linarith [show (1 / 2 : ℝ) * (1 - Lu) * (c - lam) =
        (1 / 2 : ℝ) * (c - lam) - (1 / 2 : ℝ) * Lu * (c - lam) by ring]
    have hmB := mul_lt_mul_of_pos_right hfac hB_pos
    have hcomb : M * (1 + (1 / 2 : ℝ) * (t - lam)) <
        ((1 - Lu) * B) * (1 + (1 / 2 : ℝ) * (t - lam)) := by
      linarith [show (1 - Lu) * (1 + (1 / 2 : ℝ) * (t - lam)) * B =
        ((1 - Lu) * B) * (1 + (1 / 2 : ℝ) * (t - lam)) by ring]
    exact lt_of_mul_lt_mul_right hcomb (le_of_lt hden_pos)
  · have hkap_lt : kap < t - lam := lt_of_not_ge htkap
    rw [min_eq_right (le_of_lt hkap_lt)] at htail
    have hden_pos : 0 < 1 + (1 / 2 : ℝ) * kap := by linarith
    have henv_B : (1 - A * (t - c) ^ 2) * B ≤ B := by
      have hnn : 0 ≤ A * (t - c) ^ 2 * B :=
        mul_nonneg (mul_nonneg (le_of_lt hA_pos) (sq_nonneg _)) (le_of_lt hB_pos)
      linarith [show (1 - A * (t - c) ^ 2) * B = B - A * (t - c) ^ 2 * B by ring]
    have hkap_ge_cml : c - lam ≤ kap := by
      rw [hkap_def]
      have h1 : (1 - lam) * (1 / 2 : ℝ) / 4 ≤ (1 - lam) * lam / 4 := by
        have := mul_le_mul_of_nonneg_left hlam_half (show 0 ≤ 1 - lam by linarith)
        linarith
      refine le_trans ?_ h1
      rw [hcml_eq, hlam_def]
      have h2 : (1 - (1 - (b + 1) / q)) * (1 / 2 : ℝ) / 4 = (b + 1) / (8 * q) := by ring
      rw [h2, div_le_div_iff₀ (mul_pos hn_pos hq_pos) (mul_pos (by norm_num) hq_pos)]
      have hsub : (2 * n + b - 1 - s) * 8 ≤ (b + 1) * n := by
        have h48n : 48 * n ≤ b * n := mul_le_mul_of_nonneg_right hb48 (le_of_lt hn_pos)
        linarith [show (b + 1) * n = b * n + n by ring]
      have hm := mul_le_mul_of_nonneg_right hsub (le_of_lt hq_pos)
      linarith [show (2 * n + b - 1 - s) * 8 * q = (2 * n + b - 1 - s) * (8 * q) by ring,
        show (b + 1) * n * q = (b + 1) * (n * q) by ring]
    have hLu_kap : (1 / 2 : ℝ) * (1 - Lu) * (c - lam) ≤ (1 / 2 : ℝ) * (1 - Lu) * kap :=
      mul_le_mul_of_nonneg_left hkap_ge_cml (by linarith)
    have hkap_gt : 1 < (1 - Lu) * (1 + (1 / 2 : ℝ) * kap) := by
      linarith [show (1 - Lu) * (1 + (1 / 2 : ℝ) * kap) - 1 =
        (1 / 2 : ℝ) * (1 - Lu) * kap - Lu by ring,
        show (1 / 2 : ℝ) * (1 - Lu) * (c - lam) =
          (1 / 2 : ℝ) * (c - lam) - (1 / 2 : ℝ) * Lu * (c - lam) by ring]
    have hm1 := mul_lt_mul_of_pos_right hkap_gt hB_pos
    have hcomb : M * (1 + (1 / 2 : ℝ) * kap) < ((1 - Lu) * B) * (1 + (1 / 2 : ℝ) * kap) := by
      have hle_B : M * (1 + (1 / 2 : ℝ) * kap) ≤ B := htail.trans henv_B
      linarith [show 1 * B = B by ring,
        show (1 - Lu) * (1 + (1 / 2 : ℝ) * kap) * B =
          ((1 - Lu) * B) * (1 + (1 / 2 : ℝ) * kap) by ring]
    exact lt_of_mul_lt_mul_right hcomb (le_of_lt hden_pos)

private lemma profile_size_le_blackburnBound_of_gt_b {q n b : ℕ}
    (hn98 : 98 ≤ n) (hb48 : 48 ≤ b) (h2b2 : 2 * b + 2 ≤ n) (hb2_16n : 16 * n ≤ b ^ 2)
    (hq_lo : (b - 1) * (n - 1) ≤ q) (hs8 : (q - (b - 1) * (n - 1)) + 8 ≤ n)
    (hs2_le : (q - (b - 1) * (n - 1)) ^ 2 ≤ 2 * b * n)
    (F : FeasibleProfile q n) (hrl : F.r 1 ≤ F.l 1) (hr_gt : b + 1 ≤ F.r 1) :
    F.size ≤ blackburnBound n q := by
  by_cases hpos : F.size = 0
  · rw [hpos]; exact Nat.zero_le _
  · have hFpos : 0 < F.size := Nat.pos_of_ne_zero hpos
    have hsum1 := F.level1_sum
    have hq2 : 2 ≤ q := by omega
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    let lam : ℝ := ((q - b - 1 : ℕ) : ℝ) / (q : ℝ)
    have hlam_eq : lam = 1 - ((b : ℝ) + 1) / (q : ℝ) := by
      dsimp only [lam]
      have hb1_q : b + 1 ≤ q := by omega
      have hsub : q - b - 1 = q - (b + 1) := by omega
      rw [hsub, Nat.cast_sub hb1_q, Nat.cast_add, Nat.cast_one, sub_div, div_self (ne_of_gt hq_pos)]
    have hlam_ge_chalf : ((n : ℝ) - 1) / (n : ℝ) - 1 / (2 * (n : ℝ)) ≤ lam := by
      rw [hlam_eq, show ((n : ℝ) - 1) / (n : ℝ) - 1 / (2 * (n : ℝ)) = 1 - 3 / (2 * (n : ℝ)) by
        field_simp [ne_of_gt hn_pos]; ring]
      suffices hdiv : ((b : ℝ) + 1) / (q : ℝ) ≤ 3 / (2 * (n : ℝ)) by linarith
      rw [div_le_div_iff₀ hq_pos (mul_pos zero_lt_two hn_pos)]
      have hq_lb : ((b : ℝ) - 1) * ((n : ℝ) - 1) ≤ (q : ℝ) := by
        have hR : (((b - 1) * (n - 1) : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_lo
        rw [Nat.cast_mul, Nat.cast_sub (show 1 ≤ b by omega),
          Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one] at hR
        exact hR
      have hb48R : (48 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb48
      have hn98R : (98 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn98
      nlinarith
    have hlam_lt1 : lam < 1 := by
      rw [hlam_eq]
      have : 0 < ((b : ℝ) + 1) / (q : ℝ) := div_pos (by positivity) hq_pos
      linarith
    have hl_mod : lBar F 1 ≤ lam := by
      unfold lBar; simp only [pow_one]; dsimp only [lam]
      apply div_le_div_of_nonneg_right _ (le_of_lt hq_pos)
      exact_mod_cast (show F.l 1 ≤ q - b - 1 by omega)
    have hr_mod : rBar F 1 ≤ lam := by
      have hrl_bar : rBar F 1 ≤ lBar F 1 := by
        unfold rBar lBar; simp only [pow_one]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hrl) (le_of_lt hq_pos)
      exact hrl_bar.trans hl_mod
    obtain ⟨t, ht_pos, ht_lt1, hM_beta, hM_tail⟩ :=
      parameterized_overlap_free_bound hq2 (by omega) hlam_lt1 F hFpos hl_mod hr_mod
    let tMid : ℝ := ((q - b : ℕ) : ℝ) / (q : ℝ)
    have hbq : b ≤ q := by omega
    by_cases ht_mid : t ≤ tMid
    · -- Direct monotonicity up to `tMid = (q - b) / q ≤ (n - 1) / n`:
      have htMid_le_c : tMid ≤ ((n : ℝ) - 1) / (n : ℝ) := by
        dsimp only [tMid]
        rw [div_le_div_iff₀ hq_pos hn_pos, Nat.cast_sub hbq]
        have hq_lt_bn : q < b * n := by
          have : q < b * (n - 1) := by
            have : (b - 1) * (n - 1) + (n - 1) = b * (n - 1) := by
              obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
              simp only [Nat.add_sub_cancel]; ring
            omega
          exact lt_of_lt_of_le this (Nat.mul_le_mul_left b (by omega))
        have hqR : (q : ℝ) ≤ (b : ℝ) * (n : ℝ) := by exact_mod_cast (le_of_lt hq_lt_bn)
        linarith
      have hmono := beta_mono_left_ed (by omega) (le_of_lt ht_pos) ht_mid htMid_le_c
      have hM_le_mid : MBar F ≤ tMid ^ (n - 1) * (1 - tMid) := hM_beta.trans hmono
      have hqn_pos : 0 < (q : ℝ) ^ n := pow_pos hq_pos n
      have hm := mul_le_mul_of_nonneg_right hM_le_mid (le_of_lt hqn_pos)
      unfold MBar at hm
      rw [div_mul_cancel₀ _ (ne_of_gt hqn_pos)] at hm
      have hsplit_eq : tMid ^ (n - 1) * (1 - tMid) * (q : ℝ) ^ n =
          (((q - b) ^ (n - 1) * b : ℕ) : ℝ) := by
        dsimp only [tMid]
        have hqn_split : (q : ℝ) ^ n = (q : ℝ) ^ (n - 1) * (q : ℝ) := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
        rw [div_pow, one_sub_div (ne_of_gt hq_pos), hqn_split]
        have h1 : ((q - b : ℕ) : ℝ) ^ (n - 1) / (q : ℝ) ^ (n - 1) *
            (((q : ℝ) - ((q - b : ℕ) : ℝ)) / (q : ℝ)) * ((q : ℝ) ^ (n - 1) * (q : ℝ)) =
            ((q - b : ℕ) : ℝ) ^ (n - 1) * ((q : ℝ) - ((q - b : ℕ) : ℝ)) := by
          field_simp [ne_of_gt hq_pos]
        have hqb_sub : (q : ℝ) - ((q - b : ℕ) : ℝ) = (b : ℝ) := by
          rw [Nat.cast_sub hbq]; ring
        rw [h1, hqb_sub, Nat.cast_mul, Nat.cast_pow]
      rw [hsplit_eq] at hm
      have hnat_le : F.size ≤ (q - b) ^ (n - 1) * b := by exact_mod_cast hm
      refine hnat_le.trans ?_
      have hsub : q - (q - b) = b := by omega
      simpa [hsub] using le_blackburnBound n q (q - b) (by omega) (by omega)
    · -- For `t > tMid > lam`, compare against `(q - b + 1)^{n - 1} (b - 1)`:
      have ht_gt_mid : tMid < t := lt_of_not_ge ht_mid
      have hlam_lt_mid : lam < tMid := by
        dsimp only [lam, tMid]
        apply div_lt_div_of_pos_right _ hq_pos
        exact_mod_cast (show q - b - 1 < q - b by omega)
      have ht_ge_lam : lam ≤ t := le_of_lt (lt_trans hlam_lt_mid ht_gt_mid)
      have htail := hM_tail ht_ge_lam
      have hlam_pos : 0 < lam := by
        dsimp only [lam]
        exact div_pos (Nat.cast_pos.mpr (by omega)) hq_pos
      have hkap_pos : 0 < (1 - lam) * lam / 4 :=
        div_pos (mul_pos (by linarith) hlam_pos) (by norm_num)
      have hkap_le_div : (1 - lam) * lam / 4 ≤ ((1 - lam) * lam / 4) / t := by
        rw [le_div_iff₀ ht_pos]
        exact le_trans (mul_le_mul_of_nonneg_left (le_of_lt ht_lt1) (le_of_lt hkap_pos))
          (by linarith)
      have hmin_ge : min (t - lam) ((1 - lam) * lam / 4) ≤
          min (t - lam) (((1 - lam) * lam / 4) / t) :=
        min_le_min_left (t - lam) hkap_le_div
      have henv := beta_quad_envelope_half (n := n) (by omega)
        (le_trans hlam_ge_chalf ht_ge_lam) (le_of_lt ht_lt1)
      have htail_env : MBar F * (1 + (1 / 2 : ℝ) * min (t - lam) ((1 - lam) * lam / 4)) ≤
          (1 - (n : ℝ) ^ 3 / (3 * ((n : ℝ) - 1)) * (t - ((n : ℝ) - 1) / (n : ℝ)) ^ 2) *
            betaPeak n := by
        refine le_trans ?_ (htail.trans henv)
        apply mul_le_mul_of_nonneg_left _ (by unfold MBar; positivity)
        linarith
      obtain ⟨sNat, hsNat_def⟩ : ∃ sNat, sNat = q - (b - 1) * (n - 1) := ⟨_, rfl⟩
      have hs_q_eq : (q : ℝ) = ((b : ℝ) - 1) * ((n : ℝ) - 1) + (sNat : ℝ) := by
        rw [hsNat_def, Nat.cast_sub hq_lo, Nat.cast_mul,
          Nat.cast_sub (show 1 ≤ b by omega), Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
        ring
      have hc_pos_bp : (0 : ℝ) < ((n : ℝ) - 1) / (n : ℝ) := by
        have : (98 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn98
        exact div_pos (by linarith) hn_pos
      have hbp_pos : 0 < betaPeak n := by unfold betaPeak; positivity
      have ht_ge' : 1 - ((b : ℝ) + 1) / (((b : ℝ) - 1) * ((n : ℝ) - 1) + (sNat : ℝ)) ≤ t := by
        rwa [← hs_q_eq, ← hlam_eq]
      have htail_env' : MBar F * (1 + (1 / 2 : ℝ) * min
          (t - (1 - ((b : ℝ) + 1) / (((b : ℝ) - 1) * ((n : ℝ) - 1) + (sNat : ℝ))))
          ((1 - (1 - ((b : ℝ) + 1) / (((b : ℝ) - 1) * ((n : ℝ) - 1) + (sNat : ℝ)))) *
            (1 - ((b : ℝ) + 1) / (((b : ℝ) - 1) * ((n : ℝ) - 1) + (sNat : ℝ))) / 4)) ≤
          (1 - (n : ℝ) ^ 3 / (3 * ((n : ℝ) - 1)) * (t - ((n : ℝ) - 1) / (n : ℝ)) ^ 2) *
            betaPeak n := by
        rwa [← hs_q_eq, ← hlam_eq]
      have hM_lt_target := case3_tail_lt_target
        (by exact_mod_cast hb48) (by exact_mod_cast h2b2) (by exact_mod_cast hb2_16n)
        (Nat.cast_nonneg sNat)
        (by rw [hsNat_def]; exact_mod_cast hs2_le)
        hbp_pos ht_ge' htail_env'
      rw [← hs_q_eq] at hM_lt_target
      have htarget := blackburn_target_ratio_lb hn98 hb48 hq_lo
      dsimp only at htarget
      rw [← hsNat_def] at htarget
      have hM_lt_split := lt_of_lt_of_le hM_lt_target htarget
      have hqn_pos : 0 < (q : ℝ) ^ n := pow_pos hq_pos n
      have hm := mul_lt_mul_of_pos_right hM_lt_split hqn_pos
      unfold MBar at hm
      rw [div_mul_cancel₀ _ (ne_of_gt hqn_pos)] at hm
      have hqb1_lt : q - b + 1 < q := by omega
      have hsplit_eq : (((q - b + 1 : ℕ) : ℝ) / (q : ℝ)) ^ (n - 1) *
          (1 - ((q - b + 1 : ℕ) : ℝ) / (q : ℝ)) * (q : ℝ) ^ n =
          (((q - b + 1) ^ (n - 1) * (b - 1) : ℕ) : ℝ) := by
        have hqn_split : (q : ℝ) ^ n = (q : ℝ) ^ (n - 1) * (q : ℝ) := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
        rw [div_pow, one_sub_div (ne_of_gt hq_pos), hqn_split]
        have h1 : ((q - b + 1 : ℕ) : ℝ) ^ (n - 1) / (q : ℝ) ^ (n - 1) *
            (((q : ℝ) - ((q - b + 1 : ℕ) : ℝ)) / (q : ℝ)) * ((q : ℝ) ^ (n - 1) * (q : ℝ)) =
            ((q - b + 1 : ℕ) : ℝ) ^ (n - 1) * ((q : ℝ) - ((q - b + 1 : ℕ) : ℝ)) := by
          field_simp [ne_of_gt hq_pos]
        have hq_sub : q - (q - b + 1) = b - 1 := by omega
        rw [h1, ← Nat.cast_sub (le_of_lt hqb1_lt), hq_sub, Nat.cast_mul, Nat.cast_pow]
      rw [hsplit_eq] at hm
      have hnat_lt : F.size < (q - b + 1) ^ (n - 1) * (b - 1) := by exact_mod_cast hm
      refine (le_of_lt hnat_lt).trans ?_
      have hq_sub : q - (q - b + 1) = b - 1 := by omega
      simpa [hq_sub] using le_blackburnBound n q (q - b + 1) (by omega) hqb1_lt

/-- **Extended Sub-Threshold Blackburn Plateaus (`q ≤ (b - 1)(n - 1) + ⌊√(2 b n)⌋ - (3 ⌊√(n ⌊√n⌋ + 1)⌋ + 6)`)**:
for every `n ≥ 6`, every `4 * Nat.sqrt n + 12 ≤ b ≤ n / 2 - 1`, and every alphabet size `q`
satisfying `(b - 1) * (n - 1) ≤ q` and
`q + 3 * Nat.sqrt (n * Nat.sqrt n + 1) + 6 ≤ (b - 1) * (n - 1) + Nat.sqrt (2 * b * n)`,
we have `q < blackburnThreshold n` and yet Blackburn's construction is optimal
(`maxNonOverlappingCard q n = blackburnBound n q`). -/
theorem maxNonOverlappingCard_eq_blackburnBound_of_sqrtPlateau {q n b : ℕ}
    (hn : 6 ≤ n) (hb_lo : 4 * Nat.sqrt n + 12 ≤ b) (hb_hi : b ≤ n / 2 - 1)
    (hq_lo : (b - 1) * (n - 1) ≤ q)
    (hq_hi : q + 3 * Nat.sqrt (n * Nat.sqrt n + 1) + 6 ≤
      (b - 1) * (n - 1) + Nat.sqrt (2 * b * n)) :
    q < blackburnThreshold n ∧ maxNonOverlappingCard q n = blackburnBound n q := by
  obtain ⟨_hsn9, hn98, hb48, h2b2, hb2_16n, _hq_lt_bn1, hq_lt_q0, hs8, hs2_le, hU64, hbU36⟩ :=
    sqrtPlateau_domain_estimates hn hb_lo hb_hi hq_lo hq_hi
  refine ⟨hq_lt_q0, ?_⟩
  have hq2 : 2 ≤ q := by
    have : 47 * 97 ≤ q := le_trans (Nat.mul_le_mul (by omega) (by omega)) hq_lo
    omega
  refine le_antisymm ?_ (blackburnBound_le_maxNonOverlappingCard (by omega))
  apply maxNonOverlappingCard_le_of_profile_bound hq2 (by omega)
  intro F hrl
  by_cases hr_lt : F.r 1 ≤ b - 1
  · -- Case 1: `F.r 1 ≤ b - 1` implies skewed `(n - 2) * F.r 1 ≤ F.l 1`
    apply profile_size_le_blackburnBound_of_skewed (by omega) F
    have hsum1 := F.level1_sum
    have h1 : F.r 1 * (n - 1) ≤ (b - 1) * (n - 1) := Nat.mul_le_mul_right (n - 1) hr_lt
    have h2 : F.r 1 * (n - 1) = (n - 2) * F.r 1 + F.r 1 := by
      conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, Nat.mul_add, Nat.mul_one, Nat.mul_comm]
    omega
  · by_cases hr_eq : F.r 1 = b
    · -- Case 2: `F.r 1 = b`
      exact profile_size_le_blackburnBound_of_eq_b hn98 hb48 h2b2 hq_lo hs8 hs2_le hU64 hbU36
        F hr_eq
    · -- Case 3: `b + 1 ≤ F.r 1 ≤ F.l 1`
      exact profile_size_le_blackburnBound_of_gt_b hn98 hb48 h2b2 hb2_16n hq_lo hs8 hs2_le
        F hrl (by omega)


/-! ### 4. Pure-`ℕ` Fubini Summation, Explicit `n^2 / 6` Bounds, and Exact `1 / 6` Limit -/

private lemma six_mul_sum_Icc_sq (m : ℕ) :
    6 * ∑ t ∈ Finset.Icc 1 m, t ^ 2 = m * (m + 1) * (2 * m + 1) := by
  induction' m with k ih
  · simp
  · have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnotmem, Nat.mul_add, ih]
    ring

private lemma sum_sqrt_eq_sum_filter_card {n : ℕ} (hn : 7 ≤ n) :
    ∑ b ∈ Finset.Icc 1 (n / 2 - 1), Nat.sqrt (2 * b * n) =
    ∑ t ∈ Finset.Icc 1 (n - 2),
      ((Finset.Icc 1 (n / 2 - 1)).filter (fun b => t ^ 2 ≤ 2 * b * n)).card := by
  have hcard_sum : ∀ (S : Finset ℕ) (P : ℕ → Prop) [DecidablePred P],
      (S.filter P).card = ∑ x ∈ S, if P x then 1 else 0 := by
    intro S P _
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  have hsqrt_card : ∀ b ∈ Finset.Icc 1 (n / 2 - 1),
      Nat.sqrt (2 * b * n) =
        ((Finset.Icc 1 (n - 2)).filter (fun t => t ^ 2 ≤ 2 * b * n)).card := by
    intro b hb
    rcases Finset.mem_Icc.mp hb with ⟨_hb1, hb_hi⟩
    have hs_le : Nat.sqrt (2 * b * n) ≤ n - 2 := by
      calc
        Nat.sqrt (2 * b * n) ≤ Nat.sqrt (2 * (n / 2 - 1) * n) :=
          Nat.sqrt_le_sqrt (Nat.mul_le_mul_right n (Nat.mul_le_mul_left 2 hb_hi))
        _ = n - 2 := sqrt_two_pred_half_mul_eq hn
    have hset : (Finset.Icc 1 (n - 2)).filter (fun t => t ^ 2 ≤ 2 * b * n) =
        Finset.Icc 1 (Nat.sqrt (2 * b * n)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_Icc, sq, ← Nat.le_sqrt]
      omega
    rw [hset, Nat.card_Icc]
    omega
  calc
    ∑ b ∈ Finset.Icc 1 (n / 2 - 1), Nat.sqrt (2 * b * n)
      = ∑ b ∈ Finset.Icc 1 (n / 2 - 1),
          ∑ t ∈ Finset.Icc 1 (n - 2), if t ^ 2 ≤ 2 * b * n then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro b hb
          rw [hsqrt_card b hb, hcard_sum]
    _ = ∑ t ∈ Finset.Icc 1 (n - 2),
          ∑ b ∈ Finset.Icc 1 (n / 2 - 1), if t ^ 2 ≤ 2 * b * n then 1 else 0 :=
          Finset.sum_comm
    _ = ∑ t ∈ Finset.Icc 1 (n - 2),
          ((Finset.Icc 1 (n / 2 - 1)).filter (fun b => t ^ 2 ≤ 2 * b * n)).card := by
          apply Finset.sum_congr rfl
          intro t _
          rw [← hcard_sum]

private lemma two_mul_filter_card_add_sq_bounds {n t : ℕ} (hn : 7 ≤ n)
    (ht : t ∈ Finset.Icc 1 (n - 2)) :
    2 * n * (n / 2 - 1) ≤
      2 * n * ((Finset.Icc 1 (n / 2 - 1)).filter (fun b => t ^ 2 ≤ 2 * b * n)).card + t ^ 2 ∧
    2 * n * ((Finset.Icc 1 (n / 2 - 1)).filter (fun b => t ^ 2 ≤ 2 * b * n)).card + t ^ 2 ≤
      2 * n * (n / 2) := by
  rcases Finset.mem_Icc.mp ht with ⟨ht1, ht_hi⟩
  obtain ⟨H, hH_def⟩ : ∃ H, H = n / 2 - 1 := ⟨_, rfl⟩
  have hH2 : 2 ≤ H := by omega
  have ht_sq_le : t ^ 2 ≤ 2 * H * n := by
    have h1 : t ≤ Nat.sqrt (2 * (n / 2 - 1) * n) := by
      rw [sqrt_two_pred_half_mul_eq hn]; exact ht_hi
    rw [sq, hH_def]; exact Nat.le_sqrt.mp h1
  obtain ⟨q0, hq0_def⟩ : ∃ q0, q0 = (t ^ 2 + 2 * n - 1) / (2 * n) := ⟨_, rfl⟩
  obtain ⟨r0, hr0_def⟩ : ∃ r0, r0 = (t ^ 2 + 2 * n - 1) % (2 * n) := ⟨_, rfl⟩
  have hdiv : 2 * n * q0 + r0 = t ^ 2 + 2 * n - 1 := by
    rw [hq0_def, hr0_def]; exact Nat.div_add_mod (t ^ 2 + 2 * n - 1) (2 * n)
  have hmod : r0 < 2 * n := by
    rw [hr0_def]; exact Nat.mod_lt (t ^ 2 + 2 * n - 1) (by omega)
  have ht2_pos : 1 ≤ t ^ 2 := by nlinarith
  have hq0_lo : t ^ 2 ≤ 2 * n * q0 := by omega
  have hq0_hi : 2 * n * q0 ≤ t ^ 2 + 2 * n - 1 := by omega
  have hq0_ge1 : 1 ≤ q0 := by
    by_contra h
    have h0 : q0 = 0 := by omega
    rw [h0, Nat.mul_zero] at hq0_lo
    omega
  have hq0_leH : q0 ≤ H := by
    by_contra hgt
    have h1 : H + 1 ≤ q0 := by omega
    have h2 : 2 * n * (H + 1) ≤ 2 * n * q0 := Nat.mul_le_mul_left (2 * n) h1
    have h3 : 2 * H * n = 2 * n * H := by ring
    have h4 : 2 * n * (H + 1) = 2 * n * H + 2 * n := by ring
    omega
  have hset : (Finset.Icc 1 H).filter (fun b => t ^ 2 ≤ 2 * b * n) = Finset.Icc q0 H := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨_hb1, hbH⟩, htb⟩
      refine ⟨?_, hbH⟩
      by_contra hlt
      have hb1' : b + 1 ≤ q0 := by omega
      have hmul : 2 * n * (b + 1) ≤ 2 * n * q0 := Nat.mul_le_mul_left (2 * n) hb1'
      have hcomm : 2 * b * n = 2 * n * b := by ring
      have hstep : 2 * n * (b + 1) = 2 * n * b + 2 * n := by ring
      omega
    · rintro ⟨hbq0, hbH⟩
      refine ⟨⟨by omega, hbH⟩, ?_⟩
      calc
        t ^ 2 ≤ 2 * n * q0 := hq0_lo
        _ ≤ 2 * n * b := Nat.mul_le_mul_left (2 * n) hbq0
        _ = 2 * b * n := by ring
  rw [← hH_def, hset, Nat.card_Icc]
  have hc_eq : 2 * n * (H + 1 - q0) + 2 * n * q0 = 2 * n * (H + 1) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : q0 ≤ H + 1)]
  have hmulH : 2 * n * (H + 1) = 2 * n * H + 2 * n := by ring
  have hHp1 : 2 * n * (H + 1) = 2 * n * (n / 2) := by congr 1; omega
  omega

/-- Pure-`ℕ` Fubini bounds on `∑_{b = 1}^{⌊n / 2⌋ - 1} ⌊√(2 b n)⌋`: for every `n ≥ 6`,
`n ^ 2 ≤ 3 * (∑ b ∈ Finset.Icc 1 (n / 2 - 1), Nat.sqrt (2 * b * n)) + 6 * n` and
`3 * (∑ b ∈ Finset.Icc 1 (n / 2 - 1), Nat.sqrt (2 * b * n)) ≤ n ^ 2`. -/
theorem three_mul_sum_sqrt_bounds {n : ℕ} (hn : 6 ≤ n) :
    n ^ 2 ≤ 3 * (∑ b ∈ Finset.Icc 1 (n / 2 - 1), Nat.sqrt (2 * b * n)) + 6 * n ∧
    3 * (∑ b ∈ Finset.Icc 1 (n / 2 - 1), Nat.sqrt (2 * b * n)) ≤ n ^ 2 := by
  by_cases hn6 : n = 6
  · subst hn6
    have hset : Finset.Icc 1 (6 / 2 - 1) = ({1, 2} : Finset ℕ) := by decide
    have hs1 : Nat.sqrt (2 * 1 * 6) = 3 :=
      le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by norm_num)))
        (Nat.le_sqrt.mpr (by norm_num))
    have hs2 : Nat.sqrt (2 * 2 * 6) = 4 :=
      le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by norm_num)))
        (Nat.le_sqrt.mpr (by norm_num))
    rw [hset, Finset.sum_pair (by omega), hs1, hs2]
    omega
  · have hn7 : 7 ≤ n := by omega
    obtain ⟨S, hS_def⟩ : ∃ S, S = ∑ b ∈ Finset.Icc 1 (n / 2 - 1), Nat.sqrt (2 * b * n) :=
      ⟨_, rfl⟩
    rw [← hS_def]
    have hS_fub : S = ∑ t ∈ Finset.Icc 1 (n - 2),
        ((Finset.Icc 1 (n / 2 - 1)).filter (fun b => t ^ 2 ≤ 2 * b * n)).card := by
      rw [hS_def]; exact sum_sqrt_eq_sum_filter_card hn7
    have hsum_lo := Finset.sum_le_sum (s := Finset.Icc 1 (n - 2))
      (fun t ht => (two_mul_filter_card_add_sq_bounds hn7 ht).1)
    have hsum_hi := Finset.sum_le_sum (s := Finset.Icc 1 (n - 2))
      (fun t ht => (two_mul_filter_card_add_sq_bounds hn7 ht).2)
    have hmid : ∑ t ∈ Finset.Icc 1 (n - 2),
        (2 * n * ((Finset.Icc 1 (n / 2 - 1)).filter (fun b => t ^ 2 ≤ 2 * b * n)).card + t ^ 2) =
        2 * n * S + ∑ t ∈ Finset.Icc 1 (n - 2), t ^ 2 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hS_fub]
    have hconst_lo : ∑ _t ∈ Finset.Icc 1 (n - 2), 2 * n * (n / 2 - 1) =
        (n - 2) * (2 * n * (n / 2 - 1)) := by
      rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel]
    have hconst_hi : ∑ _t ∈ Finset.Icc 1 (n - 2), 2 * n * (n / 2) =
        (n - 2) * (2 * n * (n / 2)) := by
      rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel]
    rw [hconst_lo, hmid] at hsum_lo
    rw [hmid, hconst_hi] at hsum_hi
    have h6_lo := Nat.mul_le_mul_left 6 hsum_lo
    have h6_hi := Nat.mul_le_mul_left 6 hsum_hi
    rw [Nat.mul_add, six_mul_sum_Icc_sq (n - 2)] at h6_lo h6_hi
    obtain ⟨u, rfl⟩ : ∃ u, n = u + 7 := ⟨n - 7, by omega⟩
    simp only [show u + 7 - 2 = u + 5 by omega] at h6_lo h6_hi
    have hdiv_lo : u + 4 ≤ 2 * ((u + 7) / 2 - 1) := by omega
    have hdiv_hi : 2 * ((u + 7) / 2) ≤ u + 7 := by omega
    have hpoly_lo : 6 * ((u + 5) * ((u + 7) * (u + 4))) ≤
        6 * ((u + 5) * (2 * (u + 7) * ((u + 7) / 2 - 1))) := by
      have : (u + 7) * (u + 4) ≤ 2 * (u + 7) * ((u + 7) / 2 - 1) := by
        rw [show 2 * (u + 7) * ((u + 7) / 2 - 1) = (u + 7) * (2 * ((u + 7) / 2 - 1)) by ring]
        exact Nat.mul_le_mul_left (u + 7) hdiv_lo
      exact Nat.mul_le_mul_left 6 (Nat.mul_le_mul_left (u + 5) this)
    have hpoly_hi : 6 * ((u + 5) * (2 * (u + 7) * ((u + 7) / 2))) ≤
        6 * ((u + 5) * ((u + 7) * (u + 7))) := by
      have : 2 * (u + 7) * ((u + 7) / 2) ≤ (u + 7) * (u + 7) := by
        rw [show 2 * (u + 7) * ((u + 7) / 2) = (u + 7) * (2 * ((u + 7) / 2)) by ring]
        exact Nat.mul_le_mul_left (u + 7) hdiv_hi
      exact Nat.mul_le_mul_left 6 (Nat.mul_le_mul_left (u + 5) this)
    have hlo' := le_trans hpoly_lo h6_lo
    have hhi' := le_trans h6_hi hpoly_hi
    constructor
    · apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 4 * (u + 7))
      have hid : 4 * (u + 7) * (u + 7) ^ 2 + (u + 5) * (u + 5 + 1) * (2 * (u + 5) + 1) +
          (3 * (u + 7) ^ 2 + 23 * (u + 7) + 6) =
          6 * ((u + 5) * ((u + 7) * (u + 4))) + 4 * (u + 7) * (6 * (u + 7)) := by ring
      have hmulS : 4 * (u + 7) * (3 * S + 6 * (u + 7)) =
          6 * (2 * (u + 7) * S) + 4 * (u + 7) * (6 * (u + 7)) := by ring
      omega
    · apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 4 * (u + 7))
      have hid : 6 * ((u + 5) * ((u + 7) * (u + 7))) + (3 * u ^ 2 + 55 * u + 232) =
          4 * (u + 7) * (u + 7) ^ 2 + (u + 5) * (u + 5 + 1) * (2 * (u + 5) + 1) := by ring
      have hmulS : 4 * (u + 7) * (3 * S) = 6 * (2 * (u + 7) * S) := by ring
      omega

private lemma card_exceptionalAlphabets_sixth_lower_nat {n : ℕ} (hn : 6 ≤ n) :
    n ^ 2 ≤ 6 * (exceptionalAlphabets n).card + 30 * n * (Nat.sqrt n + 1) := by
  by_cases hn90 : n < 90
  · have hsn2 : 2 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
    nlinarith
  · have hn90' : 90 ≤ n := by omega
    obtain ⟨sn, hsn_def⟩ : ∃ sn, sn = Nat.sqrt n := ⟨_, rfl⟩
    rw [← hsn_def]
    have hsn9 : 9 ≤ sn := by rw [hsn_def]; exact Nat.le_sqrt.mpr (by omega)
    have hsn_sq : sn * sn ≤ n := by rw [hsn_def]; exact Nat.sqrt_le n
    have hsn_H : sn + 2 ≤ n / 2 - 1 := by
      have : 9 * sn ≤ sn * sn := Nat.mul_le_mul_right sn hsn9
      omega
    let band (b : ℕ) : Finset ℕ :=
      Finset.Icc ((b - 1) * (n - 1) + Nat.sqrt (2 * b * n) + 3 * sn) (b * (n - 1) - 1)
    let allBands : Finset ℕ := (Finset.Icc (sn + 2) (n / 2 - 1)).biUnion band
    have hsub : allBands ⊆ exceptionalAlphabets n := by
      intro q hq
      rcases Finset.mem_biUnion.mp hq with ⟨b, hb, hqb⟩
      rcases Finset.mem_Icc.mp hb with ⟨hb_lo, hb_hi⟩
      rcases Finset.mem_Icc.mp hqb with ⟨hq_lo, hq_hi⟩
      have hq2 : 2 ≤ q := by
        have : 10 * 89 ≤ (b - 1) * (n - 1) := Nat.mul_le_mul (by omega) (by omega)
        omega
      rw [mem_exceptionalAlphabets_iff (by omega) hq2]
      rw [hsn_def] at hb_lo hq_lo
      exact maxNonOverlappingCard_gt_blackburnBound_of_sqrtBand hn hb_lo hb_hi hq_lo hq_hi
    have hpw : Set.PairwiseDisjoint (↑(Finset.Icc (sn + 2) (n / 2 - 1))) band := by
      intro b1 hb1 b2 hb2 hne
      rw [Function.onFun, Finset.disjoint_left]
      intro q hq1 hq2
      rcases Finset.mem_Icc.mp hb1 with ⟨hb1_lo, _⟩
      rcases Finset.mem_Icc.mp hb2 with ⟨hb2_lo, _⟩
      rcases Finset.mem_Icc.mp hq1 with ⟨hlo1, hhi1⟩
      rcases Finset.mem_Icc.mp hq2 with ⟨hlo2, hhi2⟩
      by_cases hlt : b1 < b2
      · have hstep : b1 * (n - 1) ≤ (b2 - 1) * (n - 1) :=
          Nat.mul_le_mul_right (n - 1) (by omega)
        have hpos : 1 ≤ b1 * (n - 1) := Nat.mul_pos (by omega) (by omega)
        omega
      · have hlt2 : b2 < b1 := by omega
        have hstep : b2 * (n - 1) ≤ (b1 - 1) * (n - 1) :=
          Nat.mul_le_mul_right (n - 1) (by omega)
        have hpos : 1 ≤ b2 * (n - 1) := Nat.mul_pos (by omega) (by omega)
        omega
    have hcard_bands : ∑ b ∈ Finset.Icc (sn + 2) (n / 2 - 1), (band b).card ≤
        (exceptionalAlphabets n).card := by
      have hc := Finset.card_le_card hsub
      dsimp only [allBands] at hc
      rwa [Finset.card_biUnion hpw] at hc
    have hper_b : ∀ b ∈ Finset.Icc (sn + 2) (n / 2 - 1),
        n - 1 ≤ (band b).card + Nat.sqrt (2 * b * n) + 3 * sn := by
      intro b hb
      rcases Finset.mem_Icc.mp hb with ⟨hb_lo, _⟩
      dsimp only [band]
      rw [Nat.card_Icc]
      have hmul : b * (n - 1) = (b - 1) * (n - 1) + (n - 1) := by
        obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
        simp only [Nat.add_sub_cancel]; ring
      have hpos : 1 ≤ b * (n - 1) := Nat.mul_pos (by omega) (by omega)
      omega
    have hsum_b := Finset.sum_le_sum hper_b
    obtain ⟨K, hK_def⟩ : ∃ K, K = (Finset.Icc (sn + 2) (n / 2 - 1)).card := ⟨_, rfl⟩
    have hK_val : K = (n / 2 - 1) + 1 - (sn + 2) := by rw [hK_def, Nat.card_Icc]
    have hsum_lhs : ∑ _b ∈ Finset.Icc (sn + 2) (n / 2 - 1), (n - 1) = K * (n - 1) := by
      rw [Finset.sum_const, ← hK_def, smul_eq_mul]
    have hsum_rhs : ∑ b ∈ Finset.Icc (sn + 2) (n / 2 - 1),
        ((band b).card + Nat.sqrt (2 * b * n) + 3 * sn) =
        (∑ b ∈ Finset.Icc (sn + 2) (n / 2 - 1), (band b).card) +
        (∑ b ∈ Finset.Icc (sn + 2) (n / 2 - 1), Nat.sqrt (2 * b * n)) +
        K * (3 * sn) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, ← hK_def, smul_eq_mul]
    rw [hsum_lhs, hsum_rhs] at hsum_b
    have hsub_sum : ∑ b ∈ Finset.Icc (sn + 2) (n / 2 - 1), Nat.sqrt (2 * b * n) ≤
        ∑ b ∈ Finset.Icc 1 (n / 2 - 1), Nat.sqrt (2 * b * n) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun b hb => by simp only [Finset.mem_Icc] at hb ⊢; omega)
        (fun _ _ _ => Nat.zero_le _)
    have hS_hi := (three_mul_sum_sqrt_bounds hn).2
    have hKn : n * (n - 1) ≤ (2 * K + 2 * sn + 5) * (n - 1) :=
      Nat.mul_le_mul_right (n - 1) (by omega)
    have hKsn : 2 * (K * sn) ≤ n * sn := by
      simpa [Nat.mul_assoc] using Nat.mul_le_mul_right sn (by omega : 2 * K ≤ n)
    have hn2_split : n ^ 2 = n * (n - 1) + n := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; ring
    have hKn_exp : (2 * K + 2 * sn + 5) * (n - 1) ≤ 2 * (K * (n - 1)) + 2 * (n * sn) + 5 * n := by
      have h1 : (2 * K + 2 * sn + 5) * (n - 1) = 2 * (K * (n - 1)) + (2 * sn + 5) * (n - 1) := by
        ring
      have h2 : (2 * sn + 5) * (n - 1) ≤ (2 * sn + 5) * n := Nat.mul_le_mul_left _ (by omega)
      have h3 : (2 * sn + 5) * n = 2 * (n * sn) + 5 * n := by ring
      omega
    have hK3 : K * (3 * sn) = 3 * (K * sn) := by ring
    have hrhs_exp : 30 * n * (sn + 1) = 30 * (n * sn) + 30 * n := by ring
    omega

private lemma card_exceptionalAlphabets_sixth_upper_nat {n : ℕ} (hn : 6 ≤ n) :
    6 * (exceptionalAlphabets n).card ≤
      n ^ 2 + 54 * n * (Nat.sqrt (n * Nat.sqrt n + 1) + 1) := by
  have hexc_sub : exceptionalAlphabets n ⊆ Finset.Icc 2 (blackburnThreshold n - 1) :=
    Finset.filter_subset _ _
  have hq0_le : 2 * blackburnThreshold n ≤ n ^ 2 := by
    rw [← pred_half_mul_pred_eq_blackburnThreshold hn]
    have h1 : 2 * (n / 2 - 1) ≤ n - 2 := by omega
    calc
      2 * ((n / 2 - 1) * (n - 1)) = (2 * (n / 2 - 1)) * (n - 1) := by ring
      _ ≤ (n - 2) * (n - 1) := Nat.mul_le_mul_right (n - 1) h1
      _ ≤ n * n := Nat.mul_le_mul (by omega) (by omega)
      _ = n ^ 2 := by ring
  by_cases hn201 : n < 201
  · have hcard_q0 : (exceptionalAlphabets n).card ≤ blackburnThreshold n := by
      have hc := Finset.card_le_card hexc_sub
      rw [Nat.card_Icc] at hc
      omega
    by_cases hn108 : n ≤ 108
    · have hsn2 : 2 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
      have hsn3 : 3 ≤ Nat.sqrt (n * Nat.sqrt n + 1) := Nat.le_sqrt.mpr (by nlinarith)
      nlinarith
    · have hsn10 : 10 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
      have hsn3 : 33 ≤ Nat.sqrt (n * Nat.sqrt n + 1) := Nat.le_sqrt.mpr (by nlinarith)
      nlinarith
  · have hn201' : 201 ≤ n := by omega
    obtain ⟨sn, hsn_def⟩ : ∃ sn, sn = Nat.sqrt n := ⟨_, rfl⟩
    obtain ⟨sn3, hsn3_def⟩ : ∃ sn3, sn3 = Nat.sqrt (n * sn + 1) := ⟨_, rfl⟩
    rw [← hsn_def, ← hsn3_def]
    have hsn14 : 14 ≤ sn := by rw [hsn_def]; exact Nat.le_sqrt.mpr (by omega)
    have hsn_sq : sn * sn ≤ n := by rw [hsn_def]; exact Nat.sqrt_le n
    have hsn_le_sn3 : sn ≤ sn3 := by rw [hsn3_def]; apply Nat.le_sqrt.mpr; nlinarith
    have hB0_H : 4 * sn + 12 ≤ n / 2 - 1 := by
      have : 14 * sn ≤ sn * sn := Nat.mul_le_mul_right sn hsn14
      omega
    obtain ⟨buf, hbuf_def⟩ : ∃ buf, buf = 3 * sn3 + 6 := ⟨_, rfl⟩
    let plat (b : ℕ) : Finset ℕ :=
      if buf ≤ Nat.sqrt (2 * b * n) then
        Finset.Icc ((b - 1) * (n - 1)) ((b - 1) * (n - 1) + Nat.sqrt (2 * b * n) - buf)
      else ∅
    let allPlats : Finset ℕ := (Finset.Icc (4 * sn + 12) (n / 2 - 1)).biUnion plat
    have hplat_mem : ∀ b ∈ Finset.Icc (4 * sn + 12) (n / 2 - 1), ∀ q ∈ plat b,
        q < blackburnThreshold n ∧ maxNonOverlappingCard q n = blackburnBound n q ∧ 2 ≤ q := by
      intro b hb q hqb
      rcases Finset.mem_Icc.mp hb with ⟨hb_lo, hb_hi⟩
      dsimp only [plat] at hqb
      split_ifs at hqb with hbuf
      · rcases Finset.mem_Icc.mp hqb with ⟨hq_lo, hq_hi⟩
        have hq2 : 2 ≤ q := by
          have : 67 * 200 ≤ (b - 1) * (n - 1) := Nat.mul_le_mul (by omega) (by omega)
          omega
        have hq_hi' : q + 3 * Nat.sqrt (n * Nat.sqrt n + 1) + 6 ≤
            (b - 1) * (n - 1) + Nat.sqrt (2 * b * n) := by
          rw [← hsn_def, ← hsn3_def]
          omega
        rw [hsn_def] at hb_lo
        have hres := maxNonOverlappingCard_eq_blackburnBound_of_sqrtPlateau hn hb_lo hb_hi
          hq_lo hq_hi'
        exact ⟨hres.1, hres.2, hq2⟩
      · simp at hqb
    have hplat_sub : allPlats ⊆ Finset.Icc 2 (blackburnThreshold n - 1) := by
      intro q hq
      rcases Finset.mem_biUnion.mp hq with ⟨b, hb, hqb⟩
      obtain ⟨h1, _, h3⟩ := hplat_mem b hb q hqb
      exact Finset.mem_Icc.mpr ⟨h3, by omega⟩
    have hdisj_ep : Disjoint (exceptionalAlphabets n) allPlats := by
      rw [Finset.disjoint_left]
      intro q hqe hqp
      rcases Finset.mem_biUnion.mp hqp with ⟨b, hb, hqb⟩
      have heq := (hplat_mem b hb q hqb).2.1
      have hgt := (Finset.mem_filter.mp hqe).2
      rw [heq] at hgt
      exact lt_irrefl _ hgt
    have hplat_range : ∀ b ∈ Finset.Icc (4 * sn + 12) (n / 2 - 1), ∀ q ∈ plat b,
        (b - 1) * (n - 1) ≤ q ∧ q < b * (n - 1) := by
      intro b hb q hqb
      rcases Finset.mem_Icc.mp hb with ⟨hb_lo, hb_hi⟩
      dsimp only [plat] at hqb
      split_ifs at hqb with hbuf
      · rcases Finset.mem_Icc.mp hqb with ⟨hq_lo, hq_hi⟩
        have hs_le : Nat.sqrt (2 * b * n) ≤ n - 2 := by
          calc
            Nat.sqrt (2 * b * n) ≤ Nat.sqrt (2 * (n / 2 - 1) * n) :=
              Nat.sqrt_le_sqrt (Nat.mul_le_mul_right n (Nat.mul_le_mul_left 2 hb_hi))
            _ = n - 2 := sqrt_two_pred_half_mul_eq (by omega)
        have hmul : b * (n - 1) = (b - 1) * (n - 1) + (n - 1) := by
          obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
          simp only [Nat.add_sub_cancel]; ring
        exact ⟨hq_lo, by omega⟩
      · simp at hqb
    have hpw_plat : Set.PairwiseDisjoint (↑(Finset.Icc (4 * sn + 12) (n / 2 - 1))) plat := by
      intro b1 hb1 b2 hb2 hne
      rw [Function.onFun, Finset.disjoint_left]
      intro q hq1 hq2
      obtain ⟨hlo1, hhi1⟩ := hplat_range b1 hb1 q hq1
      obtain ⟨hlo2, hhi2⟩ := hplat_range b2 hb2 q hq2
      by_cases hlt : b1 < b2
      · have hstep : b1 * (n - 1) ≤ (b2 - 1) * (n - 1) :=
          Nat.mul_le_mul_right (n - 1) (by omega)
        omega
      · have hlt2 : b2 < b1 := by omega
        have hstep : b2 * (n - 1) ≤ (b1 - 1) * (n - 1) :=
          Nat.mul_le_mul_right (n - 1) (by omega)
        omega
    have hsum_card : (exceptionalAlphabets n).card + allPlats.card ≤ blackburnThreshold n := by
      have hc := Finset.card_le_card (Finset.union_subset hexc_sub hplat_sub)
      rw [Finset.card_union_of_disjoint hdisj_ep, Nat.card_Icc] at hc
      omega
    obtain ⟨S, hS_def⟩ : ∃ S, S = ∑ b ∈ Finset.Icc 1 (n / 2 - 1), Nat.sqrt (2 * b * n) :=
      ⟨_, rfl⟩
    have hS_lo : n ^ 2 ≤ 3 * S + 6 * n := by
      rw [hS_def]; exact (three_mul_sum_sqrt_bounds hn).1
    have hS_up : S ≤ (4 * sn + 11) * n + allPlats.card + (n / 2 - 1) * buf := by
      have hunion : Finset.Icc 1 (n / 2 - 1) =
          Finset.Icc 1 (4 * sn + 11) ∪ Finset.Icc (4 * sn + 12) (n / 2 - 1) := by
        ext b; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 (4 * sn + 11))
          (Finset.Icc (4 * sn + 12) (n / 2 - 1)) := by
        rw [Finset.disjoint_left]; intro b h1 h2
        simp only [Finset.mem_Icc] at h1 h2; omega
      have hhead : ∑ b ∈ Finset.Icc 1 (4 * sn + 11), Nat.sqrt (2 * b * n) ≤
          (4 * sn + 11) * n := by
        calc
          ∑ b ∈ Finset.Icc 1 (4 * sn + 11), Nat.sqrt (2 * b * n)
            ≤ ∑ _b ∈ Finset.Icc 1 (4 * sn + 11), n := by
                apply Finset.sum_le_sum
                intro b hb
                rcases Finset.mem_Icc.mp hb with ⟨_, hb_hi⟩
                calc
                  Nat.sqrt (2 * b * n) ≤ Nat.sqrt (2 * (n / 2 - 1) * n) :=
                    Nat.sqrt_le_sqrt (Nat.mul_le_mul_right n
                      (Nat.mul_le_mul_left 2 (by omega)))
                  _ = n - 2 := sqrt_two_pred_half_mul_eq (by omega)
                  _ ≤ n := by omega
          _ = (4 * sn + 11) * n := by
                rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel]
      have htail : ∑ b ∈ Finset.Icc (4 * sn + 12) (n / 2 - 1), Nat.sqrt (2 * b * n) ≤
          allPlats.card + (n / 2 - 1) * buf := by
        have hper_b : ∀ b ∈ Finset.Icc (4 * sn + 12) (n / 2 - 1),
            Nat.sqrt (2 * b * n) ≤ (plat b).card + buf := by
          intro b _
          dsimp only [plat]
          split_ifs with hbuf
          · rw [Nat.card_Icc]; omega
          · omega
        calc
          ∑ b ∈ Finset.Icc (4 * sn + 12) (n / 2 - 1), Nat.sqrt (2 * b * n)
            ≤ ∑ b ∈ Finset.Icc (4 * sn + 12) (n / 2 - 1), ((plat b).card + buf) :=
                Finset.sum_le_sum hper_b
          _ = allPlats.card + (Finset.Icc (4 * sn + 12) (n / 2 - 1)).card * buf := by
                rw [Finset.sum_add_distrib, ← Finset.card_biUnion hpw_plat,
                  Finset.sum_const, smul_eq_mul]
          _ ≤ allPlats.card + (n / 2 - 1) * buf := by
                rw [Nat.card_Icc]
                exact Nat.add_le_add_left (Nat.mul_le_mul_right buf (by omega)) _
      rw [hS_def, hunion, Finset.sum_union hdisj]
      omega
    have hbuf_up : 2 * ((n / 2 - 1) * buf) ≤ n * buf := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right buf (by omega)
    have hnbuf : n * buf = 3 * (n * sn3) + 6 * n := by rw [hbuf_def]; ring
    have hhead_exp : (4 * sn + 11) * n = 4 * (n * sn) + 11 * n := by ring
    have hnsn : n * sn ≤ n * sn3 := Nat.mul_le_mul_left n hsn_le_sn3
    have hnsn3_14 : 14 * n ≤ n * sn3 := by
      rw [Nat.mul_comm 14 n]
      exact Nat.mul_le_mul_left n (le_trans hsn14 hsn_le_sn3)
    have hrhs_exp : 54 * n * (sn3 + 1) = 54 * (n * sn3) + 54 * n := by ring
    omega

/-- **Explicit Non-Asymptotic Two-Sided `n^2 / 6` Bounds on `|ℰ_n|`**:
for every block length `n ≥ 6`, the number of sub-threshold exceptional alphabets
`|ℰ_n| = (exceptionalAlphabets n).card` satisfies
`n^2 / 6 - 5 n (⌊√n⌋ + 1) ≤ |ℰ_n| ≤ n^2 / 6 + 9 n (⌊√(n ⌊√n⌋ + 1)⌋ + 1)`. -/
theorem card_exceptionalAlphabets_sixth_bounds {n : ℕ} (hn : 6 ≤ n) :
    (n : ℝ) ^ 2 / 6 - 5 * (n : ℝ) * ((Nat.sqrt n : ℝ) + 1) ≤
      ((exceptionalAlphabets n).card : ℝ) ∧
    ((exceptionalAlphabets n).card : ℝ) ≤
      (n : ℝ) ^ 2 / 6 +
        9 * (n : ℝ) * ((Nat.sqrt (n * Nat.sqrt n + 1) : ℝ) + 1) := by
  constructor
  · have hlo : ((n ^ 2 : ℕ) : ℝ) ≤
        ((6 * (exceptionalAlphabets n).card + 30 * n * (Nat.sqrt n + 1) : ℕ) : ℝ) := by
      exact_mod_cast card_exceptionalAlphabets_sixth_lower_nat hn
    push_cast at hlo
    linarith
  · have hhi : ((6 * (exceptionalAlphabets n).card : ℕ) : ℝ) ≤
        ((n ^ 2 + 54 * n * (Nat.sqrt (n * Nat.sqrt n + 1) + 1) : ℕ) : ℝ) := by
      exact_mod_cast card_exceptionalAlphabets_sixth_upper_nat hn
    push_cast at hhi
    linarith

private lemma error_ratio_lt_of_large {n : ℕ} {ε : ℝ} (hn : 6 ≤ n) (hε : 0 < ε)
    (hN : 500000 / ε ^ 4 < (n : ℝ)) :
    9 * ((Nat.sqrt (n * Nat.sqrt n + 1) : ℝ) + 1) / (n : ℝ) < ε := by
  obtain ⟨sn, hsn_def⟩ : ∃ sn, sn = Nat.sqrt n := ⟨_, rfl⟩
  obtain ⟨sn3, hsn3_def⟩ : ∃ sn3, sn3 = Nat.sqrt (n * sn + 1) := ⟨_, rfl⟩
  rw [← hsn_def, ← hsn3_def]
  have hsn1 : 1 ≤ sn := by rw [hsn_def]; exact Nat.le_sqrt.mpr (by omega)
  have hsn_sq : sn ^ 2 ≤ n := by rw [hsn_def, sq]; exact Nat.sqrt_le n
  have hsn3_ge1 : 1 ≤ sn3 := by rw [hsn3_def]; exact Nat.le_sqrt.mpr (by nlinarith)
  have hsn3_sq : sn3 ^ 2 ≤ 2 * n * sn := by
    have h1 : sn3 ^ 2 ≤ n * sn + 1 := by rw [hsn3_def, sq]; exact Nat.sqrt_le (n * sn + 1)
    nlinarith
  have hstep2 : (sn3 + 1) ^ 2 ≤ 8 * n * sn := by
    calc
      (sn3 + 1) ^ 2 ≤ (2 * sn3) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 4 * sn3 ^ 2 := by ring
      _ ≤ 4 * (2 * n * sn) := Nat.mul_le_mul_left 4 hsn3_sq
      _ = 8 * n * sn := by ring
  have hstep4 : (9 * (sn3 + 1)) ^ 4 ≤ 500000 * n ^ 3 := by
    calc
      (9 * (sn3 + 1)) ^ 4 = 6561 * ((sn3 + 1) ^ 2) ^ 2 := by ring
      _ ≤ 6561 * (8 * n * sn) ^ 2 :=
          Nat.mul_le_mul_left 6561 (Nat.pow_le_pow_left hstep2 2)
      _ = 419904 * n ^ 2 * sn ^ 2 := by ring
      _ ≤ 419904 * n ^ 2 * n := Nat.mul_le_mul_left (419904 * n ^ 2) hsn_sq
      _ = 419904 * n ^ 3 := by ring
      _ ≤ 500000 * n ^ 3 := Nat.mul_le_mul_right (n ^ 3) (by omega)
  have hstep4R : (9 * ((sn3 : ℝ) + 1)) ^ 4 ≤ 500000 * (n : ℝ) ^ 3 := by
    have hc : (((9 * (sn3 + 1)) ^ 4 : ℕ) : ℝ) ≤ ((500000 * n ^ 3 : ℕ) : ℝ) := by
      exact_mod_cast hstep4
    push_cast at hc
    exact hc
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h500 : 500000 < (n : ℝ) * ε ^ 4 := (div_lt_iff₀ (pow_pos hε 4)).mp hN
  have hmul_n3 : 500000 * (n : ℝ) ^ 3 < ((n : ℝ) * ε) ^ 4 := by
    have hm := mul_lt_mul_of_pos_right h500 (pow_pos hn_pos 3)
    linarith [show (n : ℝ) * ε ^ 4 * (n : ℝ) ^ 3 = ((n : ℝ) * ε) ^ 4 by ring]
  have hpow_lt : (9 * ((sn3 : ℝ) + 1)) ^ 4 < ((n : ℝ) * ε) ^ 4 :=
    lt_of_le_of_lt hstep4R hmul_n3
  have hlt : 9 * ((sn3 : ℝ) + 1) < (n : ℝ) * ε := by
    by_contra hge
    have hle : (n : ℝ) * ε ≤ 9 * ((sn3 : ℝ) + 1) := le_of_not_gt hge
    have hp : ((n : ℝ) * ε) ^ 4 ≤ (9 * ((sn3 : ℝ) + 1)) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hle 4
    linarith
  exact (div_lt_iff₀ hn_pos).mpr (by linarith)

/-- **Exact Asymptotic Density of Exceptional Alphabets (`lim_{n → ∞} |ℰ_n| / n^2 = 1 / 6`)**:
settling `CheeExceptionalAlphabetDensityQuestion` (Chee Open Problem 2, `arXiv:2611.28776`),
the quadratic density `|ℰ_n| / n^2` of sub-threshold exceptional alphabets where
`S_n(q) > B_n(q)` converges to `1 / 6` as `n → ∞`. -/
theorem tendsto_exceptionalAlphabets_density :
    Filter.Tendsto
      (fun n : ℕ => ((exceptionalAlphabets n).card : ℝ) / (n : ℝ) ^ 2)
      Filter.atTop (nhds ((1 : ℝ) / 6)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    rw [Filter.eventually_atTop]
    have hε : 0 < (1 : ℝ) / 6 - a := by linarith
    obtain ⟨M, hM⟩ := exists_nat_gt (500000 / ((1 : ℝ) / 6 - a) ^ 4)
    refine ⟨max 6 M, fun n hn => ?_⟩
    have hn6 : 6 ≤ n := le_trans (le_max_left 6 M) hn
    have hnM : M ≤ n := le_trans (le_max_right 6 M) hn
    have hN : 500000 / ((1 : ℝ) / 6 - a) ^ 4 < (n : ℝ) :=
      lt_of_lt_of_le hM (by exact_mod_cast hnM)
    have herr := error_ratio_lt_of_large hn6 hε hN
    have hlo := (card_exceptionalAlphabets_sixth_bounds hn6).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hsn_le : (Nat.sqrt n : ℝ) ≤ (Nat.sqrt (n * Nat.sqrt n + 1) : ℝ) := by
      exact_mod_cast (show Nat.sqrt n ≤ Nat.sqrt (n * Nat.sqrt n + 1) by
        apply Nat.le_sqrt.mpr
        have h1 : 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
        have h2 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
        nlinarith)
    have hdiv := div_le_div_of_nonneg_right hlo (sq_nonneg (n : ℝ))
    have hcancel : ∀ x : ℝ, x / (n : ℝ) * (n : ℝ) ^ 2 = x * (n : ℝ) := fun x => by
      rw [sq, ← mul_assoc, div_mul_cancel₀ _ (ne_of_gt hn_pos)]
    have hsimp : ((n : ℝ) ^ 2 / 6 - 5 * (n : ℝ) * ((Nat.sqrt n : ℝ) + 1)) / (n : ℝ) ^ 2 =
        (1 : ℝ) / 6 - 5 * ((Nat.sqrt n : ℝ) + 1) / (n : ℝ) := by
      rw [div_eq_iff (ne_of_gt (sq_pos_of_pos hn_pos)), sub_mul, hcancel]
      ring
    rw [hsimp] at hdiv
    have h59 : 5 * ((Nat.sqrt n : ℝ) + 1) / (n : ℝ) ≤
        9 * ((Nat.sqrt (n * Nat.sqrt n + 1) : ℝ) + 1) / (n : ℝ) := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hn_pos)
      linarith [show (0 : ℝ) ≤ (Nat.sqrt n : ℝ) by positivity]
    linarith
  · intro a ha
    rw [Filter.eventually_atTop]
    have hε : 0 < a - (1 : ℝ) / 6 := by linarith
    obtain ⟨M, hM⟩ := exists_nat_gt (500000 / (a - (1 : ℝ) / 6) ^ 4)
    refine ⟨max 6 M, fun n hn => ?_⟩
    have hn6 : 6 ≤ n := le_trans (le_max_left 6 M) hn
    have hnM : M ≤ n := le_trans (le_max_right 6 M) hn
    have hN : 500000 / (a - (1 : ℝ) / 6) ^ 4 < (n : ℝ) :=
      lt_of_lt_of_le hM (by exact_mod_cast hnM)
    have herr := error_ratio_lt_of_large hn6 hε hN
    have hhi := (card_exceptionalAlphabets_sixth_bounds hn6).2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hdiv := div_le_div_of_nonneg_right hhi (sq_nonneg (n : ℝ))
    have hcancel : ∀ x : ℝ, x / (n : ℝ) * (n : ℝ) ^ 2 = x * (n : ℝ) := fun x => by
      rw [sq, ← mul_assoc, div_mul_cancel₀ _ (ne_of_gt hn_pos)]
    have hsimp : ((n : ℝ) ^ 2 / 6 + 9 * (n : ℝ) *
        ((Nat.sqrt (n * Nat.sqrt n + 1) : ℝ) + 1)) / (n : ℝ) ^ 2 =
        (1 : ℝ) / 6 + 9 * ((Nat.sqrt (n * Nat.sqrt n + 1) : ℝ) + 1) / (n : ℝ) := by
      rw [div_eq_iff (ne_of_gt (sq_pos_of_pos hn_pos)), add_mul, hcancel]
      ring
    rw [hsimp] at hdiv
    linarith

end TruthMines.NonOverlappingCodes
