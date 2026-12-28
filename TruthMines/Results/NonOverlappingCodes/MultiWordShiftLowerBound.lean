/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.SubThresholdBands

/-!
# Multi-Word Level-2 Shift Construction and Wide Sub-Threshold Exceptional Bands

In `SubThresholdBands.lean`, shifting a single length-2 word (`l_2 = 1`) established that every
alphabet size `q` in `[b * n - ⌊n / 2⌋, b * (n - 1) - 1]` (`2 ≤ b ≤ ⌊n / 2⌋ - 1`) is exceptional
(`S_n(q) > B_n(q)`), yielding the lower density bound `liminf |ℰ_n| / n^2 ≥ 1 / 8`.

To capture the true phase boundary inside each period `[(b - 1)(n - 1), b(n - 1) - 1]`, one must
shift `k = ⌊((b(n - 1) - q) * (q - b)) / n⌋` words at level 2 (`l_1 = a = q - b`, `l_2 = k`,
`l_i = 0` for `i ≥ 3`). The resulting recurrence
`r_1 = b`, `r_2 = a * b - k`, `r_i = a * r_{i - 1} + k * r_{i - 2}` (`i ≥ 3`)
satisfies an elementary rational Binet lower bound
`r_n ≥ (a * b - k) * (a + k / a - k^2 / a^3)^{n - 2}` without square roots or logarithms.

Combined with two-sided Bernoulli unimodality of `blackburnBound n q` across `(b - 1) n ≤ q < b(n - 1)`,
this proves `maxNonOverlappingCard_gt_blackburnBound_of_sqrtBand`: for every `n ≥ 6`, every band
index `⌊√n⌋ + 2 ≤ b ≤ ⌊n / 2⌋ - 1`, and every alphabet size `q` satisfying
`(b - 1)(n - 1) + ⌊√(2 b n)⌋ + 3 ⌊√n⌋ ≤ q ≤ b(n - 1) - 1`, Blackburn's bound is strictly
suboptimal (`B_n(q) < S_n(q)`). Summing the lengths `b(n - 1) - ((b - 1)(n - 1) + ⌊√(2 b n)⌋)`
over `1 ≤ b < n / 2` raises the lower asymptotic density of `ℰ_n` from `1 / 8` all the way to the
exact constant `1 / 2 - 1 / 3 = 1 / 6`.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes

open scoped BigOperators

/-- Right-set sequence `r_i` for the multi-word level-2 shift profile (`l_1 = a`, `l_2 = k`,
`l_i = 0` for `i ≥ 3`). -/
def multiWordShiftR (a b k : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => b
  | 2 => a * b - k
  | m + 3 => a * multiWordShiftR a b k (m + 2) + k * multiWordShiftR a b k (m + 1)

/-- Left-set sequence `l_i` for the multi-word level-2 shift profile. -/
def multiWordShiftL (a k : ℕ) : ℕ → ℕ
  | 1 => a
  | 2 => k
  | _ => 0

private lemma sum_multiWordShift {a b k i : ℕ} (hi : 3 ≤ i) :
    ∑ j ∈ Finset.Icc 1 (i - 1), multiWordShiftL a k j * multiWordShiftR a b k (i - j) =
      multiWordShiftR a b k i := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 3 := ⟨i - 3, by omega⟩
  have hsplit : Finset.Icc 1 (m + 3 - 1) = insert 1 (insert 2 (Finset.Icc 3 (m + 2))) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  have hzero : ∑ x ∈ Finset.Icc 3 (m + 2),
      multiWordShiftL a k x * multiWordShiftR a b k (m + 3 - x) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    have hx3 : 3 ≤ x := (Finset.mem_Icc.mp hx).1
    obtain ⟨u, rfl⟩ : ∃ u, x = u + 3 := ⟨x - 3, by omega⟩
    simp [multiWordShiftL]
  rw [hzero, Nat.add_zero]
  simp [multiWordShiftL, multiWordShiftR]

/-- Feasible integer partition profile shifting `k ≤ a * b` words at level 2. -/
def multiWordShiftProfile (a b k n : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hk : k ≤ a * b)
    (_hn : 3 ≤ n) : FeasibleProfile (a + b) n where
  l := multiWordShiftL a k
  r := multiWordShiftR a b k
  l1_pos := by simpa [multiWordShiftL] using ha
  r1_pos := by simpa [multiWordShiftR] using hb
  level1_sum := by simp [multiWordShiftL, multiWordShiftR]
  level_step := by
    intro i hi2 _
    by_cases hi_eq2 : i = 2
    · subst hi_eq2
      rw [Finset.Icc_self, Finset.sum_singleton]
      change multiWordShiftL a k 2 + multiWordShiftR a b k 2 =
        multiWordShiftL a k 1 * multiWordShiftR a b k 1
      simp only [multiWordShiftL, multiWordShiftR]
      omega
    · have hi3 : 3 ≤ i := by omega
      rw [sum_multiWordShift hi3]
      obtain ⟨m, rfl⟩ : ∃ m, i = m + 3 := ⟨i - 3, by omega⟩
      simp [multiWordShiftL]

private lemma size_multiWordShiftProfile (a b k n : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hk : k ≤ a * b) (hn : 3 ≤ n) :
    (multiWordShiftProfile a b k n ha hb hk hn).size = multiWordShiftR a b k n := by
  unfold FeasibleProfile.size multiWordShiftProfile
  exact sum_multiWordShift hn

/-- Rational Binet lower bound for the two-step linear recurrence `multiWordShiftR`:
whenever `1 ≤ a`, `k ≤ a * b`, and `k ≤ a ^ 2`, setting `λ = a + k / a - k^2 / a^3` yields
`λ ^ 2 ≤ a * λ + k` and hence `(a * b - k) * λ ^ (n - 2) ≤ multiWordShiftR a b k n` for `n ≥ 2`. -/
lemma multiWordShiftR_ge_rat_pow {a b k n : ℕ} (ha : 1 ≤ a) (hk_ab : k ≤ a * b)
    (hk_a2 : k ≤ a ^ 2) (hn : 2 ≤ n) :
    ((a * b - k : ℕ) : ℝ) *
        ((a : ℝ) + (k : ℝ) / (a : ℝ) - (k : ℝ) ^ 2 / (a : ℝ) ^ 3) ^ (n - 2) ≤
      (multiWordShiftR a b k n : ℝ) := by
  let lam : ℝ := (a : ℝ) + (k : ℝ) / (a : ℝ) - (k : ℝ) ^ 2 / (a : ℝ) ^ 3
  change ((a * b - k : ℕ) : ℝ) * lam ^ (n - 2) ≤ (multiWordShiftR a b k n : ℝ)
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  have ha_ne : (a : ℝ) ≠ 0 := ne_of_gt ha_pos
  have hk_a2_R : (k : ℝ) ≤ (a : ℝ) ^ 2 := by exact_mod_cast hk_a2
  have hlam_ge_a : (a : ℝ) ≤ lam := by
    dsimp only [lam]
    have h1 : (k : ℝ) ^ 2 / (a : ℝ) ^ 3 ≤ (k : ℝ) / (a : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) ha_pos]
      have hfac : (k : ℝ) * (a : ℝ) ^ 3 - (k : ℝ) ^ 2 * (a : ℝ) =
          (k : ℝ) * (a : ℝ) * ((a : ℝ) ^ 2 - (k : ℝ)) := by ring
      have hnn : 0 ≤ (k : ℝ) * (a : ℝ) * ((a : ℝ) ^ 2 - (k : ℝ)) :=
        mul_nonneg (by positivity) (by linarith)
      linarith
    linarith
  have hlam_pos : 0 < lam := lt_of_lt_of_le ha_pos hlam_ge_a
  have hchar : lam ^ 2 ≤ (a : ℝ) * lam + (k : ℝ) := by
    dsimp only [lam]
    suffices hdiff : 0 ≤ ((a : ℝ) * ((a : ℝ) + (k : ℝ) / (a : ℝ) - (k : ℝ) ^ 2 / (a : ℝ) ^ 3) +
        (k : ℝ)) - ((a : ℝ) + (k : ℝ) / (a : ℝ) - (k : ℝ) ^ 2 / (a : ℝ) ^ 3) ^ 2 by linarith
    have hid : ((a : ℝ) * ((a : ℝ) + (k : ℝ) / (a : ℝ) - (k : ℝ) ^ 2 / (a : ℝ) ^ 3) + (k : ℝ)) -
        ((a : ℝ) + (k : ℝ) / (a : ℝ) - (k : ℝ) ^ 2 / (a : ℝ) ^ 3) ^ 2 =
        (k : ℝ) ^ 3 * (2 * (a : ℝ) ^ 2 - (k : ℝ)) / (a : ℝ) ^ 6 := by
      field_simp [ha_ne]; ring
    rw [hid]
    have h2a2 : 0 ≤ 2 * (a : ℝ) ^ 2 - (k : ℝ) := by linarith [sq_nonneg (a : ℝ)]
    positivity
  have hind : ∀ s : ℕ, 1 ≤ s →
      ((a * b - k : ℕ) : ℝ) * lam ^ (s - 1) ≤ lam * (multiWordShiftR a b k s : ℝ) := by
    intro s
    induction' s using Nat.strong_induction_on with s ih
    intro hs1
    by_cases hs_eq1 : s = 1
    · subst hs_eq1
      simp only [Nat.sub_self, pow_zero, mul_one, multiWordShiftR]
      rw [Nat.cast_sub hk_ab]
      push_cast
      have hb_nn : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
      have hmul := mul_le_mul_of_nonneg_right hlam_ge_a hb_nn
      linarith [Nat.cast_nonneg (α := ℝ) k]
    · by_cases hs_eq2 : s = 2
      · subst hs_eq2
        simp only [show 2 - 1 = 1 by rfl, pow_one, multiWordShiftR]
        linarith
      · obtain ⟨m, rfl⟩ : ∃ m, s = m + 3 := ⟨s - 3, by omega⟩
        simp only [show m + 3 - 1 = m + 2 by omega, multiWordShiftR]
        push_cast
        have hprev2 := ih (m + 2) (by omega) (by omega)
        have hprev1 := ih (m + 1) (by omega) (by omega)
        simp only [show m + 2 - 1 = m + 1 by omega] at hprev2
        simp only [Nat.add_sub_cancel] at hprev1
        have hm2 := mul_le_mul_of_nonneg_left hprev2 (le_of_lt ha_pos)
        have hm1 := mul_le_mul_of_nonneg_left hprev1 (Nat.cast_nonneg (α := ℝ) k)
        have hpow_split : lam ^ (m + 2) = lam ^ m * lam ^ 2 := by rw [← pow_add]
        have hpow_m1 : lam ^ (m + 1) = lam ^ m * lam := by rw [pow_succ]
        rw [hpow_split]
        have hchar_mul := mul_le_mul_of_nonneg_left hchar
          (mul_nonneg (Nat.cast_nonneg (α := ℝ) (a * b - k)) (pow_nonneg (le_of_lt hlam_pos) m))
        rw [hpow_m1] at hm2
        nlinarith
  have hfin := hind n (by omega)
  have hp : lam ^ (n - 1) = lam * lam ^ (n - 2) := by
    rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]; ring
  rw [hp] at hfin
  have hmul_l : lam * (((a * b - k : ℕ) : ℝ) * lam ^ (n - 2)) ≤
      lam * (multiWordShiftR a b k n : ℝ) := by linarith
  exact le_of_mul_le_mul_left hmul_l hlam_pos

private lemma pow_succ_ge_two_term_mws (s m : ℕ) (hm : 1 ≤ m) :
    s ^ m + m * s ^ (m - 1) ≤ (s + 1) ^ m := by
  induction' m with k ih
  · omega
  · by_cases hk0 : k = 0
    · subst hk0; simp
    · have hk1 : 1 ≤ k := by omega
      calc
        s ^ (k + 1) + (k + 1) * s ^ k
          = (s ^ k + k * s ^ (k - 1)) * s + s ^ k := by
              obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
              simp only [Nat.add_sub_cancel, pow_succ]; ring
        _ ≤ (s ^ k + k * s ^ (k - 1)) * s + (s ^ k + k * s ^ (k - 1)) := by omega
        _ = (s ^ k + k * s ^ (k - 1)) * (s + 1) := by ring
        _ ≤ (s + 1) ^ k * (s + 1) := Nat.mul_le_mul_right (s + 1) (ih hk1)
        _ = (s + 1) ^ (k + 1) := by rw [pow_succ]

private lemma one_sub_pow_ge_bernoulli_mws {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) (m : ℕ) :
    1 - (m : ℝ) * x ≤ (1 - x) ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hmul : (1 - x) * (1 - (k : ℝ) * x) ≤ (1 - x) * (1 - x) ^ k :=
      mul_le_mul_of_nonneg_left ih (by linarith)
    rw [show (1 - x) * (1 - x) ^ k = (1 - x) ^ (k + 1) by rw [pow_succ]; ring] at hmul
    push_cast
    have hkx2 : 0 ≤ (k : ℝ) * x ^ 2 := by positivity
    linarith [show (1 - x) * (1 - (k : ℝ) * x) = 1 - ((k : ℝ) + 1) * x + (k : ℝ) * x ^ 2 by ring]

/-- Across the entire transitional sub-cycle `(b - 1) * n ≤ q ≤ b * (n - 1) - 1` (`n ≥ 4`, `b ≥ 2`),
`s^{n - 1} (q - s)` increases up to `s = q - b` and decreases from `s = q - b + 1` onward, so
`blackburnBound n q = max ((q - b + 1)^{n - 1} (b - 1)) ((q - b)^{n - 1} b)`. -/
theorem blackburnBound_eq_max_of_subcycle {q n b : ℕ} (hn : 4 ≤ n) (hb2 : 2 ≤ b)
    (hq_lo : (b - 1) * n ≤ q) (hq_hi : q ≤ b * (n - 1) - 1) :
    blackburnBound n q =
      max ((q - b + 1) ^ (n - 1) * (b - 1)) ((q - b) ^ (n - 1) * b) := by
  have hqb : b + 2 ≤ q := by
    have h4 : (b - 1) * 4 ≤ (b - 1) * n := Nat.mul_le_mul_left (b - 1) hn
    omega
  apply le_antisymm
  · rw [blackburnBound_le_iff]
    intro s hs1 hsq
    by_cases hs_le : s ≤ q - b
    · refine le_trans ?_ (Nat.le_max_right _ _)
      have hstep : ∀ d : ℕ, s + d ≤ q - b →
          s ^ (n - 1) * (q - s) ≤ (s + d) ^ (n - 1) * (q - (s + d)) := by
        intro d
        induction' d with d ih
        · intro _; simp
        · intro hsd
          refine (ih (by omega)).trans ?_
          let u : ℕ := s + d
          have hbinom := pow_succ_ge_two_term_mws u (n - 1) (by omega)
          have hmul := Nat.mul_le_mul_right (q - (u + 1)) hbinom
          have hrem : u ≤ (n - 1) * (q - (u + 1)) := by
            have hqu : b ≤ q - (u + 1) := by dsimp only [u]; omega
            have h1 : b * (n - 1) ≤ (q - (u + 1)) * (n - 1) := Nat.mul_le_mul_right (n - 1) hqu
            have h2 : u < q := by dsimp only [u]; omega
            have h3 : q < b * (n - 1) := by
              have : 1 ≤ b * (n - 1) := Nat.mul_pos (by omega) (by omega)
              omega
            nlinarith
          have hpow_split : u ^ (n - 1) = u ^ (n - 1 - 1) * u := by
            obtain ⟨j, hj⟩ : ∃ j, n - 1 = j + 1 := ⟨n - 2, by omega⟩
            rw [hj, Nat.add_sub_cancel, pow_succ]
          have hq_split : q - u = (q - (u + 1)) + 1 := by dsimp only [u]; omega
          calc
            u ^ (n - 1) * (q - u)
              = u ^ (n - 1) * (q - (u + 1)) + u ^ (n - 1 - 1) * u := by
                  rw [hq_split, Nat.mul_add, Nat.mul_one, hpow_split]
            _ ≤ u ^ (n - 1) * (q - (u + 1)) + u ^ (n - 1 - 1) * ((n - 1) * (q - (u + 1))) :=
                  Nat.add_le_add_left (Nat.mul_le_mul_left _ hrem) _
            _ = (u ^ (n - 1) + (n - 1) * u ^ (n - 1 - 1)) * (q - (u + 1)) := by ring
            _ ≤ (u + 1) ^ (n - 1) * (q - (u + 1)) := hmul
      have hfin := hstep (q - b - s) (by omega)
      have h1 : s + (q - b - s) = q - b := by omega
      have h2 : q - (q - b) = b := by omega
      rw [h1, h2] at hfin
      exact hfin
    · refine le_trans ?_ (Nat.le_max_left _ _)
      have hdown : ∀ k : ℕ, k ≤ b - 2 →
          (q - (b - 1 - k)) ^ (n - 1) * (b - 1 - k) ≤ (q - b + 1) ^ (n - 1) * (b - 1) := by
        intro k
        induction' k with k ih
        · intro _
          have : q - (b - 1) = q - b + 1 := by omega
          simp [this]
        · intro hk
          refine le_trans ?_ (ih (by omega))
          let r : ℕ := b - 1 - (k + 1)
          have hrb : r + 1 ≤ b - 1 := by dsimp only [r]; omega
          have hsub_eq : b - 1 - k = r + 1 := by dsimp only [r]; omega
          rw [hsub_eq]
          suffices hreal : ((q - r : ℕ) : ℝ) ^ (n - 1) * (r : ℝ) ≤
              ((q - (r + 1) : ℕ) : ℝ) ^ (n - 1) * ((r + 1 : ℕ) : ℝ) by
            exact_mod_cast hreal
          let D : ℝ := ((q - r : ℕ) : ℝ)
          have hD_ge2 : (2 : ℝ) ≤ D := by
            dsimp only [D]; exact_mod_cast (show 2 ≤ q - r by dsimp only [r]; omega)
          have hD_pos : 0 < D := by linarith
          have hsub_D : ((q - (r + 1) : ℕ) : ℝ) = D * (1 - 1 / D) := by
            have h1 : ((q - (r + 1) : ℕ) : ℝ) = D - 1 := by
              dsimp only [D]
              rw [Nat.cast_sub (by dsimp only [r]; omega : r + 1 ≤ q),
                Nat.cast_sub (by dsimp only [r]; omega : r ≤ q)]
              push_cast; ring
            rw [h1]; field_simp [ne_of_gt hD_pos]
          rw [hsub_D, mul_pow]
          have hr_cast : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
          rw [hr_cast]
          have hr_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
          have hDpow_pos : 0 < D ^ (n - 1) := pow_pos hD_pos _
          suffices hrat : 1 - 1 / ((r : ℝ) + 1) ≤ (1 - 1 / D) ^ (n - 1) by
            have hm1 := mul_le_mul_of_nonneg_right hrat (le_of_lt hr_pos)
            have hlhs : (1 - 1 / ((r : ℝ) + 1)) * ((r : ℝ) + 1) = (r : ℝ) := by
              field_simp [ne_of_gt hr_pos]; ring
            rw [hlhs] at hm1
            have hm2 := mul_le_mul_of_nonneg_left hm1 (le_of_lt hDpow_pos)
            linarith
          have hx0 : 0 ≤ 1 / D := by positivity
          have hx1 : 1 / D ≤ 1 := by rw [div_le_one hD_pos]; linarith
          refine le_trans ?_ (one_sub_pow_ge_bernoulli_mws hx0 hx1 (n - 1))
          have hmul_nr : (n - 1) * (r + 1) ≤ q - r := by
            have h1 : (r + 1) * n ≤ (b - 1) * n := Nat.mul_le_mul_right n hrb
            have h2 : (r + 1) * n = (n - 1) * (r + 1) + r + 1 := by
              conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.mul_add, Nat.mul_one, Nat.mul_comm]
              omega
            omega
          have hmul_R : ((n - 1 : ℕ) : ℝ) * ((r : ℝ) + 1) ≤ D := by
            dsimp only [D]
            have : (((n - 1) * (r + 1) : ℕ) : ℝ) ≤ ((q - r : ℕ) : ℝ) := by exact_mod_cast hmul_nr
            push_cast at this; linarith
          have hdiv : ((n - 1 : ℕ) : ℝ) * (1 / D) ≤ 1 / ((r : ℝ) + 1) := by
            rw [mul_one_div, div_le_div_iff₀ hD_pos hr_pos]
            linarith
          linarith
      have hfin := hdown (s - (q - b + 1)) (by omega)
      have h1 : b - 1 - (s - (q - b + 1)) = q - s := by omega
      have h2 : q - (q - s) = s := by omega
      rw [h1, h2] at hfin
      exact hfin
  · apply max_le
    · have hsub : q - (q - b + 1) = b - 1 := by omega
      simpa [hsub] using le_blackburnBound n q (q - b + 1) (by omega) (by omega)
    · have hsub : q - (q - b) = b := by omega
      simpa [hsub] using le_blackburnBound n q (q - b) (by omega) (by omega)

private lemma telescoping_sub_pow_quad_lb_mws (m : ℕ) {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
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

private lemma one_add_pow_ge_three_term_mws (m : ℕ) {v : ℝ} (hv0 : 0 ≤ v) :
    1 + (m : ℝ) * v + (m : ℝ) * ((m : ℝ) - 1) / 2 * v ^ 2 ≤ (1 + v) ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hmul : (1 + v) * (1 + (k : ℝ) * v + (k : ℝ) * ((k : ℝ) - 1) / 2 * v ^ 2) ≤
        (1 + v) * (1 + v) ^ k :=
      mul_le_mul_of_nonneg_left ih (by linarith)
    rw [show (1 + v) * (1 + v) ^ k = (1 + v) ^ (k + 1) by rw [pow_succ]; ring] at hmul
    refine le_trans ?_ hmul
    push_cast
    by_cases hk0 : k = 0
    · subst hk0; norm_num
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
        have : 1 ≤ k := by omega
        exact_mod_cast this
      have hrem : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 * v ^ 3 := by
        have : 0 ≤ (k : ℝ) - 1 := by linarith
        positivity
      linarith [show (1 + v) * (1 + (k : ℝ) * v + (k : ℝ) * ((k : ℝ) - 1) / 2 * v ^ 2) -
          (1 + ((k : ℝ) + 1) * v + ((k : ℝ) + 1) * ((k : ℝ) + 1 - 1) / 2 * v ^ 2) =
          (k : ℝ) * ((k : ℝ) - 1) / 2 * v ^ 3 by ring]

private lemma sqrtBand_lower_window_estimates {q n b : ℕ} (hn : 6 ≤ n)
    (hb_lo : Nat.sqrt n + 2 ≤ b) (hb_hi : b ≤ n / 2 - 1)
    (hq_lo : (b - 1) * (n - 1) + Nat.sqrt (2 * b * n) + 3 * Nat.sqrt n ≤ q)
    (hq_lt : q < b * n - n / 2) :
    14 ≤ Nat.sqrt n ∧ 2 ≤ b * (n - 1) - q ∧ b * (n - 1) - q < n ∧
      6 * n ≤ (b * (n - 1) - q) ^ 2 ∧ 14 * n ≤ q - b ∧
      2 * (q - b) + 3 * (n - (b * (n - 1) - q)) + 6 * n ≤
        (n - (b * (n - 1) - q)) ^ 2 := by
  let sn : ℕ := Nat.sqrt n
  let s2bn : ℕ := Nat.sqrt (2 * b * n)
  let g : ℕ := n / 2 - b
  let delta : ℕ := b * (n - 1) - q
  let a : ℕ := q - b
  let s : ℕ := n - delta
  change 14 ≤ sn ∧ 2 ≤ delta ∧ delta < n ∧ 6 * n ≤ delta ^ 2 ∧
    14 * n ≤ a ∧ 2 * a + 3 * s + 6 * n ≤ s ^ 2
  have hb_lo' : sn + 2 ≤ b := hb_lo
  have hq_lo' : (b - 1) * (n - 1) + s2bn + 3 * sn ≤ q := hq_lo
  have hg1 : 1 ≤ g := by dsimp only [g]; omega
  have hsn_sq_le : sn ^ 2 ≤ n := by
    dsimp only [sn]; simpa [sq] using Nat.sqrt_le n
  have hn_lt_sn1 : n < (sn + 1) ^ 2 := by
    dsimp only [sn]; simpa [sq] using Nat.lt_succ_sqrt n
  have hs2bn_lt : 2 * b * n < (s2bn + 1) ^ 2 := by
    dsimp only [s2bn]; simpa [sq] using Nat.lt_succ_sqrt (2 * b * n)
  have hbn_expand : (b - 1) * (n - 1) + b + n - 1 = b * n := by
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hmul : b' * n' + (b' + 1) + (n' + 1) = (b' + 1) * (n' + 1) + 1 := by ring
    simp only [Nat.add_sub_cancel]
    omega
  have hgap_ub : s2bn + 3 * sn + g + 2 ≤ n := by
    have hhalf : n / 2 ≤ b * n := by
      have : 2 * n ≤ b * n := Nat.mul_le_mul_right n (by omega : 2 ≤ b)
      omega
    dsimp only [g]; omega
  have hlhs_ge : s2bn + 1 ≤ n - g - 3 * sn := by omega
  have hsq_gt : 2 * b * n < (n - g - 3 * sn) ^ 2 :=
    lt_of_lt_of_le hs2bn_lt (Nat.pow_le_pow_left hlhs_ge 2)
  have h2b_lb : n - 1 - 2 * g ≤ 2 * b := by dsimp only [g]; omega
  have h2bn_lb : (n - 1 - 2 * g) * n ≤ 2 * b * n := by
    calc
      (n - 1 - 2 * g) * n ≤ (2 * b) * n := Nat.mul_le_mul_right n h2b_lb
      _ = 2 * b * n := by ring
  have hpolyZ : 6 * ((n : ℤ) - (g : ℤ)) * (sn : ℤ) < (g : ℤ) ^ 2 + (n : ℤ) + 9 * (sn : ℤ) ^ 2 := by
    have h1Z : ((n - 1 - 2 * g : ℕ) : ℤ) * (n : ℤ) < ((n - g - 3 * sn : ℕ) : ℤ) ^ 2 := by
      exact_mod_cast (lt_of_le_of_lt h2bn_lb hsq_gt)
    have hc1 : ((n - 1 - 2 * g : ℕ) : ℤ) = (n : ℤ) - 1 - 2 * (g : ℤ) := by
      have : 2 * g + 1 ≤ n := by dsimp only [g]; omega
      omega
    have hc2 : ((n - g - 3 * sn : ℕ) : ℤ) = (n : ℤ) - (g : ℤ) - 3 * (sn : ℤ) := by omega
    rw [hc1, hc2] at h1Z
    have hexp : ((n : ℤ) - (g : ℤ) - 3 * (sn : ℤ)) ^ 2 -
        ((n : ℤ) - 1 - 2 * (g : ℤ)) * (n : ℤ) =
        (g : ℤ) ^ 2 + (n : ℤ) + 9 * (sn : ℤ) ^ 2 -
          6 * ((n : ℤ) - (g : ℤ)) * (sn : ℤ) := by ring
    linarith
  have hsn14 : 14 ≤ sn := by
    have hg_ub : 2 * g + 2 * sn + 4 ≤ n := by dsimp only [g] at *; omega
    have hg_ubZ : 2 * (g : ℤ) ≤ (n : ℤ) - 2 * (sn : ℤ) - 4 := by omega
    have hsq_mono : (2 * (g : ℤ)) ^ 2 ≤ ((n : ℤ) - 2 * (sn : ℤ) - 4) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hg_ubZ 2
    have hg2_ub : 4 * (g : ℤ) ^ 2 ≤
        (n : ℤ) ^ 2 - 4 * (n : ℤ) * (sn : ℤ) - 8 * (n : ℤ) +
          4 * (sn : ℤ) ^ 2 + 16 * (sn : ℤ) + 16 := by
      linarith [show ((n : ℤ) - 2 * (sn : ℤ) - 4) ^ 2 =
        (n : ℤ) ^ 2 - 4 * (n : ℤ) * (sn : ℤ) - 8 * (n : ℤ) +
          4 * (sn : ℤ) ^ 2 + 16 * (sn : ℤ) + 16 by ring,
        show (2 * (g : ℤ)) ^ 2 = 4 * (g : ℤ) ^ 2 by ring]
    have h6ng : 12 * (n : ℤ) * (sn : ℤ) + 24 * (sn : ℤ) ^ 2 + 48 * (sn : ℤ) ≤
        4 * (6 * ((n : ℤ) - (g : ℤ)) * (sn : ℤ)) := by
      have hm := mul_le_mul_of_nonneg_right hg_ubZ (show (0 : ℤ) ≤ 12 * (sn : ℤ) by positivity)
      linarith [show 4 * (6 * ((n : ℤ) - (g : ℤ)) * (sn : ℤ)) =
        24 * (n : ℤ) * (sn : ℤ) - (2 * (g : ℤ)) * (12 * (sn : ℤ)) by ring,
        show ((n : ℤ) - 2 * (sn : ℤ) - 4) * (12 * (sn : ℤ)) =
          12 * (n : ℤ) * (sn : ℤ) - 24 * (sn : ℤ) ^ 2 - 48 * (sn : ℤ) by ring]
    have hnZ_sq : (sn : ℤ) ^ 2 ≤ (n : ℤ) := by exact_mod_cast hsn_sq_le
    have hn_posZ : (6 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
    have hsn1 : (1 : ℤ) ≤ (sn : ℤ) := by
      have : 1 ≤ sn := Nat.le_sqrt.mpr (by omega)
      exact_mod_cast this
    have hn_mul_gt : (16 * (sn : ℤ) - 12) * (n : ℤ) < (n : ℤ) * (n : ℤ) := by
      have hcomb : 16 * (n : ℤ) * (sn : ℤ) + 4 * (n : ℤ) <
          (n : ℤ) ^ 2 + 16 * (sn : ℤ) ^ 2 - 32 * (sn : ℤ) + 16 := by linarith
      linarith [show (n : ℤ) ^ 2 = (n : ℤ) * (n : ℤ) by ring,
        show (16 * (sn : ℤ) - 12) * (n : ℤ) = 16 * (n : ℤ) * (sn : ℤ) - 12 * (n : ℤ) by ring]
    have hn_gt : 16 * (sn : ℤ) - 12 < (n : ℤ) :=
      lt_of_mul_lt_mul_right hn_mul_gt (by linarith)
    have hnZ_ub : (n : ℤ) ≤ (sn : ℤ) * (sn : ℤ) + 2 * (sn : ℤ) := by
      have : n ≤ sn * sn + 2 * sn := by
        have h1 : (sn + 1) ^ 2 = sn * sn + 2 * sn + 1 := by ring
        omega
      exact_mod_cast this
    have hquadZ : 14 * (sn : ℤ) < (sn : ℤ) * (sn : ℤ) + 12 := by linarith
    have hquad : 14 * sn < sn * sn + 12 := by exact_mod_cast hquadZ
    by_contra hlt
    have hle13 : sn ≤ 13 := by omega
    interval_cases sn <;> omega
  have hdelta_ge_g : g + 1 ≤ delta := by
    have h1 : b * (n - 1) + b = b * n := by
      conv_rhs => rw [show n = (n - 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
    dsimp only [delta, g]; omega
  have hdelta_ge2 : 2 ≤ delta := by omega
  have hdelta_lt_n : delta < n := by
    have h1 : (b - 1) * (n - 1) + (n - 1) = b * (n - 1) := by
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; ring
    dsimp only [delta]; omega
  have hdelta_sq : 6 * n ≤ delta ^ 2 := by
    have hng_half : n < 2 * (n - g) := by dsimp only [g]; omega
    have h6_lb : 3 * (n : ℤ) * (sn : ℤ) ≤ 6 * ((n : ℤ) - (g : ℤ)) * (sn : ℤ) := by
      have h1 : (n : ℤ) ≤ 2 * ((n : ℤ) - (g : ℤ)) := by omega
      have hm := mul_le_mul_of_nonneg_right h1 (show (0 : ℤ) ≤ 3 * (sn : ℤ) by positivity)
      linarith
    have h3n14 : 42 * (n : ℤ) ≤ 3 * (n : ℤ) * (sn : ℤ) := by
      have h14Z : (14 : ℤ) ≤ (sn : ℤ) := by exact_mod_cast hsn14
      have hm := mul_le_mul_of_nonneg_left h14Z (show (0 : ℤ) ≤ 3 * (n : ℤ) by positivity)
      linarith
    have hnZ_sq : (sn : ℤ) ^ 2 ≤ (n : ℤ) := by exact_mod_cast hsn_sq_le
    have hg2_lb : 32 * (n : ℤ) < (g : ℤ) ^ 2 := by linarith
    have hd_ge : g ≤ delta := by omega
    have hg2_nat : 32 * n < g ^ 2 := by exact_mod_cast hg2_lb
    exact le_trans (by omega : 6 * n ≤ 32 * n) (le_trans (le_of_lt hg2_nat) (Nat.pow_le_pow_left hd_ge 2))
  have ha_ge : 14 * n ≤ a := by
    have hb16 : 16 ≤ b := by omega
    have h1 : 15 * (n - 1) ≤ (b - 1) * (n - 1) := Nat.mul_le_mul_right (n - 1) (by omega)
    have hn196 : 196 ≤ n := le_trans (Nat.pow_le_pow_left hsn14 2) hsn_sq_le
    dsimp only [a]; omega
  have hs_lead : 2 * a + 3 * s + 6 * n ≤ s ^ 2 := by
    have hbn_sub : b * (n - 1) + b = b * n := by
      conv_rhs => rw [show n = (n - 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
    have hq_le : q ≤ b * (n - 1) := by omega
    have hbn1_split : (b - 1) * (n - 1) + (n - 1) = b * (n - 1) := by
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; ring
    have hs_eq : s = q - (b - 1) * (n - 1) + 1 := by
      dsimp only [s, delta]; omega
    have hs_ge : (s2bn + 1) + 3 * sn ≤ s := by omega
    have hs2bn_gt_5sn : 5 * sn < s2bn + 1 := by
      have h25 : (5 * sn) ^ 2 < (s2bn + 1) ^ 2 := by
        have hb16 : 16 ≤ b := by omega
        have h1 : 25 * sn ^ 2 ≤ 25 * n := Nat.mul_le_mul_left 25 hsn_sq_le
        have h2 : 32 * n ≤ 2 * b * n := by
          calc 32 * n = 2 * 16 * n := by ring
            _ ≤ 2 * b * n := Nat.mul_le_mul_right n (Nat.mul_le_mul_left 2 hb16)
        calc
          (5 * sn) ^ 2 = 25 * sn ^ 2 := by ring
          _ < 2 * b * n := by omega
          _ < (s2bn + 1) ^ 2 := hs2bn_lt
      by_contra hle
      have : (s2bn + 1) ^ 2 ≤ (5 * sn) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    let t : ℕ := s - ((s2bn + 1) + 3 * sn)
    have hs_decomp : s = (s2bn + 1) + 3 * sn + t := by dsimp only [t]; omega
    have ha_rel : a + n = b * (n - 2) + s := by
      have hbn2 : b * (n - 1) = b * (n - 2) + b := by
        conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, Nat.mul_add, Nat.mul_one]
      dsimp only [a, s, delta]; omega
    have hn_ub : n ≤ sn ^ 2 + 2 * sn := by
      have h1 : (sn + 1) ^ 2 = sn ^ 2 + 2 * sn + 1 := by ring
      omega
    -- Expand `s^2` directly in `ℕ`:
    have hs2_exp : s ^ 2 = (s2bn + 1) ^ 2 + 6 * (s2bn + 1) * sn + 9 * sn ^ 2 +
        2 * (s2bn + 1 + 3 * sn) * t + t ^ 2 := by
      rw [hs_decomp]; ring
    have h6_s2bn : 30 * sn ^ 2 ≤ 6 * (s2bn + 1) * sn := by
      calc 30 * sn ^ 2 = 6 * (5 * sn) * sn := by ring
        _ ≤ 6 * (s2bn + 1) * sn :=
          Nat.mul_le_mul_right sn (Nat.mul_le_mul_left 6 (le_of_lt hs2bn_gt_5sn))
    -- Wait: we also need `3 * (s2bn + 1)` subtracted in `3 * s`, so split `6 * (s2bn + 1) * sn = 3 * (s2bn + 1) + (6 * sn - 3) * (s2bn + 1)`!
    have hsplit_mid : 3 * (s2bn + 1) + (6 * sn - 3) * (5 * sn) ≤ 6 * (s2bn + 1) * sn := by
      have h1 : (6 * sn - 3) * (5 * sn) ≤ (6 * sn - 3) * (s2bn + 1) :=
        Nat.mul_le_mul_left (6 * sn - 3) (le_of_lt hs2bn_gt_5sn)
      have h2 : 3 * (s2bn + 1) + (6 * sn - 3) * (s2bn + 1) = 6 * (s2bn + 1) * sn := by
        have h3 : 3 + (6 * sn - 3) = 6 * sn := by omega
        calc 3 * (s2bn + 1) + (6 * sn - 3) * (s2bn + 1)
            = (3 + (6 * sn - 3)) * (s2bn + 1) := (Nat.add_mul _ _ _).symm
          _ = 6 * (s2bn + 1) * sn := by rw [h3]; ring
      omega
    have hmid_val : (6 * sn - 3) * (5 * sn) + 15 * sn = 30 * sn ^ 2 := by
      obtain ⟨u, hu⟩ : ∃ u, sn = u + 14 := ⟨sn - 14, by omega⟩
      rw [hu]
      have h1 : 6 * (u + 14) - 3 = 6 * u + 81 := by omega
      rw [h1]; ring
    have h2a_eq : 2 * a + 2 * n + 4 * b = 2 * b * n + 2 * s := by
      have hbn2 : b * (n - 2) + 2 * b = b * n := by
        conv_rhs => rw [show n = (n - 2) + 2 by omega, Nat.mul_add, Nat.mul_comm b 2]
      have h2bn : 2 * (b * n) = 2 * b * n := by ring
      omega
    have h2t_ge : 5 * t ≤ 2 * (s2bn + 1 + 3 * sn) * t :=
      Nat.mul_le_mul_right t (by omega)
    have hsn_dom : 9 * sn + 4 * n + 15 * sn ≤ 39 * sn ^ 2 := by
      have h4n : 4 * n ≤ 4 * sn ^ 2 + 8 * sn := by omega
      have h32 : 32 * sn ≤ 35 * sn ^ 2 := by
        calc 32 * sn ≤ (35 * 14) * sn := Nat.mul_le_mul_right sn (by norm_num)
          _ ≤ (35 * sn) * sn := Nat.mul_le_mul_right sn (Nat.mul_le_mul_left 35 hsn14)
          _ = 35 * sn ^ 2 := by ring
      omega
    omega
  exact ⟨hsn14, hdelta_ge2, hdelta_lt_n, hdelta_sq, ha_ge, hs_lead⟩

private lemma mws_branchA_poly {a b n delta s : ℝ}
    (hn6 : 6 ≤ n) (ha14 : 14 * n ≤ a) (hdel2 : 2 ≤ delta) (hdel_lt : delta < n)
    (hs_eq : s = n - delta) (hb_eq : b = (a + delta) / (n - 2))
    (hlead : 2 * a + 3 * s + 6 * n ≤ s ^ 2) :
    let d := delta / n
    let u := s / n + 2 / a
    (b - 1) * (a + 1 + (n - 2) * u) <
      a * (b - d) * (1 - (n - 2) * (n - 2 + 1) / 2 * (u / a) ^ 2) := by
  intro d u
  have ha_pos : 0 < a := by linarith
  have hn_pos : 0 < n := by linarith
  have hn2_pos : 0 < n - 2 := by linarith
  have hden : 0 < 2 * a ^ 3 * n ^ 3 * (n - 2) := by positivity
  suffices hPA : 0 < 2 * a ^ 3 * n ^ 3 * (n - 2) *
      (a * (b - d) * (1 - (n - 2) * (n - 2 + 1) / 2 * (u / a) ^ 2) -
        (b - 1) * (a + 1 + (n - 2) * u)) by
    have : 0 < a * (b - d) * (1 - (n - 2) * (n - 2 + 1) / 2 * (u / a) ^ 2) -
        (b - 1) * (a + 1 + (n - 2) * u) :=
      pos_of_mul_pos_right hPA (le_of_lt hden)
    linarith
  have hdel_eq : delta = n - s := by linarith
  have hlhs_clear : 2 * a ^ 3 * n ^ 3 * (n - 2) *
      (a * (b - d) * (1 - (n - 2) * (n - 2 + 1) / 2 * (u / a) ^ 2) -
        (b - 1) * (a + 1 + (n - 2) * u)) =
      (n * (a + delta) - delta * (n - 2)) *
        (2 * a ^ 4 * n ^ 2 - (n - 2) * (n - 1) * (a * s + 2 * n) ^ 2) -
      2 * a ^ 2 * n ^ 2 * (a + delta - (n - 2)) *
        (a ^ 2 * n + a * n + (n - 2) * (a * s + 2 * n)) := by
    dsimp only [d, u]
    rw [hb_eq]
    field_simp [ne_of_gt ha_pos, ne_of_gt hn_pos, ne_of_gt hn2_pos]
    ring
  have hidA : 2 * a ^ 3 * n ^ 3 * (n - 2) *
      (a * (b - d) * (1 - (n - 2) * (n - 2 + 1) / 2 * (u / a) ^ 2) -
        (b - 1) * (a + 1 + (n - 2) * u)) =
      a ^ 3 * n ^ 3 * (s ^ 2 - 2 * a - 3 * s - 6 * n) +
      a ^ 3 * n * s * (n * (n - s - 2) + 2 * (n - s)) +
      a ^ 3 * n ^ 2 * (8 * s + 4 * n) +
      2 * a ^ 2 * n ^ 4 * (a - 14 * n) +
      a ^ 2 * n ^ 3 * (2 * n ^ 2 - 2 * s ^ 2) +
      a ^ 2 * n * (6 * n ^ 4 - 6 * s ^ 3) +
      a ^ 2 * n * (4 * n ^ 4 - 4 * s ^ 2) +
      a ^ 2 * n ^ 2 * (8 * n ^ 3 - 8 * s) +
      a ^ 2 * n ^ 4 * (8 * n - 15) +
      a ^ 2 * (4 * n ^ 3 * s + 16 * n ^ 3 +
        2 * n ^ 2 * s ^ 3 + 6 * n ^ 2 * s ^ 2 + 4 * s ^ 3) +
      a * n ^ 4 * (4 * a - 4 * n) +
      a * n ^ 4 * (a - 8 * s) +
      a * n ^ 2 * (a * n ^ 2 - 24 * s ^ 2 - 16 * s - 8 * n) +
      a * (12 * n ^ 4 + 8 * n ^ 3 * s ^ 2 +
        24 * n ^ 3 * s + 16 * n * s ^ 2) +
      n ^ 3 * (a ^ 2 * n - 8 * n ^ 2 - 24 * s - 16) +
      (8 * n ^ 4 * s + 24 * n ^ 4 + 16 * n ^ 2 * s) := by
    rw [hlhs_clear, hdel_eq]; ring
  rw [hidA]
  clear hlhs_clear hidA
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hs_nn : 0 ≤ s := by linarith
  have hs_lt_n : s < n := by linarith
  have hs2_le_n2 : s ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ hs_nn (le_of_lt hs_lt_n) 2
  have hs3_le_n3 : s ^ 3 ≤ n ^ 3 := pow_le_pow_left₀ hs_nn (le_of_lt hs_lt_n) 3
  have hs3_le_n4 : s ^ 3 ≤ n ^ 4 := hs3_le_n3.trans (pow_le_pow_right₀ hn1 (by omega))
  have hs2_le_n4 : s ^ 2 ≤ n ^ 4 := hs2_le_n2.trans (pow_le_pow_right₀ hn1 (by omega))
  have hs_le_n3 : s ≤ n ^ 3 := (le_of_lt hs_lt_n).trans (by simpa using pow_le_pow_right₀ hn1 (show 1 ≤ 3 by omega))
  have han2_big : 24 * s ^ 2 + 16 * s + 8 * n ≤ a * n ^ 2 := by
    have h1 : 14 * n ^ 3 ≤ a * n ^ 2 := by
      have := mul_le_mul_of_nonneg_right ha14 (show 0 ≤ n ^ 2 by positivity)
      linarith [show 14 * n * n ^ 2 = 14 * n ^ 3 by ring]
    have h2 : 24 * n ^ 2 + 24 * n ≤ 14 * n ^ 3 := by
      have : 0 ≤ n * ((14 * n - 24) * n - 24) :=
        mul_nonneg (by linarith) (by nlinarith)
      linarith [show n * ((14 * n - 24) * n - 24) = 14 * n ^ 3 - 24 * n ^ 2 - 24 * n by ring]
    linarith
  have ha2n_big : 8 * n ^ 2 + 24 * s + 16 ≤ a ^ 2 * n := by
    have ha2_lb : 196 * n ^ 2 ≤ a ^ 2 := by
      have := pow_le_pow_left₀ (by positivity : 0 ≤ 14 * n) ha14 2
      linarith [show (14 * n) ^ 2 = 196 * n ^ 2 by ring]
    have h1 : 196 * n ^ 3 ≤ a ^ 2 * n := by
      have := mul_le_mul_of_nonneg_right ha2_lb (le_of_lt hn_pos)
      linarith [show 196 * n ^ 2 * n = 196 * n ^ 3 by ring]
    have h2 : 8 * n ^ 2 + 24 * n + 16 ≤ 196 * n ^ 3 := by
      have : 0 ≤ (196 * n - 8) * n ^ 2 - 24 * n - 16 := by nlinarith
      linarith [show (196 * n - 8) * n ^ 2 = 196 * n ^ 3 - 8 * n ^ 2 by ring]
    linarith
  have h1 : 0 ≤ a ^ 3 * n ^ 3 * (s ^ 2 - 2 * a - 3 * s - 6 * n) :=
    mul_nonneg (by positivity) (by linarith)
  have h2 : 0 ≤ a ^ 3 * n * s * (n * (n - s - 2) + 2 * (n - s)) :=
    mul_nonneg (by positivity) (add_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
  have h3 : 0 ≤ 2 * a ^ 2 * n ^ 4 * (a - 14 * n) :=
    mul_nonneg (by positivity) (by linarith)
  have h4 : 0 ≤ a ^ 2 * n ^ 3 * (2 * n ^ 2 - 2 * s ^ 2) :=
    mul_nonneg (by positivity) (by linarith)
  have h5 : 0 ≤ a ^ 2 * n * (6 * n ^ 4 - 6 * s ^ 3) :=
    mul_nonneg (by positivity) (by linarith)
  have h6 : 0 ≤ a ^ 2 * n * (4 * n ^ 4 - 4 * s ^ 2) :=
    mul_nonneg (by positivity) (by linarith)
  have h7 : 0 ≤ a ^ 2 * n ^ 2 * (8 * n ^ 3 - 8 * s) :=
    mul_nonneg (by positivity) (by linarith)
  have h8 : 0 ≤ a ^ 2 * n ^ 4 * (8 * n - 15) :=
    mul_nonneg (by positivity) (by linarith)
  have h9 : 0 ≤ a * n ^ 4 * (4 * a - 4 * n) :=
    mul_nonneg (by positivity) (by linarith)
  have h10 : 0 ≤ a * n ^ 4 * (a - 8 * s) :=
    mul_nonneg (by positivity) (by linarith)
  have h11 : 0 ≤ a * n ^ 2 * (a * n ^ 2 - 24 * s ^ 2 - 16 * s - 8 * n) :=
    mul_nonneg (by positivity) (by linarith)
  have h12 : 0 ≤ n ^ 3 * (a ^ 2 * n - 8 * n ^ 2 - 24 * s - 16) :=
    mul_nonneg (by positivity) (by linarith)
  have hpos_mid : 0 < a ^ 3 * n ^ 2 * (8 * s + 4 * n) := by positivity
  have hnn_rest1 : 0 ≤ a ^ 2 * (4 * n ^ 3 * s + 16 * n ^ 3 +
      2 * n ^ 2 * s ^ 3 + 6 * n ^ 2 * s ^ 2 + 4 * s ^ 3) := by positivity
  have hnn_rest2 : 0 ≤ a * (12 * n ^ 4 + 8 * n ^ 3 * s ^ 2 +
      24 * n ^ 3 * s + 16 * n * s ^ 2) := by positivity
  have hnn_rest3 : 0 ≤ 8 * n ^ 4 * s + 24 * n ^ 4 + 16 * n ^ 2 * s := by positivity
  linarith

private lemma mws_branchB_poly {a b n delta : ℝ}
    (hn6 : 6 ≤ n) (ha14 : 14 * n ≤ a) (hdel2 : 2 ≤ delta) (hdel_lt : delta < n)
    (hdel_sq : 6 * n ≤ delta ^ 2) (hb_eq : b = (a + delta) / (n - 2)) :
    let d := delta / n
    let v2 := (d - 2 / a) / a
    b < (b - d) * (1 + (n - 2) * v2 + (n - 2) * (n - 2 - 1) / 2 * v2 ^ 2) := by
  intro d v2
  have ha_pos : 0 < a := by linarith
  have hn_pos : 0 < n := by linarith
  have hn2_pos : 0 < n - 2 := by linarith
  have hdel_pos : 0 < delta := by linarith
  have hden : 0 < 2 * a ^ 4 * n ^ 3 * (n - 2) := by positivity
  suffices hPB : 0 < 2 * a ^ 4 * n ^ 3 * (n - 2) *
      ((b - d) * (1 + (n - 2) * v2 + (n - 2) * (n - 2 - 1) / 2 * v2 ^ 2) - b) by
    have : 0 < (b - d) * (1 + (n - 2) * v2 + (n - 2) * (n - 2 - 1) / 2 * v2 ^ 2) - b :=
      pos_of_mul_pos_right hPB (le_of_lt hden)
    linarith
  have hidB : 2 * a ^ 4 * n ^ 3 * (n - 2) *
      ((b - d) * (1 + (n - 2) * v2 + (n - 2) * (n - 2 - 1) / 2 * v2 ^ 2) - b) =
      (n - 2) * (
        2 * a ^ 2 * delta ^ 3 * (n - 3) +
        8 * delta * n ^ 2 * (n - 3) +
        4 * a * n ^ 3 * (n - 3) +
        24 * a * delta ^ 2 * n +
        4 * a ^ 2 * delta * n ^ 2 +
        a ^ 3 * delta ^ 2 * n +
        a ^ 3 * n ^ 2 * (delta ^ 2 - 6 * n) +
        a ^ 2 * n ^ 3 * (a - 4 * delta) +
        a * n ^ 2 * (a ^ 2 * n - 8 * delta ^ 2)) := by
    dsimp only [v2, d]
    rw [hb_eq]
    field_simp [ne_of_gt ha_pos, ne_of_gt hn_pos, ne_of_gt hn2_pos]
    ring
  rw [hidB]
  clear hidB
  have hd2_n2 : delta ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ (le_of_lt hdel_pos) (le_of_lt hdel_lt) 2
  have ha2n_8del2 : 0 ≤ a ^ 2 * n - 8 * delta ^ 2 := by
    have ha2_lb : 196 * n ^ 2 ≤ a ^ 2 := by
      have := pow_le_pow_left₀ (by positivity : 0 ≤ 14 * n) ha14 2
      linarith [show (14 * n) ^ 2 = 196 * n ^ 2 by ring]
    have h1 : 196 * n ^ 3 ≤ a ^ 2 * n := by
      have := mul_le_mul_of_nonneg_right ha2_lb (le_of_lt hn_pos)
      linarith [show 196 * n ^ 2 * n = 196 * n ^ 3 by ring]
    have h2 : 8 * n ^ 2 ≤ 196 * n ^ 3 := by nlinarith
    linarith
  have hb1 : 0 ≤ 2 * a ^ 2 * delta ^ 3 * (n - 3) := mul_nonneg (by positivity) (by linarith)
  have hb2 : 0 ≤ 8 * delta * n ^ 2 * (n - 3) := mul_nonneg (by positivity) (by linarith)
  have hb3 : 0 ≤ 4 * a * n ^ 3 * (n - 3) := mul_nonneg (by positivity) (by linarith)
  have hb4 : 0 < 24 * a * delta ^ 2 * n + 4 * a ^ 2 * delta * n ^ 2 + a ^ 3 * delta ^ 2 * n := by
    positivity
  have hb5 : 0 ≤ a ^ 3 * n ^ 2 * (delta ^ 2 - 6 * n) := mul_nonneg (by positivity) (by linarith)
  have hb6 : 0 ≤ a ^ 2 * n ^ 3 * (a - 4 * delta) := mul_nonneg (by positivity) (by linarith)
  have hb7 : 0 ≤ a * n ^ 2 * (a ^ 2 * n - 8 * delta ^ 2) := mul_nonneg (by positivity) ha2n_8del2
  exact mul_pos hn2_pos (by linarith)

private lemma mws_real_max_lt {a b n delta s k : ℕ}
    (hn : 6 ≤ n) (hb2 : 2 ≤ b) (ha1 : 1 ≤ a) (hdel2 : 2 ≤ delta) (hdel_lt_n : delta < n)
    (hdel_sq : 6 * n ≤ delta ^ 2) (ha14 : 14 * n ≤ a)
    (hs_def : s = n - delta) (hk_def : k = (delta * a) / n)
    (hk_lt_a : k < a) (hk_ab : k ≤ a * b) (hk_a2 : k ≤ a ^ 2)
    (hbm2_nat : b * (n - 2) = a + delta)
    (hs_lead : 2 * a + 3 * s + 6 * n ≤ s ^ 2) :
    max (((a : ℝ) + 1) ^ (n - 1) * ((b : ℝ) - 1)) ((a : ℝ) ^ (n - 1) * (b : ℝ)) <
      (multiWordShiftR a b k n : ℝ) := by
  have hbinet := multiWordShiftR_ge_rat_pow (a := a) (b := b) (k := k) (n := n)
    ha1 hk_ab hk_a2 (by omega)
  obtain ⟨lam, hlam_def⟩ : ∃ lam : ℝ,
      lam = (a : ℝ) + (k : ℝ) / (a : ℝ) - (k : ℝ) ^ 2 / (a : ℝ) ^ 3 := ⟨_, rfl⟩
  obtain ⟨d, hd_def⟩ : ∃ d : ℝ, d = (delta : ℝ) / (n : ℝ) := ⟨_, rfl⟩
  obtain ⟨lam0, hlam0_def⟩ : ∃ lam0 : ℝ, lam0 = (a : ℝ) + d - 2 / (a : ℝ) := ⟨_, rfl⟩
  rw [← hlam_def] at hbinet
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hk_lb_R : (delta : ℝ) * (a : ℝ) / (n : ℝ) - 1 < (k : ℝ) := by
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hn_pos]
    have : delta * a < k * n + n := by
      have hmod := Nat.div_add_mod (delta * a) n
      rw [Nat.mul_comm n ((delta * a) / n), ← hk_def] at hmod
      have hlt := Nat.mod_lt (delta * a) (by omega : 0 < n)
      omega
    have hcast : ((delta * a : ℕ) : ℝ) < ((k * n + n : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at hcast; linarith
  have hk_lt_aR : (k : ℝ) < (a : ℝ) := by exact_mod_cast hk_lt_a
  have hlam0_lt_lam : lam0 < lam := by
    rw [hlam0_def, hlam_def, hd_def]
    have h1 : (delta : ℝ) / (n : ℝ) - 1 / (a : ℝ) < (k : ℝ) / (a : ℝ) := by
      rw [div_sub_div _ _ (ne_of_gt hn_pos) (ne_of_gt ha_pos),
        div_lt_div_iff₀ (mul_pos hn_pos ha_pos) ha_pos]
      have hm := mul_lt_mul_of_pos_right hk_lb_R hn_pos
      have hsimp : ((delta : ℝ) * (a : ℝ) / (n : ℝ) - 1) * (n : ℝ) =
          (delta : ℝ) * (a : ℝ) - (n : ℝ) := by
        field_simp [ne_of_gt hn_pos]
      rw [hsimp] at hm
      nlinarith
    have h2 : (k : ℝ) ^ 2 / (a : ℝ) ^ 3 < 1 / (a : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) ha_pos]
      have hk2 : (k : ℝ) ^ 2 < (a : ℝ) ^ 2 :=
        pow_lt_pow_left₀ hk_lt_aR (Nat.cast_nonneg k) (by norm_num)
      nlinarith
    have h2_div : 2 / (a : ℝ) = 1 / (a : ℝ) + 1 / (a : ℝ) := by ring
    linarith
  have ha6_R : (6 : ℝ) ≤ (a : ℝ) := by
    have : 6 ≤ a := by omega
    exact_mod_cast this
  have hlam0_pos : 0 < lam0 := by
    rw [hlam0_def, hd_def]
    have hd_nn : 0 ≤ (delta : ℝ) / (n : ℝ) := by positivity
    have h2a : 2 / (a : ℝ) ≤ 1 := by rw [div_le_one ha_pos]; linarith
    linarith
  have hfac_lb : (a : ℝ) * ((b : ℝ) - d) ≤ ((a * b - k : ℕ) : ℝ) := by
    have hk_ub_R : (k : ℝ) ≤ (delta : ℝ) * (a : ℝ) / (n : ℝ) := by
      rw [le_div_iff₀ hn_pos]
      have : k * n ≤ delta * a := by rw [hk_def]; exact Nat.div_mul_le_self (delta * a) n
      exact_mod_cast this
    rw [Nat.cast_sub hk_ab]; push_cast; rw [hd_def]
    have : (delta : ℝ) * (a : ℝ) / (n : ℝ) = (a : ℝ) * ((delta : ℝ) / (n : ℝ)) := by ring
    linarith
  have hd_lt1 : d < 1 := by
    rw [hd_def, div_lt_one hn_pos]; exact_mod_cast hdel_lt_n
  have hb_sub_d_pos : 0 < (b : ℝ) - d := by
    have : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb2
    linarith
  have hbinet0 : (a : ℝ) * ((b : ℝ) - d) * lam0 ^ (n - 2) <
      (multiWordShiftR a b k n : ℝ) := by
    have hpow_lt : lam0 ^ (n - 2) < lam ^ (n - 2) :=
      pow_lt_pow_left₀ hlam0_lt_lam (le_of_lt hlam0_pos) (by omega)
    have hm1 : (a : ℝ) * ((b : ℝ) - d) * lam0 ^ (n - 2) <
        (a : ℝ) * ((b : ℝ) - d) * lam ^ (n - 2) :=
      mul_lt_mul_of_pos_left hpow_lt (mul_pos ha_pos hb_sub_d_pos)
    have hm2 : (a : ℝ) * ((b : ℝ) - d) * lam ^ (n - 2) ≤
        ((a * b - k : ℕ) : ℝ) * lam ^ (n - 2) :=
      mul_le_mul_of_nonneg_right hfac_lb (pow_nonneg (le_of_lt (lt_trans hlam0_pos hlam0_lt_lam)) _)
    exact lt_of_lt_of_le hm1 (hm2.trans hbinet)
  have hn6_R : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hb_eq_R : (b : ℝ) = ((a : ℝ) + (delta : ℝ)) / ((n : ℝ) - 2) := by
    rw [eq_div_iff (ne_of_gt hn2_pos), ← Nat.cast_two,
      ← Nat.cast_sub (show 2 ≤ n by omega), ← Nat.cast_mul, hbm2_nat, Nat.cast_add]
  have hm2_cast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub (show 2 ≤ n by omega), Nat.cast_two]
  have hs_cast : (s : ℝ) = (n : ℝ) - (delta : ℝ) := by
    rw [hs_def, Nat.cast_sub (le_of_lt hdel_lt_n)]
  apply max_lt
  · refine lt_trans ?_ hbinet0
    obtain ⟨u, hu_def⟩ : ∃ u : ℝ, u = (s : ℝ) / (n : ℝ) + 2 / (a : ℝ) := ⟨_, rfl⟩
    obtain ⟨w1, hw1_def⟩ : ∃ w1 : ℝ, w1 = u / ((a : ℝ) + 1) := ⟨_, rfl⟩
    have hu_eq : u = 1 - d + 2 / (a : ℝ) := by
      rw [hu_def, hd_def, hs_cast, sub_div, div_self (ne_of_gt hn_pos)]
    have hw1_nn : 0 ≤ w1 := by rw [hw1_def, hu_def]; positivity
    have hap1_pos : (0 : ℝ) < (a : ℝ) + 1 := add_pos ha_pos zero_lt_one
    have hap1_ne : (a : ℝ) + 1 ≠ 0 := ne_of_gt hap1_pos
    have hw1_le1 : w1 ≤ 1 := by
      rw [hw1_def, div_le_one hap1_pos, hu_eq]
      have hd_nn : 0 ≤ d := by rw [hd_def]; positivity
      have h2a : 2 / (a : ℝ) ≤ 1 := by rw [div_le_one ha_pos]; linarith
      linarith
    have hlam0_eq : lam0 = ((a : ℝ) + 1) * (1 - w1) := by
      rw [hw1_def, hlam0_def, hu_eq, mul_sub, mul_one, mul_div_cancel₀ _ hap1_ne]; ring
    rw [hlam0_eq, mul_pow]
    have hpow_n1 : ((a : ℝ) + 1) ^ (n - 1) = ((a : ℝ) + 1) ^ (n - 2) * ((a : ℝ) + 1) := by
      rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
    rw [hpow_n1]
    have hap1_pow : 0 < ((a : ℝ) + 1) ^ (n - 2) := pow_pos hap1_pos _
    suffices hA_rat : ((b : ℝ) - 1) * ((a : ℝ) + 1) <
        (a : ℝ) * ((b : ℝ) - d) * (1 - w1) ^ (n - 2) by
      have hm := mul_lt_mul_of_pos_left hA_rat hap1_pow
      linarith [show ((a : ℝ) + 1) ^ (n - 2) * (((b : ℝ) - 1) * ((a : ℝ) + 1)) =
        ((a : ℝ) + 1) ^ (n - 2) * ((a : ℝ) + 1) * ((b : ℝ) - 1) by ring,
        show ((a : ℝ) + 1) ^ (n - 2) * ((a : ℝ) * ((b : ℝ) - d) * (1 - w1) ^ (n - 2)) =
          (a : ℝ) * ((b : ℝ) - d) * (((a : ℝ) + 1) ^ (n - 2) * (1 - w1) ^ (n - 2)) by ring]
    have h1mw_pos : 0 < 1 + ((n - 2 : ℕ) : ℝ) * w1 := by positivity
    have hrhs_simp : ((a : ℝ) + 1) * (1 + ((n - 2 : ℕ) : ℝ) * w1) =
        (a : ℝ) + 1 + ((n : ℝ) - 2) * u := by
      rw [hm2_cast, hw1_def, mul_add, mul_one, ← mul_div_assoc, mul_comm ((a : ℝ) + 1),
        div_mul_cancel₀ _ hap1_ne]
    have hpolyA := mws_branchA_poly (a := (a : ℝ)) (b := (b : ℝ)) (n := (n : ℝ))
      (delta := (delta : ℝ)) (s := (s : ℝ)) hn6_R
      (by exact_mod_cast ha14) (by exact_mod_cast hdel2) (by exact_mod_cast hdel_lt_n)
      hs_cast hb_eq_R (by exact_mod_cast hs_lead)
    dsimp only at hpolyA
    rw [← hd_def, ← hu_def] at hpolyA
    have htel := telescoping_sub_pow_quad_lb_mws (n - 2) hw1_nn hw1_le1
    have hw1_le_ua : w1 ≤ u / (a : ℝ) := by
      rw [hw1_def]
      exact div_le_div_of_nonneg_left (by rw [hu_def]; positivity) ha_pos
        (le_add_of_nonneg_right zero_le_one)
    have hsq_le : w1 ^ 2 ≤ (u / (a : ℝ)) ^ 2 := pow_le_pow_left₀ hw1_nn hw1_le_ua 2
    have hquad_le : 1 - ((n : ℝ) - 2) * (((n : ℝ) - 2) + 1) / 2 * (u / (a : ℝ)) ^ 2 ≤
        (1 - w1) ^ (n - 2) * (1 + ((n - 2 : ℕ) : ℝ) * w1) := by
      refine le_trans ?_ htel
      rw [hm2_cast]
      have hcoef : 0 ≤ ((n : ℝ) - 2) * (((n : ℝ) - 2) + 1) / 2 := by positivity
      have := mul_le_mul_of_nonneg_left hsq_le hcoef
      linarith
    have hlt1 : ((b : ℝ) - 1) * ((a : ℝ) + 1) * (1 + ((n - 2 : ℕ) : ℝ) * w1) <
        (a : ℝ) * ((b : ℝ) - d) *
          (1 - ((n : ℝ) - 2) * (((n : ℝ) - 2) + 1) / 2 * (u / (a : ℝ)) ^ 2) := by
      rw [mul_assoc, hrhs_simp]; exact hpolyA
    have hlt2 := lt_of_lt_of_le hlt1
      (mul_le_mul_of_nonneg_left hquad_le (le_of_lt (mul_pos ha_pos hb_sub_d_pos)))
    have hrew : (a : ℝ) * ((b : ℝ) - d) *
          ((1 - w1) ^ (n - 2) * (1 + ((n - 2 : ℕ) : ℝ) * w1)) =
        ((a : ℝ) * ((b : ℝ) - d) * (1 - w1) ^ (n - 2)) *
          (1 + ((n - 2 : ℕ) : ℝ) * w1) := by ring
    rw [hrew] at hlt2
    exact lt_of_mul_lt_mul_right hlt2 (le_of_lt h1mw_pos)
  · refine lt_trans ?_ hbinet0
    obtain ⟨v2, hv2_def⟩ : ∃ v2 : ℝ, v2 = (d - 2 / (a : ℝ)) / (a : ℝ) := ⟨_, rfl⟩
    have hv2_nn : 0 ≤ v2 := by
      rw [hv2_def, hd_def]
      apply div_nonneg _ (le_of_lt ha_pos)
      rw [sub_nonneg, div_le_div_iff₀ ha_pos hn_pos]
      have hdel2_R : (2 : ℝ) ≤ (delta : ℝ) := by exact_mod_cast hdel2
      have ha14_R : 14 * (n : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha14
      nlinarith
    have hlam0_eq2 : lam0 = (a : ℝ) * (1 + v2) := by
      rw [hlam0_def, hv2_def, mul_add, mul_one, mul_div_cancel₀ _ (ne_of_gt ha_pos)]; ring
    rw [hlam0_eq2, mul_pow]
    have hpow_a : (a : ℝ) ^ (n - 1) = (a : ℝ) ^ (n - 2) * (a : ℝ) := by
      rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
    rw [hpow_a]
    have ha_pow_pos : 0 < (a : ℝ) ^ (n - 2) := pow_pos ha_pos _
    have h3t := one_add_pow_ge_three_term_mws (n - 2) hv2_nn
    rw [hm2_cast] at h3t
    have hpolyB := mws_branchB_poly (a := (a : ℝ)) (b := (b : ℝ)) (n := (n : ℝ))
      (delta := (delta : ℝ)) hn6_R (by exact_mod_cast ha14) (by exact_mod_cast hdel2)
      (by exact_mod_cast hdel_lt_n) (by exact_mod_cast hdel_sq) hb_eq_R
    dsimp only at hpolyB
    rw [← hd_def, ← hv2_def] at hpolyB
    have hB_rat : (b : ℝ) < ((b : ℝ) - d) * (1 + v2) ^ (n - 2) :=
      lt_of_lt_of_le hpolyB (mul_le_mul_of_nonneg_left h3t (le_of_lt hb_sub_d_pos))
    have hm := mul_lt_mul_of_pos_left hB_rat (mul_pos ha_pow_pos ha_pos)
    linarith [show (a : ℝ) ^ (n - 2) * (a : ℝ) * (b : ℝ) =
      ((a : ℝ) ^ (n - 2) * (a : ℝ)) * (b : ℝ) by ring,
      show ((a : ℝ) ^ (n - 2) * (a : ℝ)) * (((b : ℝ) - d) * (1 + v2) ^ (n - 2)) =
        (a : ℝ) * ((b : ℝ) - d) * ((a : ℝ) ^ (n - 2) * (1 + v2) ^ (n - 2)) by ring]

/-- **Wide Multi-Band Sub-Threshold Exceptional Windows (`q ≥ (b - 1)(n - 1) + ⌊√(2 b n)⌋ + 3 ⌊√n⌋`)**:
for every block length `n ≥ 6`, every band index `Nat.sqrt n + 2 ≤ b ≤ n / 2 - 1`, and every
alphabet size `q` satisfying
`(b - 1) * (n - 1) + Nat.sqrt (2 * b * n) + 3 * Nat.sqrt n ≤ q ≤ b * (n - 1) - 1`,
Blackburn's construction is strictly suboptimal (`blackburnBound n q < maxNonOverlappingCard q n`). -/
theorem maxNonOverlappingCard_gt_blackburnBound_of_sqrtBand {q n b : ℕ}
    (hn : 6 ≤ n) (hb_lo : Nat.sqrt n + 2 ≤ b) (hb_hi : b ≤ n / 2 - 1)
    (hq_lo : (b - 1) * (n - 1) + Nat.sqrt (2 * b * n) + 3 * Nat.sqrt n ≤ q)
    (hq_hi : q ≤ b * (n - 1) - 1) :
    blackburnBound n q < maxNonOverlappingCard q n := by
  have hb2 : 2 ≤ b := by omega
  by_cases hq_single : b * n - n / 2 ≤ q
  · exact maxNonOverlappingCard_gt_blackburnBound_of_band hn hb2 hb_hi hq_single hq_hi
  · have hq_lt : q < b * n - n / 2 := lt_of_not_ge hq_single
    obtain ⟨_hsn14, hdel2, hdel_lt_n, hdel_sq, ha14, hs_lead⟩ :=
      sqrtBand_lower_window_estimates hn hb_lo hb_hi hq_lo hq_lt
    have hq_subcycle : (b - 1) * n ≤ q := by
      have hb_le_s2bn : b ≤ Nat.sqrt (2 * b * n) := by
        apply Nat.le_sqrt.mpr
        have : 2 * b ≤ n := by omega
        nlinarith
      have hexp : (b - 1) * n = (b - 1) * (n - 1) + (b - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
      omega
    rw [blackburnBound_eq_max_of_subcycle (by omega) hb2 hq_subcycle hq_hi]
    obtain ⟨a, ha_def⟩ : ∃ a, a = q - b := ⟨q - b, rfl⟩
    obtain ⟨delta, hdel_def⟩ : ∃ delta, delta = b * (n - 1) - q := ⟨b * (n - 1) - q, rfl⟩
    obtain ⟨s, hs_def⟩ : ∃ s, s = n - delta := ⟨n - delta, rfl⟩
    obtain ⟨k, hk_def⟩ : ∃ k, k = (delta * a) / n := ⟨(delta * a) / n, rfl⟩
    have hdel2' : 2 ≤ delta := by rw [hdel_def]; exact hdel2
    have hdel_lt_n' : delta < n := by rw [hdel_def]; exact hdel_lt_n
    have hdel_sq' : 6 * n ≤ delta ^ 2 := by rw [hdel_def]; exact hdel_sq
    have ha14' : 14 * n ≤ a := by rw [ha_def]; exact ha14
    have hs_lead' : 2 * a + 3 * s + 6 * n ≤ s ^ 2 := by
      rw [ha_def, hs_def, hdel_def]; exact hs_lead
    have ha1 : 1 ≤ a := by omega
    have hb1 : 1 ≤ b := by omega
    have hk_lt_a : k < a := by
      rw [hk_def, Nat.div_lt_iff_lt_mul (by omega : 0 < n), Nat.mul_comm a n]
      exact (Nat.mul_lt_mul_right (by omega : 0 < a)).mpr hdel_lt_n'
    have hk_ab : k ≤ a * b :=
      le_trans (le_of_lt hk_lt_a) (Nat.le_mul_of_pos_right a (by omega))
    have hk_a2 : k ≤ a ^ 2 := by
      rw [sq]; exact le_trans (le_of_lt hk_lt_a) (Nat.le_mul_of_pos_right a (by omega))
    have hbq : b ≤ q := by
      have : 1 * n ≤ (b - 1) * n := Nat.mul_le_mul_right n (by omega)
      omega
    have hqa : a + b = q := by omega
    have hbm2_nat : b * (n - 2) = a + delta := by
      have hpos_bn1 : 1 ≤ b * (n - 1) := Nat.mul_pos (by omega) (by omega)
      have hq_le : q ≤ b * (n - 1) := by omega
      have hbn : b * (n - 1) = b * (n - 2) + b := by
        conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, Nat.mul_add, Nat.mul_one]
      omega
    obtain ⟨C, hC, hcard⟩ := exists_code_of_feasibleProfile (by omega : 2 ≤ n)
      (hqa ▸ multiWordShiftProfile a b k n ha1 hb1 hk_ab (by omega))
    refine lt_of_lt_of_le ?_ (card_le_maxNonOverlappingCard hC)
    have hcast_gen : ∀ (q' : ℕ) (h : a + b = q'),
        (h ▸ multiWordShiftProfile a b k n ha1 hb1 hk_ab (by omega)).size =
        (multiWordShiftProfile a b k n ha1 hb1 hk_ab (by omega)).size := by
      rintro _ rfl; rfl
    rw [hcard, hcast_gen q hqa, size_multiWordShiftProfile]
    have hsub_qb : q - b + 1 = a + 1 := by omega
    have hqb_a : q - b = a := ha_def.symm
    rw [hsub_qb, hqb_a]
    have hreal := mws_real_max_lt hn hb2 ha1 hdel2' hdel_lt_n' hdel_sq' ha14'
      hs_def hk_def hk_lt_a hk_ab hk_a2 hbm2_nat hs_lead'
    have hcast_lhs :
        ((max ((a + 1) ^ (n - 1) * (b - 1)) (a ^ (n - 1) * b) : ℕ) : ℝ) =
          max (((a : ℝ) + 1) ^ (n - 1) * ((b : ℝ) - 1)) ((a : ℝ) ^ (n - 1) * (b : ℝ)) := by
      rw [Nat.cast_max]; push_cast [Nat.cast_sub hb1]; rfl
    rw [← hcast_lhs] at hreal
    exact_mod_cast hreal

end TruthMines.NonOverlappingCodes
