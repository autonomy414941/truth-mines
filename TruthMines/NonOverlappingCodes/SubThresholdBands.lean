/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TruthMines.NonOverlappingCodes.ExactAlphabetThreshold

/-!
# Sub-Threshold Multi-Band Dichotomy for Chee's Open Problem 2

Open Problem 2 of Yeow Meng Chee (*"A Proof of Blackburn's Conjecture on Non-Overlapping Codes"*,
`arXiv:2611.28776`, Section IV) asks to determine all pairs `(q, n)` with `S_n(q) > B_n(q)`.
While `ExactAlphabetThreshold.lean` proved that no exceptions exist for `q ≥ q_0(n)`
(`q_0(n) = n * (⌊n/2⌋ - 2) + ⌈n/2⌉ + 1` for `n ≥ 5`), the regime `2 ≤ q < q_0(n)` exhibits an
alternating multi-band phase structure governed by the skew transition thresholds `q = b * (n - 1)`:

1. **Complete Initial Exceptional Band (`maxNonOverlappingCard_gt_blackburnBound_of_le_sub_two`)**:
   for every `n ≥ 5` and every `2 ≤ q ≤ n - 2`, `B_n(q) < S_n(q)`.
2. **Universal Multi-Band Exceptional Windows (`maxNonOverlappingCard_gt_blackburnBound_of_band`)**:
   for every `n ≥ 6`, every band index `2 ≤ b ≤ n / 2 - 1`, and every alphabet size `q` in
   `[b * n - n / 2, b * (n - 1) - 1]`, `B_n(q) < S_n(q)`. (While the upper endpoint
   `b * (n - 1) - 1` meets the `b`-th plateau below, the lower endpoint `b * n - n / 2` is a
   sufficient single-word-shift window rather than always sharp: for instance, `b = 2` gives
   `[14, 15]` at `n = 9` and `[15, 17]` at `n = 10`, whereas `q = 13` and `q = 14` are also
   exceptional at `n = 9` and `n = 10`, respectively.)
3. **Universal Sub-Threshold Blackburn Plateaus (`maxNonOverlappingCard_eq_blackburnBound_of_plateau`)**:
   for every `n ≥ 6`, every `1 ≤ b ≤ n / 2 - 2`, and every alphabet size `q` in
   `[b * (n - 1), min (b * (n + 1)) ((b + 1) * (n - 2) - 1)]`, we have `q < q_0(n)` and yet
   `S_n(q) = B_n(q)` holds (including `q = n - 1, n, n + 1` at `b = 1`, proving sharpness of the
   initial exceptional band `[2, n - 2]`).
4. **Two-Sided Quadratic Cardinality Bounds (`card_exceptionalAlphabets_bounds`)**:
   the exceptional set `ℰ_n = {q ≥ 2 : S_n(q) > B_n(q)}` satisfies explicit lower and upper
   inequalities of quadratic order: `n^2 / 8 + O(n) ≤ |ℰ_n| ≤ 7 n^2 / 24 + O(n)`.
-/

namespace TruthMines.NonOverlappingCodes

open scoped BigOperators

/-! ### 1. Complete Initial Exceptional Band `2 ≤ q ≤ n - 2` -/

private lemma pow_succ_ge_two_term_nat (s m : ℕ) (hm : 1 ≤ m) :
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

/-- For every `n ≥ 2` and `2 ≤ q ≤ n - 1`, Blackburn's bound is attained at `s = q - 1` (`r = 1`),
giving `blackburnBound n q = (q - 1) ^ (n - 1)`. -/
theorem blackburnBound_eq_of_le_sub_one {q n : ℕ} (hn : 2 ≤ n) (hq2 : 2 ≤ q) (hqn : q ≤ n - 1) :
    blackburnBound n q = (q - 1) ^ (n - 1) := by
  apply le_antisymm
  · rw [blackburnBound_le_iff]
    intro s hs1 hsq
    have hstep : ∀ d : ℕ, s + d ≤ q - 1 →
        s ^ (n - 1) * (q - s) ≤ (s + d) ^ (n - 1) * (q - (s + d)) := by
      intro d
      induction' d with d ih
      · intro _; simp
      · intro hsd
        refine (ih (by omega)).trans ?_
        set u : ℕ := s + d
        have hu1 : 1 ≤ u := by dsimp [u]; omega
        have huq : u + 1 ≤ q - 1 := by dsimp [u]; omega
        have hm1 : 1 ≤ n - 1 := by omega
        have hbinom := pow_succ_ge_two_term_nat u (n - 1) hm1
        have hmul := Nat.mul_le_mul_right (q - (u + 1)) hbinom
        have hrem : u * 1 ≤ (n - 1) * (q - (u + 1)) := by
          have hqu : 1 ≤ q - (u + 1) := by omega
          calc
            u * 1 ≤ (n - 1) * 1 := Nat.mul_le_mul_right 1 (by omega)
            _ ≤ (n - 1) * (q - (u + 1)) := Nat.mul_le_mul_left (n - 1) hqu
        have hpow_split : u ^ (n - 1) = u ^ (n - 1 - 1) * u := by
          obtain ⟨j, hj⟩ : ∃ j, n - 1 = j + 1 := ⟨n - 2, by omega⟩
          rw [hj, Nat.add_sub_cancel, pow_succ]
        have hq_split : q - u = (q - (u + 1)) + 1 := by omega
        calc
          u ^ (n - 1) * (q - u)
            = u ^ (n - 1) * (q - (u + 1)) + u ^ (n - 1 - 1) * (u * 1) := by
                rw [hq_split, Nat.mul_add, Nat.mul_one, hpow_split]; ring
          _ ≤ u ^ (n - 1) * (q - (u + 1)) + u ^ (n - 1 - 1) * ((n - 1) * (q - (u + 1))) :=
                Nat.add_le_add_left (Nat.mul_le_mul_left _ hrem) _
          _ = (u ^ (n - 1) + (n - 1) * u ^ (n - 1 - 1)) * (q - (u + 1)) := by ring
          _ ≤ (u + 1) ^ (n - 1) * (q - (u + 1)) := hmul
    have hfin := hstep (q - 1 - s) (by omega)
    have hadd : s + (q - 1 - s) = q - 1 := by omega
    have hsub1 : q - (q - 1) = 1 := by omega
    rw [hadd, hsub1, Nat.mul_one] at hfin
    exact hfin
  · have hsub1 : q - (q - 1) = 1 := by omega
    simpa [hsub1] using le_blackburnBound n q (q - 1) (by omega) (by omega)

private lemma singleWordShiftR_one_pos (a k : ℕ) (ha : 1 ≤ a) (hk : 3 ≤ k) :
    1 ≤ singleWordShiftR a 1 k := by
  induction' k with k ih
  · omega
  · by_cases hk3 : k + 1 = 3
    · have hk2 : k = 2 := by omega
      subst hk2
      change 1 ≤ a * (a * 1 - 1) + 1
      omega
    · have hk_ge3 : 3 ≤ k := by omega
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
      change 1 ≤ a * singleWordShiftR a 1 (m + 2) + singleWordShiftR a 1 (m + 1)
      have hprev := ih hk_ge3
      have hmul : 1 ≤ a * singleWordShiftR a 1 (m + 2) := by
        simpa using Nat.mul_le_mul ha hprev
      omega

private lemma singleWordShiftR_one_ge_base (a k : ℕ) (ha : 1 ≤ a) (hk : 3 ≤ k) :
    (a : ℤ) ^ (k - 1) - (a : ℤ) ^ (k - 2) + 1 ≤ (singleWordShiftR a 1 k : ℤ) := by
  induction' k with k ih
  · omega
  · by_cases hk3 : k + 1 = 3
    · have hk2 : k = 2 := by omega
      subst hk2
      dsimp [singleWordShiftR]
      have ha1 : 1 ≤ a * 1 := by omega
      zify [ha1]; ring_nf; linarith
    · by_cases hk4 : k + 1 = 4
      · have hk3' : k = 3 := by omega
        subst hk3'
        dsimp [singleWordShiftR]
        have ha1 : 1 ≤ a * 1 := by omega
        zify [ha1]
        have : (a : ℤ) * ((a : ℤ) * ((a : ℤ) * 1 - 1) + 1) + ((a : ℤ) * 1 - 1) -
            ((a : ℤ) ^ 3 - (a : ℤ) ^ 2 + 1) = 2 * (a : ℤ) - 2 := by ring
        linarith
      · have hk_ge4 : 4 ≤ k := by omega
        obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
        change (a : ℤ) ^ (m + 2) - (a : ℤ) ^ (m + 1) + 1 ≤
          ((a * singleWordShiftR a 1 (m + 2) + singleWordShiftR a 1 (m + 1) : ℕ) : ℤ)
        push_cast
        have hprev := ih (by omega)
        simp only [Nat.add_sub_cancel] at hprev
        have hpos1 : (1 : ℤ) ≤ (singleWordShiftR a 1 (m + 1) : ℤ) := by
          exact_mod_cast singleWordShiftR_one_pos a (m + 1) ha (by omega)
        have hmul : (a : ℤ) * ((a : ℤ) ^ (m + 1) - (a : ℤ) ^ m + 1) ≤
            (a : ℤ) * (singleWordShiftR a 1 (m + 2) : ℤ) :=
          mul_le_mul_of_nonneg_left (by simpa [show m + 2 - 1 = m + 1 by omega] using hprev)
            (by positivity)
        have hpow1 : (a : ℤ) ^ (m + 2) = (a : ℤ) * (a : ℤ) ^ (m + 1) := by rw [pow_succ]; ring
        have hpow2 : (a : ℤ) ^ (m + 1) = (a : ℤ) * (a : ℤ) ^ m := by rw [pow_succ]; ring
        linarith

private lemma singleWordShiftR_one_diff_ge (a s : ℕ) (ha : 1 ≤ a) (hs : 5 ≤ s) :
    ((a : ℤ) * ((s : ℤ) - 2 - (a : ℤ)) - ((s : ℤ) - 3)) * (a : ℤ) ^ (s - 4) + 1 ≤
      (singleWordShiftR a 1 s : ℤ) - (a : ℤ) ^ (s - 1) := by
  induction' s with s ih
  · omega
  · by_cases hs5 : s + 1 = 5
    · have hs4 : s = 4 := by omega
      subst hs4
      dsimp [singleWordShiftR]
      have ha1 : 1 ≤ a * 1 := by omega
      zify [ha1]; ring_nf; linarith
    · have hs_ge5 : 5 ≤ s := by omega
      obtain ⟨m, rfl⟩ : ∃ m, s = m + 3 := ⟨s - 3, by omega⟩
      have hih := ih hs_ge5
      have hbase := singleWordShiftR_one_ge_base a (m + 2) ha (by omega)
      change ((a : ℤ) * (((m + 4 : ℕ) : ℤ) - 2 - (a : ℤ)) - (((m + 4 : ℕ) : ℤ) - 3)) *
          (a : ℤ) ^ m + 1 ≤
        ((a * singleWordShiftR a 1 (m + 3) + singleWordShiftR a 1 (m + 2) : ℕ) : ℤ) -
          (a : ℤ) ^ (m + 3)
      push_cast
      have hsub1 : m + 3 - 4 = m - 1 := by omega
      have hsub2 : m + 3 - 1 = m + 2 := by omega
      have hsub3 : m + 2 - 1 = m + 1 := by omega
      have hsub4 : m + 2 - 2 = m := by omega
      rw [hsub1, hsub2] at hih
      rw [hsub3, hsub4] at hbase
      have hm1 : m = (m - 1) + 1 := by omega
      have hmul : (a : ℤ) *
            (((a : ℤ) * (((m + 3 : ℕ) : ℤ) - 2 - (a : ℤ)) - (((m + 3 : ℕ) : ℤ) - 3)) *
              (a : ℤ) ^ (m - 1) + 1) ≤
          (a : ℤ) * ((singleWordShiftR a 1 (m + 3) : ℤ) - (a : ℤ) ^ (m + 2)) :=
        mul_le_mul_of_nonneg_left hih (by positivity)
      push_cast at hmul
      have hpow_m : (a : ℤ) ^ m = (a : ℤ) * (a : ℤ) ^ (m - 1) := by
        conv_lhs => rw [hm1, pow_succ]
        ring
      have hpow_m1 : (a : ℤ) ^ (m + 1) = (a : ℤ) * (a : ℤ) ^ m := by rw [pow_succ]; ring
      have hpow_m3 : (a : ℤ) ^ (m + 3) = (a : ℤ) * (a : ℤ) ^ (m + 2) := by rw [pow_succ]; ring
      have haZ : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha
      have hmul_eq :
          (a : ℤ) * (((a : ℤ) * ((m : ℤ) + 3 - 2 - (a : ℤ)) - ((m : ℤ) + 3 - 3)) *
            (a : ℤ) ^ (m - 1) + 1) =
          ((a : ℤ) * ((m : ℤ) + 1 - (a : ℤ)) - (m : ℤ)) * ((a : ℤ) * (a : ℤ) ^ (m - 1)) +
            (a : ℤ) := by ring
      rw [hmul_eq, ← hpow_m] at hmul
      rw [hpow_m1] at hbase
      rw [hpow_m3]
      have hid :
          ((a : ℤ) * ((m : ℤ) + 4 - 2 - (a : ℤ)) - ((m : ℤ) + 4 - 3)) * (a : ℤ) ^ m + 1 +
            (a : ℤ) =
          (((a : ℤ) * ((m : ℤ) + 1 - (a : ℤ)) - (m : ℤ)) * (a : ℤ) ^ m + (a : ℤ)) +
            ((a : ℤ) * (a : ℤ) ^ m - (a : ℤ) ^ m + 1) := by ring
      linarith

/-- **Complete Initial Exceptional Band (`2 ≤ q ≤ n - 2`)**:
for every block length `n ≥ 5` and every alphabet size `2 ≤ q ≤ n - 2`, Blackburn's construction
is strictly suboptimal (`blackburnBound n q < maxNonOverlappingCard q n`). -/
theorem maxNonOverlappingCard_gt_blackburnBound_of_le_sub_two {q n : ℕ}
    (hn : 5 ≤ n) (hq2 : 2 ≤ q) (hqn : q ≤ n - 2) :
    blackburnBound n q < maxNonOverlappingCard q n := by
  rw [blackburnBound_eq_of_le_sub_one (by omega) hq2 (by omega)]
  set a : ℕ := q - 1
  have ha1 : 1 ≤ a := by dsimp [a]; omega
  have hqa : a + 1 = q := by dsimp [a]; omega
  obtain ⟨C, hC, hcard⟩ := exists_code_of_feasibleProfile (by omega : 2 ≤ n)
    (hqa ▸ singleWordShiftProfile a 1 n ha1 (le_refl 1) (by omega))
  refine lt_of_lt_of_le ?_ (card_le_maxNonOverlappingCard hC)
  have hcast_gen : ∀ (q' : ℕ) (h : a + 1 = q'),
      (h ▸ singleWordShiftProfile a 1 n ha1 (le_refl 1) (by omega)).size =
      (singleWordShiftProfile a 1 n ha1 (le_refl 1) (by omega)).size := by
    rintro _ rfl; rfl
  rw [hcard, hcast_gen q hqa, size_singleWordShiftProfile]
  have hdiff := singleWordShiftR_one_diff_ge a n ha1 hn
  have hna : a + 3 ≤ n := by dsimp [a]; omega
  have hcoeff_ge : (0 : ℤ) ≤ (a : ℤ) * ((n : ℤ) - 2 - (a : ℤ)) - ((n : ℤ) - 3) := by
    have haZ : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha1
    have hnaZ : (a : ℤ) + 3 ≤ (n : ℤ) := by exact_mod_cast hna
    have hdecomp : (a : ℤ) * ((n : ℤ) - 2 - (a : ℤ)) - ((n : ℤ) - 3) =
        ((a : ℤ) - 1) * ((n : ℤ) - (a : ℤ) - 3) := by ring
    rw [hdecomp]
    exact mul_nonneg (by linarith) (by linarith)
  have hterm_nn : (0 : ℤ) ≤
      ((a : ℤ) * ((n : ℤ) - 2 - (a : ℤ)) - ((n : ℤ) - 3)) * (a : ℤ) ^ (n - 4) :=
    mul_nonneg hcoeff_ge (pow_nonneg (by positivity) _)
  have hgtZ : ((a ^ (n - 1) : ℕ) : ℤ) < (singleWordShiftR a 1 n : ℤ) := by
    push_cast; linarith
  exact_mod_cast hgtZ

/-! ### 2. Universal Multi-Band Exceptional Windows `[b * n - n / 2, b * (n - 1) - 1]` -/

private lemma one_sub_pow_ge_four_term {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) (m : ℕ) :
    1 - (m : ℝ) * x + (m : ℝ) * ((m : ℝ) - 1) / 2 * x ^ 2 -
      (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / 6 * x ^ 3 ≤ (1 - x) ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; simp
    · by_cases hk1 : k = 1
      · subst hk1; push_cast; ring_nf; nlinarith
      · have hk2 : (2 : ℝ) ≤ (k : ℝ) := by
          have : 2 ≤ k := by omega
          exact_mod_cast this
        have hmul : (1 - x) *
              (1 - (k : ℝ) * x + (k : ℝ) * ((k : ℝ) - 1) / 2 * x ^ 2 -
                (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / 6 * x ^ 3) ≤
            (1 - x) * (1 - x) ^ k :=
          mul_le_mul_of_nonneg_left ih (by linarith)
        have hrhs : (1 - x) * (1 - x) ^ k = (1 - x) ^ (k + 1) := by rw [pow_succ]; ring
        rw [hrhs] at hmul
        refine le_trans ?_ hmul
        push_cast
        suffices hrem : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / 6 * x ^ 4 by
          linarith [show (1 - x) *
                (1 - (k : ℝ) * x + (k : ℝ) * ((k : ℝ) - 1) / 2 * x ^ 2 -
                  (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / 6 * x ^ 3) -
              (1 - ((k : ℝ) + 1) * x + ((k : ℝ) + 1) * ((k : ℝ) + 1 - 1) / 2 * x ^ 2 -
                ((k : ℝ) + 1) * ((k : ℝ) + 1 - 1) * ((k : ℝ) + 1 - 2) / 6 * x ^ 3) =
            (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / 6 * x ^ 4 by ring]
        have h1 : 0 ≤ (k : ℝ) - 1 := by linarith
        have h2 : 0 ≤ (k : ℝ) - 2 := by linarith
        positivity

/-- Across every exceptional band window `b * n - n / 2 ≤ q ≤ b * (n - 1) - 1`
(`n ≥ 6`, `2 ≤ b ≤ n / 2 - 1`), Blackburn's bound is attained at `s = q - b` (`r = b`). -/
theorem blackburnBound_eq_of_band {q n b : ℕ} (hn : 6 ≤ n) (hb2 : 2 ≤ b)
    (hb_hi : b ≤ n / 2 - 1) (hq_lo : b * n - n / 2 ≤ q) (hq_hi : q ≤ b * (n - 1) - 1) :
    blackburnBound n q = (q - b) ^ (n - 1) * b := by
  have hqb : b + 4 ≤ q := by
    have hbn : 2 * n ≤ b * n := Nat.mul_le_mul_right n hb2
    omega
  apply le_antisymm
  · rw [blackburnBound_le_iff]
    intro s hs1 hsq
    by_cases hs_le : s ≤ q - b
    · have hstep : ∀ d : ℕ, s + d ≤ q - b →
          s ^ (n - 1) * (q - s) ≤ (s + d) ^ (n - 1) * (q - (s + d)) := by
        intro d
        induction' d with d ih
        · intro _; simp
        · intro hsd
          refine (ih (by omega)).trans ?_
          set u : ℕ := s + d
          have hbinom := pow_succ_ge_two_term_nat u (n - 1) (by omega)
          have hmul := Nat.mul_le_mul_right (q - (u + 1)) hbinom
          have hrem : u ≤ (n - 1) * (q - (u + 1)) := by
            have hqu : b ≤ q - (u + 1) := by dsimp [u]; omega
            have h1 : b * (n - 1) ≤ (q - (u + 1)) * (n - 1) := Nat.mul_le_mul_right (n - 1) hqu
            have h2 : u < q := by dsimp [u]; omega
            have h3 : q < b * (n - 1) := by
              have : 1 ≤ b * (n - 1) := Nat.mul_pos (by omega) (by omega)
              omega
            nlinarith
          have hpow_split : u ^ (n - 1) = u ^ (n - 1 - 1) * u := by
            obtain ⟨j, hj⟩ : ∃ j, n - 1 = j + 1 := ⟨n - 2, by omega⟩
            rw [hj, Nat.add_sub_cancel, pow_succ]
          have hq_split : q - u = (q - (u + 1)) + 1 := by dsimp [u]; omega
          calc
            u ^ (n - 1) * (q - u)
              = u ^ (n - 1) * (q - (u + 1)) + u ^ (n - 1 - 1) * u := by
                  rw [hq_split, Nat.mul_add, Nat.mul_one, hpow_split]
            _ ≤ u ^ (n - 1) * (q - (u + 1)) + u ^ (n - 1 - 1) * ((n - 1) * (q - (u + 1))) :=
                  Nat.add_le_add_left (Nat.mul_le_mul_left _ hrem) _
            _ = (u ^ (n - 1) + (n - 1) * u ^ (n - 1 - 1)) * (q - (u + 1)) := by ring
            _ ≤ (u + 1) ^ (n - 1) * (q - (u + 1)) := hmul
      have hfin := hstep (q - b - s) (by omega)
      have hadd : s + (q - b - s) = q - b := by omega
      have hsubb : q - (q - b) = b := by omega
      rw [hadd, hsubb] at hfin
      exact hfin
    · -- Downward monotonicity for `s > q - b` (`1 ≤ r = q - s ≤ b - 1`):
      have hgt : q - b < s := by omega
      have hdown : ∀ k : ℕ, k ≤ b - 1 →
          (q - (b - k)) ^ (n - 1) * (b - k) ≤ (q - b) ^ (n - 1) * b := by
        intro k
        induction' k with k ih
        · intro _; simp
        · intro hk
          refine le_trans ?_ (ih (by omega))
          set r : ℕ := b - (k + 1)
          have hr1 : 1 ≤ r := by dsimp [r]; omega
          have hrb : r + 1 ≤ b := by dsimp [r]; omega
          have hsub_eq : b - k = r + 1 := by dsimp [r]; omega
          rw [hsub_eq]
          -- Show `(q - r)^(n - 1) * r ≤ (q - r - 1)^(n - 1) * (r + 1)` over `ℝ`
          suffices hreal : ((q - r : ℕ) : ℝ) ^ (n - 1) * (r : ℝ) ≤
              ((q - (r + 1) : ℕ) : ℝ) ^ (n - 1) * ((r + 1 : ℕ) : ℝ) by
            exact_mod_cast hreal
          set D : ℝ := ((q - r : ℕ) : ℝ)
          set D0 : ℝ := ((q - b + 1 : ℕ) : ℝ)
          have hqr_ge : q - b + 1 ≤ q - r := by omega
          have hD0_pos : (2 : ℝ) ≤ D0 := by
            dsimp [D0]
            have : 2 ≤ q - b + 1 := by omega
            exact_mod_cast this
          have hD_ge_D0 : D0 ≤ D := by
            dsimp [D, D0]; exact_mod_cast hqr_ge
          have hD_pos : 0 < D := by linarith
          have hsub_D : ((q - (r + 1) : ℕ) : ℝ) = D * (1 - 1 / D) := by
            have h1 : ((q - (r + 1) : ℕ) : ℝ) = D - 1 := by
              dsimp [D]
              have hle1 : r + 1 ≤ q := by omega
              have hle2 : r ≤ q := by omega
              rw [Nat.cast_sub hle1, Nat.cast_sub hle2]; push_cast; ring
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
          -- Reduce from `(r + 1, D)` to `(b, D0)` by monotonicity:
          have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
          have hrb_R : (r : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hrb
          have h1 : 1 - 1 / ((r : ℝ) + 1) ≤ 1 - 1 / (b : ℝ) := by
            have : 1 / (b : ℝ) ≤ 1 / ((r : ℝ) + 1) :=
              one_div_le_one_div_of_le hr_pos hrb_R
            linarith
          have h2 : (1 - 1 / D0) ^ (n - 1) ≤ (1 - 1 / D) ^ (n - 1) := by
            apply pow_le_pow_left₀
            · have : 1 / D0 ≤ 1 := by rw [div_le_one (by linarith)]; linarith
              linarith
            · have : 1 / D ≤ 1 / D0 := one_div_le_one_div_of_le (by linarith) hD_ge_D0
              linarith
          refine h1.trans (le_trans ?_ h2)
          -- Apply 4-term alternating binomial bound at `x = 1 / D0`:
          set m : ℕ := n - 1
          have hx0 : 0 ≤ 1 / D0 := by positivity
          have hx1 : 1 / D0 ≤ 1 := by rw [div_le_one (by linarith)]; linarith
          have hfour := one_sub_pow_ge_four_term hx0 hx1 m
          refine le_trans ?_ hfour
          suffices hpoly : 0 ≤ 6 * D0 ^ 3 - (b : ℝ) *
              (6 * (m : ℝ) * D0 ^ 2 - 3 * (m : ℝ) * ((m : ℝ) - 1) * D0 +
                (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2)) by
            have hden : 0 < 6 * (b : ℝ) * D0 ^ 3 := by positivity
            rw [ ← sub_nonneg ]
            have heq : (1 - (m : ℝ) * (1 / D0) + (m : ℝ) * ((m : ℝ) - 1) / 2 * (1 / D0) ^ 2 -
                  (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / 6 * (1 / D0) ^ 3) -
                (1 - 1 / (b : ℝ)) =
              (6 * D0 ^ 3 - (b : ℝ) *
                (6 * (m : ℝ) * D0 ^ 2 - 3 * (m : ℝ) * ((m : ℝ) - 1) * D0 +
                  (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2))) /
                (6 * (b : ℝ) * D0 ^ 3) := by
              field_simp [ne_of_gt hb_pos, show D0 ≠ 0 by linarith]
              ring
            rw [heq]
            exact div_nonneg hpoly (le_of_lt hden)
          -- Decompose into nonnegative coordinates `(w, v, d)`:
          set w : ℝ := ((b - 2 : ℕ) : ℝ)
          set v : ℝ := ((n / 2 - 1 - b : ℕ) : ℝ)
          set d : ℝ := ((q - (b * n - n / 2) : ℕ) : ℝ)
          have hw : 0 ≤ w := Nat.cast_nonneg _
          have hv : 0 ≤ v := Nat.cast_nonneg _
          have hd : 0 ≤ d := Nat.cast_nonneg _
          have hb_eq : (b : ℝ) = 2 + w := by
            dsimp [w]; rw [Nat.cast_sub hb2]; push_cast; ring
          have hhalf_eq : ((n / 2 : ℕ) : ℝ) = (b : ℝ) + 1 + v := by
            dsimp [v]
            have hle1 : b ≤ n / 2 - 1 := hb_hi
            have hle2 : 1 ≤ n / 2 := by omega
            rw [Nat.cast_sub hle1, Nat.cast_sub hle2]; push_cast; ring
          have hD0_eq : D0 = (b : ℝ) * ((n : ℝ) - 1) - ((n / 2 : ℕ) : ℝ) + 1 + d := by
            dsimp [D0, d]
            have hbn_ge : n / 2 ≤ b * n := by
              have : 2 * n ≤ b * n := Nat.mul_le_mul_right n hb2
              omega
            rw [Nat.cast_add, Nat.cast_sub (by omega : b ≤ q), Nat.cast_sub hq_lo,
              Nat.cast_sub hbn_ge]
            push_cast; ring
          have hm_eq : (m : ℝ) = (n : ℝ) - 1 := by
            dsimp [m]; rw [Nat.cast_sub (by omega)]; push_cast; rfl
          by_cases hpar : n % 2 = 0
          · have hn_eq : (n : ℝ) = 2 * ((n / 2 : ℕ) : ℝ) := by
              have : n = 2 * (n / 2) := by omega
              conv_lhs => rw [this]
              push_cast; ring
            rw [hD0_eq, hm_eq, hn_eq, hhalf_eq, hb_eq]
            have hid : 6 * ((2 + w) * (2 * (2 + w + 1 + v) - 1) - (2 + w + 1 + v) + 1 + d) ^ 3 -
                (2 + w) * (6 * (2 * (2 + w + 1 + v) - 1) *
                    ((2 + w) * (2 * (2 + w + 1 + v) - 1) - (2 + w + 1 + v) + 1 + d) ^ 2 -
                  3 * (2 * (2 + w + 1 + v) - 1) * ((2 * (2 + w + 1 + v) - 1) - 1) *
                    ((2 + w) * (2 * (2 + w + 1 + v) - 1) - (2 + w + 1 + v) + 1 + d) +
                  (2 * (2 + w + 1 + v) - 1) * ((2 * (2 + w + 1 + v) - 1) - 1) *
                    ((2 * (2 + w + 1 + v) - 1) - 2)) =
                (24 : ℝ) * w ^ 4 * d + (4 : ℝ) * w ^ 4 + (48 : ℝ) * w ^ 3 * v * d +
                (12 : ℝ) * w ^ 3 * v + (180 : ℝ) * w ^ 3 * d + (32 : ℝ) * w ^ 3 +
                (24 : ℝ) * w ^ 2 * v ^ 2 * d + (12 : ℝ) * w ^ 2 * v ^ 2 +
                (240 : ℝ) * w ^ 2 * v * d + (66 : ℝ) * w ^ 2 * v +
                (24 : ℝ) * w ^ 2 * d ^ 2 + (510 : ℝ) * w ^ 2 * d + (98 : ℝ) * w ^ 2 +
                (4 : ℝ) * w * v ^ 3 + (60 : ℝ) * w * v ^ 2 * d + (36 : ℝ) * w * v ^ 2 +
                (24 : ℝ) * w * v * d ^ 2 + (402 : ℝ) * w * v * d + (122 : ℝ) * w * v +
                (90 : ℝ) * w * d ^ 2 + (648 : ℝ) * w * d + (136 : ℝ) * w +
                (2 : ℝ) * v ^ 3 + (42 : ℝ) * v ^ 2 * d + (24 : ℝ) * v ^ 2 +
                (30 : ℝ) * v * d ^ 2 + (228 : ℝ) * v * d + (76 : ℝ) * v +
                (6 : ℝ) * d ^ 3 + (84 : ℝ) * d ^ 2 + (312 : ℝ) * d + (72 : ℝ) := by ring
            rw [hid]; positivity
          · have hn_eq : (n : ℝ) = 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
              have : n = 2 * (n / 2) + 1 := by omega
              conv_lhs => rw [this]
              push_cast; ring
            rw [hD0_eq, hm_eq, hn_eq, hhalf_eq, hb_eq]
            have hid : 6 * ((2 + w) * (2 * (2 + w + 1 + v) + 1 - 1) - (2 + w + 1 + v) + 1 + d) ^ 3 -
                (2 + w) * (6 * (2 * (2 + w + 1 + v) + 1 - 1) *
                    ((2 + w) * (2 * (2 + w + 1 + v) + 1 - 1) - (2 + w + 1 + v) + 1 + d) ^ 2 -
                  3 * (2 * (2 + w + 1 + v) + 1 - 1) * ((2 * (2 + w + 1 + v) + 1 - 1) - 1) *
                    ((2 + w) * (2 * (2 + w + 1 + v) + 1 - 1) - (2 + w + 1 + v) + 1 + d) +
                  (2 * (2 + w + 1 + v) + 1 - 1) * ((2 * (2 + w + 1 + v) + 1 - 1) - 1) *
                    ((2 * (2 + w + 1 + v) + 1 - 1) - 2)) =
                (24 : ℝ) * w ^ 4 * d + (16 : ℝ) * w ^ 4 + (48 : ℝ) * w ^ 3 * v * d +
                (36 : ℝ) * w ^ 3 * v + (204 : ℝ) * w ^ 3 * d + (140 : ℝ) * w ^ 3 +
                (24 : ℝ) * w ^ 2 * v ^ 2 * d + (24 : ℝ) * w ^ 2 * v ^ 2 +
                (264 : ℝ) * w ^ 2 * v * d + (210 : ℝ) * w ^ 2 * v +
                (24 : ℝ) * w ^ 2 * d ^ 2 + (660 : ℝ) * w ^ 2 * d + (458 : ℝ) * w ^ 2 +
                (4 : ℝ) * w * v ^ 3 + (60 : ℝ) * w * v ^ 2 * d + (72 : ℝ) * w * v ^ 2 +
                (24 : ℝ) * w * v * d ^ 2 + (486 : ℝ) * w * v * d + (398 : ℝ) * w * v +
                (102 : ℝ) * w * d ^ 2 + (966 : ℝ) * w * d + (664 : ℝ) * w +
                (2 : ℝ) * v ^ 3 + (42 : ℝ) * v ^ 2 * d + (48 : ℝ) * v ^ 2 +
                (30 : ℝ) * v * d ^ 2 + (300 : ℝ) * v * d + (244 : ℝ) * v +
                (6 : ℝ) * d ^ 3 + (108 : ℝ) * d ^ 2 + (540 : ℝ) * d + (360 : ℝ) := by ring
            rw [hid]; positivity
      have hfin := hdown (s - (q - b)) (by omega)
      have h1 : b - (s - (q - b)) = q - s := by omega
      have h2 : q - (q - s) = s := by omega
      rw [h1, h2] at hfin
      exact hfin
  · have hsub : q - (q - b) = b := by omega
    simpa [hsub] using le_blackburnBound n q (q - b) (by omega) (by omega)

/-- **Universal Multi-Band Exceptional Windows (`[b * n - n / 2, b * (n - 1) - 1]`)**:
for every `n ≥ 6`, every band index `2 ≤ b ≤ n / 2 - 1`, and every alphabet size `q` in
`[b * n - n / 2, b * (n - 1) - 1]`, Blackburn's construction is strictly suboptimal
(`blackburnBound n q < maxNonOverlappingCard q n`). -/
theorem maxNonOverlappingCard_gt_blackburnBound_of_band {q n b : ℕ}
    (hn : 6 ≤ n) (hb2 : 2 ≤ b) (hb_hi : b ≤ n / 2 - 1)
    (hq_lo : b * n - n / 2 ≤ q) (hq_hi : q ≤ b * (n - 1) - 1) :
    blackburnBound n q < maxNonOverlappingCard q n := by
  rw [blackburnBound_eq_of_band hn hb2 hb_hi hq_lo hq_hi]
  set a : ℕ := q - b
  have ha_ge : n - 2 ≤ a := by
    have hbn : 2 * n ≤ b * n := Nat.mul_le_mul_right n hb2
    have hqb : b * n - n / 2 - b ≥ 2 * n - n / 2 - (n / 2 - 1) := by
      have : b * n - n / 2 - b = b * (n - 1) - n / 2 := by
        have hn1 : n = (n - 1) + 1 := by omega
        conv_lhs => rw [hn1, Nat.mul_add, Nat.mul_one]
        omega
      have : 2 * (n - 1) ≤ b * (n - 1) := Nat.mul_le_mul_right (n - 1) hb2
      omega
    dsimp [a]; omega
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  have hqa : a + b = q := by dsimp [a]; omega
  obtain ⟨C, hC, hcard⟩ := exists_code_of_feasibleProfile (by omega : 2 ≤ n)
    (hqa ▸ singleWordShiftProfile a b n ha1 hb1 (by omega))
  refine lt_of_lt_of_le ?_ (card_le_maxNonOverlappingCard hC)
  have hcast_gen : ∀ (q' : ℕ) (h : a + b = q'),
      (h ▸ singleWordShiftProfile a b n ha1 hb1 (by omega)).size =
      (singleWordShiftProfile a b n ha1 hb1 (by omega)).size := by
    rintro _ rfl; rfl
  rw [hcard, hcast_gen q hqa, size_singleWordShiftProfile]
  let d : ℕ → ℤ := fun s => (singleWordShiftR a b s : ℤ) - (a : ℤ) ^ (s - 1) * (b : ℤ)
  have hd_rec : ∀ s : ℕ, 3 ≤ s →
      d s = (a : ℤ) * d (s - 1) + (singleWordShiftR a b (s - 2) : ℤ) := by
    intro s hs3
    obtain ⟨k, rfl⟩ : ∃ k, s = k + 3 := ⟨s - 3, by omega⟩
    dsimp [d]; simp only [singleWordShiftR]
    have hpow : (a : ℤ) ^ (k + 2) = (a : ℤ) * (a : ℤ) ^ (k + 1) := by
      rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]; ring
    rw [show k + 3 - 2 = k + 1 by omega, hpow]; push_cast; ring
  have hd_lb0 : ∀ s : ℕ, 2 ≤ s → -(a : ℤ) ^ (s - 2) ≤ d s := by
    intro s
    induction' s with s ih
    · intro h; omega
    · intro hs2
      by_cases hs_eq : s + 1 = 2
      · have hs1 : s = 1 := by omega
        subst hs1; dsimp [d, singleWordShiftR]; simp only [pow_zero, pow_one]
        have hab1 : 1 ≤ a * b := by simpa using Nat.mul_le_mul ha1 hb1
        zify [hab1]; linarith
      · rw [hd_rec (s + 1) (by omega)]; simp only [Nat.add_sub_cancel]
        have hprev := ih (by omega)
        have hmul : -(a : ℤ) ^ (s - 1) ≤ (a : ℤ) * d s := by
          have : (a : ℤ) ^ (s - 1) = (a : ℤ) * (a : ℤ) ^ (s - 2) := by
            rw [show s - 1 = (s - 2) + 1 by omega, pow_succ]; ring
          rw [this]; nlinarith
        have hnn : (0 : ℤ) ≤ singleWordShiftR a b (s + 1 - 2) := Nat.cast_nonneg _
        rw [show s + 1 - 2 = s - 1 by omega]; linarith
  have hd_lb1 : ∀ s : ℕ, 4 ≤ s →
      (a : ℤ) ^ (s - 4) * ((a : ℤ) * (((s - 2 : ℕ) : ℤ) * (b : ℤ) - (a : ℤ)) -
        ((s - 3 : ℕ) : ℤ)) ≤ d s := by
    intro s
    induction' s with s ih
    · intro h; omega
    · intro hs4
      by_cases hs_eq : s + 1 = 4
      · have hs3 : s = 3 := by omega
        subst hs3; dsimp [d, singleWordShiftR]
        have hab1 : 1 ≤ a * b := by simpa using Nat.mul_le_mul ha1 hb1
        zify [hab1]; ring_nf; linarith
      · rw [hd_rec (s + 1) (by omega)]; simp only [Nat.add_sub_cancel]
        have hr_decomp : (singleWordShiftR a b (s + 1 - 2) : ℤ) =
            (a : ℤ) ^ (s - 2) * (b : ℤ) + d (s - 1) := by
          dsimp [d]; rw [show s + 1 - 2 = s - 1 by omega, show s - 1 - 1 = s - 2 by omega]; ring
        rw [hr_decomp]
        have hprev1 := ih (by omega)
        have hprev0 := hd_lb0 (s - 1) (by omega)
        have hmul1 : (a : ℤ) * ((a : ℤ) ^ (s - 4) *
              ((a : ℤ) * (((s - 2 : ℕ) : ℤ) * (b : ℤ) - (a : ℤ)) - ((s - 3 : ℕ) : ℤ))) ≤
            (a : ℤ) * d s := mul_le_mul_of_nonneg_left hprev1 (by positivity)
        have hpow_step : (a : ℤ) ^ (s + 1 - 4) = (a : ℤ) * (a : ℤ) ^ (s - 4) := by
          rw [show s + 1 - 4 = (s - 4) + 1 by omega, pow_succ]; ring
        have hpow_s2 : (a : ℤ) ^ (s - 2) = (a : ℤ) * ((a : ℤ) * (a : ℤ) ^ (s - 4)) := by
          rw [show s - 2 = (s - 4) + 2 by omega, pow_add]; ring
        have hpow_s3 : (a : ℤ) ^ (s - 1 - 2) = (a : ℤ) ^ (s - 3) := by
          rw [show s - 1 - 2 = s - 3 by omega]
        have hpow_s3' : (a : ℤ) ^ (s - 3) = (a : ℤ) * (a : ℤ) ^ (s - 4) := by
          rw [show s - 3 = (s - 4) + 1 by omega, pow_succ]; ring
        rw [hpow_s3, hpow_s3'] at hprev0
        have hs1_cast : ((s + 1 - 2 : ℕ) : ℤ) = ((s - 2 : ℕ) : ℤ) + 1 := by
          rw [show s + 1 - 2 = (s - 2) + 1 by omega]; push_cast; ring
        have hs2_cast : ((s + 1 - 3 : ℕ) : ℤ) = ((s - 3 : ℕ) : ℤ) + 1 := by
          rw [show s + 1 - 3 = (s - 3) + 1 by omega]; push_cast; ring
        rw [hpow_step, hs1_cast, hs2_cast]; rw [hpow_s2] at *
        linarith
  have hdn := hd_lb1 n (by omega)
  have hgap1 : (1 : ℤ) ≤ ((n - 2 : ℕ) : ℤ) * (b : ℤ) - (a : ℤ) := by
    have : a + 1 ≤ (n - 2) * b := by
      have hnb : b * (n - 1) = (n - 2) * b + b := by
        have : n - 1 = (n - 2) + 1 := by omega
        rw [this, Nat.mul_add, Nat.mul_one, Nat.mul_comm]
      dsimp [a]; omega
    zify at this; linarith
  have ha_gt : ((n - 3 : ℕ) : ℤ) + 1 ≤ (a : ℤ) := by
    have : (n - 3) + 1 ≤ a := by omega
    exact_mod_cast this
  have hpos_fac : (1 : ℤ) ≤ (a : ℤ) * (((n - 2 : ℕ) : ℤ) * (b : ℤ) - (a : ℤ)) -
      ((n - 3 : ℕ) : ℤ) := by nlinarith
  have hpow_pos : (1 : ℤ) ≤ (a : ℤ) ^ (n - 4) :=
    one_le_pow₀ (by exact_mod_cast ha1)
  have hd_pos : (1 : ℤ) ≤ d n := by nlinarith
  dsimp [d] at hd_pos
  have hgtZ : (((a ^ (n - 1) * b : ℕ) : ℤ)) < (singleWordShiftR a b n : ℤ) := by
    push_cast; linarith
  exact_mod_cast hgtZ

/-! ### 3. Universal Sub-Threshold Blackburn Plateaus (`S_n(q) = B_n(q)` Below `q_0(n)`) -/

private lemma one_sub_pow_ge_bernoulli {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) (m : ℕ) :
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

private lemma telescoping_sub_pow_quad_lb (m : ℕ) {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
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

private lemma one_add_pow_le_inv_bernoulli (k : ℕ) {w : ℝ} (hw0 : 0 ≤ w)
    (hkw : (k : ℝ) * w < 1) :
    (1 + w) ^ k ≤ 1 / (1 - (k : ℝ) * w) := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
      have : 1 ≤ k := by omega
      exact_mod_cast this
    have hw_lt1 : w < 1 := by nlinarith
    have hprod_le : (1 + w) ^ k * (1 - w) ^ k ≤ 1 := by
      rw [← mul_pow]
      have h1 : (1 + w) * (1 - w) ≤ 1 := by nlinarith [sq_nonneg w]
      have h0 : 0 ≤ (1 + w) * (1 - w) := mul_nonneg (by linarith) (by linarith)
      exact pow_le_one₀ h0 h1
    have hbern := one_sub_pow_ge_bernoulli hw0 (le_of_lt hw_lt1) k
    have hden_pos : 0 < 1 - (k : ℝ) * w := by linarith
    rw [le_div_iff₀ hden_pos]
    calc
      (1 + w) ^ k * (1 - (k : ℝ) * w)
        ≤ (1 + w) ^ k * (1 - w) ^ k := mul_le_mul_of_nonneg_left hbern (by positivity)
      _ ≤ 1 := hprod_le

private lemma telescoping_add_pow_quad_lb (m : ℕ) {w : ℝ} (hw0 : 0 ≤ w)
    (hmw : (m : ℝ) * w < 1) :
    1 - (m : ℝ) * ((m : ℝ) + 1) / (2 * (1 - (m : ℝ) * w)) * w ^ 2 ≤
      (1 + w) ^ m * (1 - (m : ℝ) * w) := by
  set M : ℝ := 1 / (1 - (m : ℝ) * w)
  have hM_pos : 0 < M := by
    dsimp [M]; exact div_pos one_pos (by linarith)
  suffices hgen : ∀ j : ℕ, j ≤ m →
      1 - (j : ℝ) * ((j : ℝ) + 1) / 2 * M * w ^ 2 ≤ (1 + w) ^ j * (1 - (j : ℝ) * w) by
    have hfin := hgen m (le_refl m)
    have heq : 1 - (m : ℝ) * ((m : ℝ) + 1) / (2 * (1 - (m : ℝ) * w)) * w ^ 2 =
        1 - (m : ℝ) * ((m : ℝ) + 1) / 2 * M * w ^ 2 := by
      dsimp [M]; field_simp [show 1 - (m : ℝ) * w ≠ 0 by linarith]
    rw [heq]; exact hfin
  intro j
  induction j with
  | zero => intro _; simp
  | succ k ih =>
    intro hkm
    have hk_lt : (k : ℝ) * w < 1 := by
      have hkm_R : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : k ≤ m)
      nlinarith
    have hpow := one_add_pow_le_inv_bernoulli k hw0 hk_lt
    have hinv_le : 1 / (1 - (k : ℝ) * w) ≤ M := by
      dsimp [M]
      apply one_div_le_one_div_of_le (by linarith)
      have hkm_R : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : k ≤ m)
      nlinarith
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

private lemma deepModCeiling_lt_quad_lb {n : ℕ} (hn : 6 ≤ n) :
    deepModCeiling n < 1 - (n : ℝ) / (2 * ((n : ℝ) - 1) ^ 3) := by
  by_cases hn8 : n ≤ 8
  · interval_cases n <;> (unfold deepModCeiling; norm_num)
  · have hn9 : 9 ≤ n := by omega
    unfold deepModCeiling
    simp only [hn8, ↓reduceIte]
    set nr : ℝ := (n : ℝ)
    set u : ℝ := nr - 9
    have hu : 0 ≤ u := by
      dsimp [u, nr]
      have : (9 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn9
      linarith
    have hnr : nr = 9 + u := by dsimp [u]; ring
    have hnr0 : 0 < nr := by linarith
    have hnr1 : 0 < nr - 1 := by linarith
    have h3nr : 0 < 3 * nr - 7 := by linarith
    have hd1 : 0 < 8 * nr ^ 2 * (nr - 1) ^ 2 * (3 * nr - 7) := by positivity
    have hd2 : 0 < 2 * (nr - 1) ^ 3 := by positivity
    rw [one_sub_div (ne_of_gt hd2), div_lt_div_iff₀ hd1 hd2]
    suffices hpos : 0 < (2 * (nr - 1) ^ 3 - nr) * (8 * nr ^ 2 * (nr - 1) ^ 2 * (3 * nr - 7)) -
        ((nr - 2) * (24 * nr ^ 4 - 56 * nr ^ 3 + 3 * nr ^ 2 - 6 * nr + 3)) * (2 * (nr - 1) ^ 3) by
      linarith
    have hid : (2 * (nr - 1) ^ 3 - nr) * (8 * nr ^ 2 * (nr - 1) ^ 2 * (3 * nr - 7)) -
        ((nr - 2) * (24 * nr ^ 4 - 56 * nr ^ 3 + 3 * nr ^ 2 - 6 * nr + 3)) * (2 * (nr - 1) ^ 3) =
        2 * (nr - 1) ^ 2 *
          ((34608 : ℝ) + u * ((17796 : ℝ) + u * ((3404 : ℝ) + u * ((287 : ℝ) + (9 : ℝ) * u)))) := by
      rw [hnr]; ring
    rw [hid]
    positivity

private lemma plateau_split_gt_deepModCeiling {q n b : ℕ} (hn : 6 ≤ n) (hb1 : 1 ≤ b)
    (hq_lo : b * (n - 1) ≤ q) (hq_hi : q ≤ b * (n + 1)) :
    deepModCeiling n * betaPeak n <
      (((q - b : ℕ) : ℝ) / (q : ℝ)) ^ (n - 1) * (1 - ((q - b : ℕ) : ℝ) / (q : ℝ)) := by
  have hn_R : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hb_R : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
  have hq_ge : 5 ≤ q :=
    le_trans (by omega : 5 ≤ 1 * 5) (le_trans (Nat.mul_le_mul hb1 (by omega : 5 ≤ n - 1)) hq_lo)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hn_ne : (n : ℝ) ≠ 0 := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hbp_pos : 0 < betaPeak n := by
    unfold betaPeak; positivity
  set t : ℝ := ((q - b : ℕ) : ℝ) / (q : ℝ)
  set c : ℝ := ((n : ℝ) - 1) / (n : ℝ)
  have hc_pos : 0 < c := div_pos hn1_pos (by linarith)
  have ht_eq : t = 1 - (b : ℝ) / (q : ℝ) := by
    dsimp [t]
    have hbq : b ≤ q :=
      le_trans (by simpa using Nat.mul_le_mul_left b (by omega : 1 ≤ n - 1)) hq_lo
    rw [Nat.cast_sub hbq, sub_div, div_self (ne_of_gt hq_pos)]
  refine lt_of_lt_of_le (mul_lt_mul_of_pos_right (deepModCeiling_lt_quad_lb hn) hbp_pos) ?_
  by_cases hq_bn : q ≤ b * n
  · -- Left half of plateau `b * (n - 1) ≤ q ≤ b * n`: `t ≤ c`
    set w : ℝ := (c - t) / c
    have hw_eq : w = ((b : ℝ) * (n : ℝ) - (q : ℝ)) / (((n : ℝ) - 1) * (q : ℝ)) := by
      dsimp [w, c]; rw [ht_eq]
      field_simp [ne_of_gt hq_pos, hn_ne, ne_of_gt hn1_pos]
      ring
    have hw0 : 0 ≤ w := by
      rw [hw_eq]
      have : (q : ℝ) ≤ (b : ℝ) * (n : ℝ) := by exact_mod_cast hq_bn
      exact div_nonneg (by linarith) (by positivity)
    have hw_ub : w ≤ 1 / ((n : ℝ) - 1) ^ 2 := by
      rw [hw_eq, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (b : ℝ) * ((n - 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_lo
      rw [Nat.cast_sub (by omega), Nat.cast_one] at h1
      nlinarith
    have hw1 : w ≤ 1 := hw_ub.trans (by rw [div_le_one (by positivity)]; nlinarith)
    have hbeta_id : t ^ (n - 1) * (1 - t) =
        betaPeak n * ((1 - w) ^ (n - 1) * (1 + ((n - 1 : ℕ) : ℝ) * w)) := by
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have ht_c : t = c * (1 - w) := by dsimp [w]; field_simp [ne_of_gt hc_pos]; ring
      have h1t_c : 1 - t = (1 / (n : ℝ)) * (1 + ((n - 1 : ℕ) : ℝ) * w) := by
        rw [hcast]; dsimp [w, c]; field_simp [hn_ne, ne_of_gt hn1_pos]; ring
      rw [h1t_c, show t ^ (n - 1) = (c * (1 - w)) ^ (n - 1) by rw [ht_c], mul_pow]
      unfold betaPeak; dsimp [c]; ring
    rw [hbeta_id, mul_comm _ (betaPeak n)]
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hbp_pos)
    have htel := telescoping_sub_pow_quad_lb (n - 1) hw0 hw1
    refine le_trans ?_ htel
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcast]
    have hsq : w ^ 2 ≤ (1 / ((n : ℝ) - 1) ^ 2) ^ 2 :=
      pow_le_pow_left₀ hw0 hw_ub 2
    have hmul_w : ((n : ℝ) - 1) * ((n : ℝ) - 1 + 1) / 2 * w ^ 2 ≤
        ((n : ℝ) - 1) * ((n : ℝ) - 1 + 1) / 2 * (1 / ((n : ℝ) - 1) ^ 2) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have hsimp : ((n : ℝ) - 1) * ((n : ℝ) - 1 + 1) / 2 * (1 / ((n : ℝ) - 1) ^ 2) ^ 2 =
        (n : ℝ) / (2 * ((n : ℝ) - 1) ^ 3) := by
      field_simp [ne_of_gt hn1_pos]; ring
    linarith
  · -- Right half of plateau `b * n < q ≤ b * (n + 1)`: `c < t`
    have hbn_lt : b * n < q := lt_of_not_ge hq_bn
    set w : ℝ := (t - c) / c
    have hw_eq : w = ((q : ℝ) - (b : ℝ) * (n : ℝ)) / (((n : ℝ) - 1) * (q : ℝ)) := by
      dsimp [w, c]; rw [ht_eq]
      field_simp [ne_of_gt hq_pos, hn_ne, ne_of_gt hn1_pos]
      ring
    have hw0 : 0 ≤ w := by
      rw [hw_eq]
      have : (b : ℝ) * (n : ℝ) ≤ (q : ℝ) := by exact_mod_cast (le_of_lt hbn_lt)
      exact div_nonneg (by linarith) (by positivity)
    have hw_ub : w ≤ 1 / ((n : ℝ) ^ 2 - 1) := by
      have hn2_pos : 0 < (n : ℝ) ^ 2 - 1 := by nlinarith
      rw [hw_eq, div_le_div_iff₀ (by positivity) hn2_pos]
      have hq_ub_R : (q : ℝ) ≤ (b : ℝ) * ((n : ℝ) + 1) := by exact_mod_cast hq_hi
      have hstep_q : ((q : ℝ) - (b : ℝ) * (n : ℝ)) * ((n : ℝ) + 1) ≤ (q : ℝ) := by nlinarith
      have hfac : ((q : ℝ) - (b : ℝ) * (n : ℝ)) * ((n : ℝ) ^ 2 - 1) =
          ((n : ℝ) - 1) * (((q : ℝ) - (b : ℝ) * (n : ℝ)) * ((n : ℝ) + 1)) := by ring
      rw [hfac]
      nlinarith
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hmw : ((n - 1 : ℕ) : ℝ) * w < 1 := by
      rw [hcast]
      have hn2_pos : 0 < (n : ℝ) ^ 2 - 1 := by nlinarith
      have h1 : ((n : ℝ) - 1) * w ≤ ((n : ℝ) - 1) * (1 / ((n : ℝ) ^ 2 - 1)) :=
        mul_le_mul_of_nonneg_left hw_ub (le_of_lt hn1_pos)
      have h2 : ((n : ℝ) - 1) * (1 / ((n : ℝ) ^ 2 - 1)) < 1 := by
        rw [mul_one_div, div_lt_one hn2_pos]; nlinarith
      exact lt_of_le_of_lt h1 h2
    have hbeta_id : t ^ (n - 1) * (1 - t) =
        betaPeak n * ((1 + w) ^ (n - 1) * (1 - ((n - 1 : ℕ) : ℝ) * w)) := by
      have ht_c : t = c * (1 + w) := by dsimp [w]; field_simp [ne_of_gt hc_pos]; ring
      have h1t_c : 1 - t = (1 / (n : ℝ)) * (1 - ((n - 1 : ℕ) : ℝ) * w) := by
        rw [hcast]; dsimp [w, c]; field_simp [hn_ne, ne_of_gt hn1_pos]; ring
      rw [h1t_c, show t ^ (n - 1) = (c * (1 + w)) ^ (n - 1) by rw [ht_c], mul_pow]
      unfold betaPeak; dsimp [c]; ring
    rw [hbeta_id, mul_comm _ (betaPeak n)]
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hbp_pos)
    have htel := telescoping_add_pow_quad_lb (n - 1) hw0 hmw
    refine le_trans ?_ htel
    rw [hcast]
    have hn2_pos : 0 < (n : ℝ) ^ 2 - 1 := by nlinarith
    have hden_lb : (n : ℝ) / ((n : ℝ) + 1) ≤ 1 - ((n : ℝ) - 1) * w := by
      have h1 : ((n : ℝ) - 1) * w ≤ ((n : ℝ) - 1) / ((n : ℝ) ^ 2 - 1) := by
        rw [← mul_one_div]
        exact mul_le_mul_of_nonneg_left hw_ub (le_of_lt hn1_pos)
      have h2 : ((n : ℝ) - 1) / ((n : ℝ) ^ 2 - 1) = 1 / ((n : ℝ) + 1) := by
        field_simp [ne_of_gt hn2_pos, show (n : ℝ) + 1 ≠ 0 by linarith]; ring
      rw [h2] at h1
      have h3 : 1 - 1 / ((n : ℝ) + 1) = (n : ℝ) / ((n : ℝ) + 1) := by
        field_simp [show (n : ℝ) + 1 ≠ 0 by linarith]; ring
      linarith
    have hsq : w ^ 2 ≤ (1 / ((n : ℝ) ^ 2 - 1)) ^ 2 :=
      pow_le_pow_left₀ hw0 hw_ub 2
    have hstep1 : ((n : ℝ) - 1) * ((n : ℝ) - 1 + 1) / (2 * (1 - ((n : ℝ) - 1) * w)) * w ^ 2 ≤
        ((n : ℝ) - 1) * (n : ℝ) / (2 * ((n : ℝ) / ((n : ℝ) + 1))) *
          (1 / ((n : ℝ) ^ 2 - 1)) ^ 2 := by
      have hdiv : ((n : ℝ) - 1) * ((n : ℝ) - 1 + 1) / (2 * (1 - ((n : ℝ) - 1) * w)) ≤
          ((n : ℝ) - 1) * (n : ℝ) / (2 * ((n : ℝ) / ((n : ℝ) + 1))) := by
        have hnum_eq : ((n : ℝ) - 1) * ((n : ℝ) - 1 + 1) = ((n : ℝ) - 1) * (n : ℝ) := by ring
        rw [hnum_eq]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      exact mul_le_mul hdiv hsq (by positivity) (by positivity)
    have hsimp : ((n : ℝ) - 1) * (n : ℝ) / (2 * ((n : ℝ) / ((n : ℝ) + 1))) *
          (1 / ((n : ℝ) ^ 2 - 1)) ^ 2 =
        1 / (2 * ((n : ℝ) - 1) * ((n : ℝ) + 1)) := by
      field_simp [ne_of_gt hn2_pos, hn_ne, show (n : ℝ) + 1 ≠ 0 by linarith, ne_of_gt hn1_pos]
      ring
    have hcmp : 1 / (2 * ((n : ℝ) - 1) * ((n : ℝ) + 1)) ≤
        (n : ℝ) / (2 * ((n : ℝ) - 1) ^ 3) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

/-- **Universal Sub-Threshold Blackburn Plateaus**:
for every `n ≥ 6`, every `1 ≤ b ≤ n / 2 - 2`, and every alphabet size `q` satisfying
`b * (n - 1) ≤ q ≤ min (b * (n + 1)) ((b + 1) * (n - 2) - 1)`, we have `q < blackburnThreshold n`
and yet Blackburn's construction is optimal (`maxNonOverlappingCard q n = blackburnBound n q`). -/
theorem maxNonOverlappingCard_eq_blackburnBound_of_plateau {q n b : ℕ}
    (hn : 6 ≤ n) (hb1 : 1 ≤ b) (hb_hi : b ≤ n / 2 - 2)
    (hq_lo : b * (n - 1) ≤ q)
    (hq_hi : q ≤ min (b * (n + 1)) ((b + 1) * (n - 2) - 1)) :
    q < blackburnThreshold n ∧ maxNonOverlappingCard q n = blackburnBound n q := by
  have hq_hi1 : q ≤ b * (n + 1) := le_trans hq_hi (Nat.min_le_left _ _)
  have hq_hi2 : q ≤ (b + 1) * (n - 2) - 1 := le_trans hq_hi (Nat.min_le_right _ _)
  have hlt_q0 : q < blackburnThreshold n := by
    rw [blackburnThreshold_of_ge_five (by omega)]
    have h1 : (b + 1) * (n - 2) ≤ (n / 2 - 1) * (n - 2) :=
      Nat.mul_le_mul_right (n - 2) (by omega)
    have h2 : (n / 2 - 1) * (n - 2) = n * (n / 2 - 2) + n - 2 * (n / 2) + 2 := by
      have h2Z : (((n / 2 - 1) * (n - 2) : ℕ) : ℤ) =
          ((n * (n / 2 - 2) + n - 2 * (n / 2) + 2 : ℕ) : ℤ) := by
        have hk : 2 ≤ n / 2 := by omega
        have hdiv : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
        have hsub : 2 * (n / 2) ≤ n * (n / 2 - 2) + n := by omega
        push_cast [Nat.cast_sub (by omega : 1 ≤ n / 2), Nat.cast_sub (by omega : 2 ≤ n),
          Nat.cast_sub hk, Nat.cast_sub hsub]
        ring
      exact Int.ofNat.inj h2Z
    have hpos_bn : 1 ≤ (b + 1) * (n - 2) := Nat.mul_pos (by omega) (by omega)
    omega
  refine ⟨hlt_q0, ?_⟩
  have hq2 : 2 ≤ q :=
    le_trans (by omega : 2 ≤ 1 * 5) (le_trans (Nat.mul_le_mul hb1 (by omega : 5 ≤ n - 1)) hq_lo)
  refine le_antisymm ?_ (blackburnBound_le_maxNonOverlappingCard (by omega))
  apply maxNonOverlappingCard_le_of_profile_bound hq2 (by omega)
  intro F hrl
  by_cases hskew : (n - 2) * F.r 1 ≤ F.l 1
  · exact profile_size_le_blackburnBound_of_skewed (by omega) F hskew
  · -- When `F` is not skewed (`F.l 1 < (n - 2) * F.r 1`), `q ≥ b * (n - 1)` forces `F.r 1 ≥ b + 1`,
    -- and `q ≤ (b + 1) * (n - 2) - 1` then forces `F.l 1 ≤ (n - 3) * F.r 1 - 1` (Deep-Moderate!).
    have hr_gt_b : b + 1 ≤ F.r 1 := by
      by_contra hle
      have hrb : F.r 1 ≤ b := by omega
      have hsum := F.level1_sum
      have h1 : F.r 1 * (n - 1) ≤ b * (n - 1) := Nat.mul_le_mul_right (n - 1) hrb
      have h2 : F.r 1 * (n - 1) = (n - 2) * F.r 1 + F.r 1 := by
        have : n - 1 = (n - 2) + 1 := by omega
        rw [this, Nat.mul_add, Nat.mul_one, Nat.mul_comm]
      omega
    have hl_dm : F.l 1 + 1 ≤ (n - 3) * F.r 1 := by
      have hsum := F.level1_sum
      have h1 : (b + 1) * (n - 2) ≤ F.r 1 * (n - 2) := Nat.mul_le_mul_right (n - 2) hr_gt_b
      have h2 : F.r 1 * (n - 2) = (n - 3) * F.r 1 + F.r 1 := by
        have : n - 2 = (n - 3) + 1 := by omega
        rw [this, Nat.mul_add, Nat.mul_one, Nat.mul_comm]
      have hpos : 1 ≤ (b + 1) * (n - 2) := by nlinarith
      omega
    have hl_nat : F.l 1 * (n - 2) ≤ (n - 3) * q := by
      have hsum := F.level1_sum
      have hn2 : n - 2 = (n - 3) + 1 := by omega
      calc
        F.l 1 * (n - 2) = F.l 1 * (n - 3) + F.l 1 := by rw [hn2, Nat.mul_add, Nat.mul_one]
        _ ≤ F.l 1 * (n - 3) + (n - 3) * F.r 1 := Nat.add_le_add_left (by omega) _
        _ = (n - 3) * (F.l 1 + F.r 1) := by ring
        _ = (n - 3) * q := by rw [hsum]
    have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
    have hn2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by
      have : 1 ≤ n - 2 := by omega
      positivity
    have hl_mod : lBar F 1 ≤ ((n - 3 : ℕ) : ℝ) / ((n - 2 : ℕ) : ℝ) := by
      unfold lBar; simp only [pow_one]
      rw [div_le_div_iff₀ hq_pos hn2_pos]
      exact_mod_cast hl_nat
    have hr_mod : rBar F 1 ≤ ((n - 3 : ℕ) : ℝ) / ((n - 2 : ℕ) : ℝ) := by
      have hrl_bar : rBar F 1 ≤ lBar F 1 := by
        unfold rBar lBar; simp only [pow_one]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hrl) (le_of_lt hq_pos)
      exact hrl_bar.trans hl_mod
    have hceil := deep_moderate_MBar_le_ceiling hq2 hn F hl_mod hr_mod
    have hplat := plateau_split_gt_deepModCeiling hn hb1 hq_lo hq_hi1
    have hM_lt := lt_of_le_of_lt hceil hplat
    have hqn_pos : (0 : ℝ) < (q : ℝ) ^ n := pow_pos hq_pos n
    set s : ℕ := q - b
    have hs1 : 1 ≤ s := by
      have hb5 : b * 5 ≤ q := le_trans (Nat.mul_le_mul_left b (by omega : 5 ≤ n - 1)) hq_lo
      dsimp [s]; omega
    have hsq : s < q := by dsimp [s]; omega
    have hsplit_eq : (((s : ℕ) : ℝ) / (q : ℝ)) ^ (n - 1) * (1 - ((s : ℕ) : ℝ) / (q : ℝ)) *
        (q : ℝ) ^ n = ((s ^ (n - 1) * (q - s) : ℕ) : ℝ) := by
      have hqn_split : (q : ℝ) ^ n = (q : ℝ) ^ (n - 1) * (q : ℝ) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
      rw [div_pow, one_sub_div (ne_of_gt hq_pos), hqn_split]
      have h1 : (s : ℝ) ^ (n - 1) / (q : ℝ) ^ (n - 1) * (((q : ℝ) - (s : ℝ)) / (q : ℝ)) *
          ((q : ℝ) ^ (n - 1) * (q : ℝ)) = (s : ℝ) ^ (n - 1) * ((q : ℝ) - (s : ℝ)) := by
        field_simp [ne_of_gt hq_pos]
      rw [h1]; push_cast [Nat.cast_sub (le_of_lt hsq)]; ring
    have hF_lt : (F.size : ℝ) < ((s ^ (n - 1) * (q - s) : ℕ) : ℝ) := by
      have hm := mul_lt_mul_of_pos_right hM_lt hqn_pos
      unfold MBar at hm
      rw [div_mul_cancel₀ _ (ne_of_gt hqn_pos), hsplit_eq] at hm
      exact hm
    have hnat_lt : F.size < s ^ (n - 1) * (q - s) := by exact_mod_cast hF_lt
    exact (le_of_lt hnat_lt).trans (le_blackburnBound n q s hs1 hsq)

/-! ### 4. Exceptional Alphabet Set `ℰ_n` and Two-Sided Quadratic Density Bounds -/

/-- The finite set `ℰ_n = {q ≥ 2 : S_n(q) > B_n(q)}` of exceptional alphabet sizes for block
length `n` (Chee, `arXiv:2611.28776`, Section IV, Open Problem 2). -/
noncomputable def exceptionalAlphabets (n : ℕ) : Finset ℕ :=
  (Finset.Icc 2 (blackburnThreshold n - 1)).filter
    (fun q => blackburnBound n q < maxNonOverlappingCard q n)

/-- For every `n ≥ 2` and `q ≥ 2`, `q ∈ exceptionalAlphabets n` iff `B_n(q) < S_n(q)`. -/
theorem mem_exceptionalAlphabets_iff {q n : ℕ} (hn : 2 ≤ n) (hq : 2 ≤ q) :
    q ∈ exceptionalAlphabets n ↔ blackburnBound n q < maxNonOverlappingCard q n := by
  unfold exceptionalAlphabets
  rw [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · exact fun h => h.2
  · intro hgt
    refine ⟨⟨hq, ?_⟩, hgt⟩
    by_contra hge
    have hq0 : blackburnThreshold n ≤ q := by omega
    rw [exact_blackburn_threshold hn hq0] at hgt
    exact lt_irrefl _ hgt

private lemma sum_Icc_two_sub_triangle (M : ℕ) (hM : 2 ≤ M) :
    ∑ b ∈ Finset.Icc 2 (M - 1), (M - b) = (M - 2) * (M - 1) / 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 2 := ⟨M - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  induction k with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc 2 (m + 1 + 2 - 1) =
        insert 2 (Finset.Icc 3 (m + 2)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hbij : ∑ b ∈ Finset.Icc 2 (m + 1 + 2 - 1), (m + 1 + 2 - b) =
        (m + 1) + ∑ b ∈ Finset.Icc 2 (m + 2 - 1), (m + 2 - b) := by
      have h1 : Finset.Icc 2 (m + 1 + 2 - 1) = insert 2 (Finset.Icc 3 (m + 2)) := hsplit
      rw [h1, Finset.sum_insert (by simp)]
      have h2 : m + 1 + 2 - 2 = m + 1 := by omega
      rw [h2]; congr 1
      refine Finset.sum_bij (fun b _ => b - 1) ?_ ?_ ?_ ?_
      · intro b hb; rcases Finset.mem_Icc.mp hb with ⟨h3, h4⟩
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro b1 hb1 b2 hb2 heq
        rcases Finset.mem_Icc.mp hb1 with ⟨h3, _⟩
        rcases Finset.mem_Icc.mp hb2 with ⟨h4, _⟩
        omega
      · intro c hc; rcases Finset.mem_Icc.mp hc with ⟨h3, h4⟩
        exact ⟨c + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro b hb; rcases Finset.mem_Icc.mp hb with ⟨h3, _⟩; omega
    rw [hbij, ih (by omega)]
    have heven : 2 ∣ m * (m + 1) := Nat.even_mul_succ_self m |>.two_dvd
    obtain ⟨t, ht⟩ := heven
    have hnext : (m + 1) * (m + 1 + 1) = 2 * (t + (m + 1)) := by
      calc
        (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
        _ = 2 * t + 2 * (m + 1) := by rw [ht]
        _ = 2 * (t + (m + 1)) := by ring
    simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 + 2 - 1 = m + 1 + 1 by omega]
    rw [ht, hnext, Nat.mul_div_right _ (by omega), Nat.mul_div_right _ (by omega)]
    omega

/-- **Two-Sided Quadratic Density Sandwich for `ℰ_n`**:
for every block length `n ≥ 6`:
1. `(n - 3) + (n / 2 - 2) * (n / 2 - 1) / 2 ≤ |ℰ_n|` (hence `|ℰ_n| ≥ n^2 / 8 + Θ(n)`), and
2. `|ℰ_n| + ∑_{b = 1}^{n / 2 - 2} min (2b + 1) (n - b - 2) ≤ q_0(n) - 2`
   (so at least `5 n^2 / 24 - O(n)` sub-threshold alphabets satisfy `S_n(q) = B_n(q)`). -/
theorem card_exceptionalAlphabets_bounds {n : ℕ} (hn : 6 ≤ n) :
    (n - 3) + (n / 2 - 2) * (n / 2 - 1) / 2 ≤ (exceptionalAlphabets n).card ∧
    (exceptionalAlphabets n).card +
      ∑ b ∈ Finset.Icc 1 (n / 2 - 2), min (2 * b + 1) (n - b - 2) ≤
      blackburnThreshold n - 2 := by
  constructor
  · -- Lower bound via disjoint union of `Icc 2 (n - 2)` and `biUnion` of bands `2 ≤ b ≤ n / 2 - 1`:
    let band1 : Finset ℕ := Finset.Icc 2 (n - 2)
    let band (b : ℕ) : Finset ℕ := Finset.Icc (b * n - n / 2) (b * (n - 1) - 1)
    let restBands : Finset ℕ := (Finset.Icc 2 (n / 2 - 1)).biUnion band
    have hsub1 : band1 ⊆ exceptionalAlphabets n := by
      intro q hq
      rcases Finset.mem_Icc.mp hq with ⟨hq2, hqn⟩
      rw [mem_exceptionalAlphabets_iff (by omega) hq2]
      exact maxNonOverlappingCard_gt_blackburnBound_of_le_sub_two (by omega) hq2 hqn
    have hsub2 : restBands ⊆ exceptionalAlphabets n := by
      intro q hq
      rcases Finset.mem_biUnion.mp hq with ⟨b, hb, hqb⟩
      rcases Finset.mem_Icc.mp hb with ⟨hb2, hb_hi⟩
      rcases Finset.mem_Icc.mp hqb with ⟨hq_lo, hq_hi⟩
      have hq2 : 2 ≤ q := by
        have : 2 * n ≤ b * n := Nat.mul_le_mul_right n hb2
        omega
      rw [mem_exceptionalAlphabets_iff (by omega) hq2]
      exact maxNonOverlappingCard_gt_blackburnBound_of_band hn hb2 hb_hi hq_lo hq_hi
    have hdisj_top : Disjoint band1 restBands := by
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      rcases Finset.mem_Icc.mp hq1 with ⟨_, hqn⟩
      rcases Finset.mem_biUnion.mp hq2 with ⟨b, hb, hqb⟩
      rcases Finset.mem_Icc.mp hb with ⟨hb2, _⟩
      rcases Finset.mem_Icc.mp hqb with ⟨hq_lo, _⟩
      have : 2 * n ≤ b * n := Nat.mul_le_mul_right n hb2
      omega
    have hpw_disj : Set.PairwiseDisjoint (↑(Finset.Icc 2 (n / 2 - 1))) band := by
      intro b1 hb1 b2 hb2 hne
      rw [Function.onFun, Finset.disjoint_left]
      intro q hq1 hq2
      rcases Finset.mem_Icc.mp hb1 with ⟨hb1_2, hb1_hi⟩
      rcases Finset.mem_Icc.mp hb2 with ⟨hb2_2, hb2_hi⟩
      rcases Finset.mem_Icc.mp hq1 with ⟨hlo1, hhi1⟩
      rcases Finset.mem_Icc.mp hq2 with ⟨hlo2, hhi2⟩
      by_cases hlt : b1 < b2
      · have hstep : b1 * n + n ≤ b2 * n := by
          simpa [Nat.add_mul, Nat.one_mul] using Nat.mul_le_mul_right n hlt
        have h1 : b1 * (n - 1) + b1 = b1 * n := by
          conv_rhs => rw [show n = (n - 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
        omega
      · have hlt2 : b2 < b1 := by omega
        have hstep : b2 * n + n ≤ b1 * n := by
          simpa [Nat.add_mul, Nat.one_mul] using Nat.mul_le_mul_right n hlt2
        have h1 : b2 * (n - 1) + b2 = b2 * n := by
          conv_rhs => rw [show n = (n - 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
        omega
    have hcard_u : (band1 ∪ restBands).card ≤ (exceptionalAlphabets n).card :=
      Finset.card_le_card (Finset.union_subset hsub1 hsub2)
    rw [Finset.card_union_of_disjoint hdisj_top] at hcard_u
    have hc1 : band1.card = n - 3 := by
      dsimp [band1]; rw [Nat.card_Icc]; omega
    have hc2 : restBands.card = (n / 2 - 2) * (n / 2 - 1) / 2 := by
      dsimp [restBands]
      rw [Finset.card_biUnion hpw_disj]
      have heq_sum : ∑ b ∈ Finset.Icc 2 (n / 2 - 1), (band b).card =
          ∑ b ∈ Finset.Icc 2 (n / 2 - 1), (n / 2 - b) := by
        apply Finset.sum_congr rfl
        intro b hb
        rcases Finset.mem_Icc.mp hb with ⟨hb2, hb_hi⟩
        dsimp [band]; rw [Nat.card_Icc]
        have h1 : b * (n - 1) = b * n - b := by
          have : n = (n - 1) + 1 := by omega
          conv_rhs => rw [this, Nat.mul_add, Nat.mul_one]
          omega
        have h2 : 2 * n ≤ b * n := Nat.mul_le_mul_right n hb2
        omega
      rw [heq_sum, sum_Icc_two_sub_triangle (n / 2) (by omega)]
    rw [hc1, hc2] at hcard_u
    exact hcard_u
  · -- Upper bound via disjoint union of `exceptionalAlphabets n` and sub-threshold plateaus:
    let plat (b : ℕ) : Finset ℕ :=
      Finset.Icc (b * (n - 1)) (min (b * (n + 1)) ((b + 1) * (n - 2) - 1))
    let allPlats : Finset ℕ := (Finset.Icc 1 (n / 2 - 2)).biUnion plat
    let univSub : Finset ℕ := Finset.Icc 2 (blackburnThreshold n - 1)
    have hexc_sub : exceptionalAlphabets n ⊆ univSub := Finset.filter_subset _ _
    have hplat_sub : allPlats ⊆ univSub := by
      intro q hq
      rcases Finset.mem_biUnion.mp hq with ⟨b, hb, hqb⟩
      rcases Finset.mem_Icc.mp hb with ⟨hb1, hb_hi⟩
      rcases Finset.mem_Icc.mp hqb with ⟨hq_lo, hq_hi⟩
      have hres := maxNonOverlappingCard_eq_blackburnBound_of_plateau hn hb1 hb_hi hq_lo hq_hi
      have hq2 : 2 ≤ q :=
        le_trans (by omega : 2 ≤ 1 * 5)
          (le_trans (Nat.mul_le_mul hb1 (by omega : 5 ≤ n - 1)) hq_lo)
      refine Finset.mem_Icc.mpr ⟨hq2, by omega⟩
    have hdisj_ep : Disjoint (exceptionalAlphabets n) allPlats := by
      rw [Finset.disjoint_left]
      intro q hqe hqp
      rcases Finset.mem_biUnion.mp hqp with ⟨b, hb, hqb⟩
      rcases Finset.mem_Icc.mp hb with ⟨hb1, hb_hi⟩
      rcases Finset.mem_Icc.mp hqb with ⟨hq_lo, hq_hi⟩
      have heq := (maxNonOverlappingCard_eq_blackburnBound_of_plateau hn hb1 hb_hi hq_lo hq_hi).2
      have hgt := (Finset.mem_filter.mp hqe).2
      rw [heq] at hgt
      exact lt_irrefl _ hgt
    have hpw_plat : Set.PairwiseDisjoint (↑(Finset.Icc 1 (n / 2 - 2))) plat := by
      intro b1 hb1 b2 hb2 hne
      rw [Function.onFun, Finset.disjoint_left]
      intro q hq1 hq2
      rcases Finset.mem_Icc.mp hb1 with ⟨hb1_1, _⟩
      rcases Finset.mem_Icc.mp hb2 with ⟨hb2_1, _⟩
      rcases Finset.mem_Icc.mp hq1 with ⟨hlo1, hhi1⟩
      rcases Finset.mem_Icc.mp hq2 with ⟨hlo2, hhi2⟩
      have hhi1' : q ≤ (b1 + 1) * (n - 2) - 1 := le_trans hhi1 (Nat.min_le_right _ _)
      have hhi2' : q ≤ (b2 + 1) * (n - 2) - 1 := le_trans hhi2 (Nat.min_le_right _ _)
      by_cases hlt : b1 < b2
      · have hstep : (b1 + 1) * (n - 1) ≤ b2 * (n - 1) := Nat.mul_le_mul_right (n - 1) hlt
        have hgap : (b1 + 1) * (n - 2) < (b1 + 1) * (n - 1) :=
          Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        omega
      · have hlt2 : b2 < b1 := by omega
        have hstep : (b2 + 1) * (n - 1) ≤ b1 * (n - 1) := Nat.mul_le_mul_right (n - 1) hlt2
        have hgap : (b2 + 1) * (n - 2) < (b2 + 1) * (n - 1) :=
          Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        omega
    have hcard_u : (exceptionalAlphabets n ∪ allPlats).card ≤ univSub.card :=
      Finset.card_le_card (Finset.union_subset hexc_sub hplat_sub)
    rw [Finset.card_union_of_disjoint hdisj_ep] at hcard_u
    have huniv_c : univSub.card = blackburnThreshold n - 2 := by
      dsimp [univSub]; rw [Nat.card_Icc]
      have hq0 : 4 ≤ blackburnThreshold n := by
        rw [blackburnThreshold_of_ge_five (by omega)]; omega
      omega
    have hplat_c : allPlats.card =
        ∑ b ∈ Finset.Icc 1 (n / 2 - 2), min (2 * b + 1) (n - b - 2) := by
      dsimp [allPlats]
      rw [Finset.card_biUnion hpw_plat]
      apply Finset.sum_congr rfl
      intro b hb
      rcases Finset.mem_Icc.mp hb with ⟨hb1, hb_hi⟩
      dsimp [plat]; rw [Nat.card_Icc]
      have h1 : b * (n + 1) + 1 - b * (n - 1) = 2 * b + 1 := by
        have : b * (n + 1) = b * (n - 1) + 2 * b := by
          have hn2 : n + 1 = (n - 1) + 2 := by omega
          rw [hn2, Nat.mul_add, Nat.mul_comm b 2]
        omega
      have h2 : ((b + 1) * (n - 2) - 1) + 1 - b * (n - 1) = n - b - 2 := by
        have hpos : 1 ≤ (b + 1) * (n - 2) := Nat.mul_pos (by omega) (by omega)
        have hexp : (b + 1) * (n - 2) = b * (n - 1) + n - b - 2 := by
          have hn1 : n - 1 = (n - 2) + 1 := by omega
          rw [Nat.add_mul, Nat.one_mul, hn1, Nat.mul_add, Nat.mul_one]
          omega
        omega
      by_cases hcmp : b * (n + 1) ≤ (b + 1) * (n - 2) - 1
      · rw [Nat.min_eq_left hcmp, h1]
        have : 2 * b + 1 ≤ n - b - 2 := by omega
        rw [Nat.min_eq_left this]
      · rw [Nat.min_eq_right (by omega), h2]
        have : n - b - 2 ≤ 2 * b + 1 := by omega
        rw [Nat.min_eq_right this]
    rw [huniv_c, hplat_c] at hcard_u
    exact hcard_u

end TruthMines.NonOverlappingCodes
