module

public import TruthMines.Results.FixedOrderBases.Compression

/-! # Exponential saving in the main digits -/

@[expose] public section

open Finset TruthMines.Results.CyclicTripleBasis

namespace TruthMines.Results.FixedOrderBases.Codec

variable {T J : Type} [Fintype J] [DecidableEq J] {L K C R : ℕ} {w : J ↪ T}
    (E : Codec w L K C R)

theorem enough_digits (k K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℕ, (3 / 4 : ℝ) ^ (L + 1) * (2 ^ k) ^ (K + 1) ≤ ε / 2 := by
  obtain ⟨L, h⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 2 / (2 ^ k) ^ (K + 1) by positivity)
    (show (3 / 4 : ℝ) < 1 by norm_num)
  refine ⟨L, ?_⟩
  rw [← le_div_iff₀ (by positivity)]
  exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ L)).trans h.le

private lemma gain {n m : ℕ} (hm : n ≤ m) (hn : 2 ≤ n) :
    (((n + 1).choose 2 : ℕ) : ℝ) ≤ 3 / 4 * (m : ℝ) ^ 2 := by
  have h : (((n + 1).choose 2 : ℕ) : ℝ) * 2 ≤ (n + 1 : ℝ) * n := by
    exact_mod_cast (show (n + 1).choose 2 * 2 ≤ (n + 1) * n by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      exact Nat.div_mul_le_self _ _)
  have he : (2 : ℝ) ≤ n := by exact_mod_cast hn
  apply le_trans (b := 3 / 4 * (n : ℝ) ^ 2)
  · nlinarith
  · gcongr

private theorem compression_power {k l m : ℕ} {u n a : ℝ} (hu : 0 ≤ u) (hn : 0 ≤ n)
    (ha : 0 ≤ a) (h : u ≤ 3 / 4 * a ^ 2) (h' : n ≤ a) :
    u ^ l * (n * n) ^ m * ((a ^ k) ^ l * ((2 * n) ^ k) ^ m) ≤
      ((3 / 4 : ℝ) ^ l * (2 ^ k) ^ m) * a ^ ((l + m) * (k + 2)) := by
  calc
    _ ≤ (3 / 4 * a ^ 2) ^ l * (a * a) ^ m * ((a ^ k) ^ l * ((2 * a) ^ k) ^ m) := by
      gcongr
    _ = _ := by
      rw [pow_mul a (l + m), pow_add a l m, mul_pow (a ^ l)]
      simp only [mul_pow, pow_add, pow_two]
      ring

theorem savings {ε : ℝ} (hε : 0 < ε) (hn : 2 ≤ E.s.N)
    (hl : (3 / 4 : ℝ) ^ (L + 1) * (2 ^ Fintype.card J) ^ (K + 1) ≤ ε / 2)
    (hm : (E.s.top : ℝ) ^ (length L K * dim J) ≤ 2 * E.Q) :
    ((outputs E.skew).card : ℝ) ≤ ε * E.Q := by
  apply (Nat.cast_le.mpr E.skew_bound).trans
  push_cast
  have ht : E.s.N ≤ E.s.top := Nat.le_add_right _ _
  apply le_trans (compression_power (by positivity) (by positivity) (by positivity)
    (gain ht hn) (Nat.cast_le.mpr ht))
  exact (mul_le_mul hl hm (by positivity) (by positivity)).trans (by ring_nf; exact le_rfl)

end TruthMines.Results.FixedOrderBases.Codec
