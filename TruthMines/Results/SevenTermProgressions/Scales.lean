module

public import TruthMines.Results.SevenTermProgressions.Counting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit scales

For parameter n take 48n linear digits, 10n quadratic digits and 4n
quartic digits. The leading scales of the two larger bases are chosen
so that their squares fit inside the next intervals. The height grows
as 266^(480 n³). Only a polynomial factor remains outside the n-th
power of the fixed loss ratio.
-/

@[expose] public section

open Finset

namespace TruthMines.Results.SevenTermProgressions

def numerator : ℤ := 120000^48 * 720^10 * 266^4

def denominator : ℤ := 89982^48 * 184^10 * 8^4

def overhead (n : ℕ) : ℤ := 2 * fee 120000 (48*n) * fee 720 (10*n)

theorem overhead_pos (n : ℕ) : 0 < overhead n := by
  unfold overhead
  exact mul_pos (mul_pos (by decide) (fee_pos _ _)) (fee_pos _ _)

theorem price : numerator^25 ≤ 2^1496 * denominator^25 := by decide +kernel

theorem height : (2 : ℤ)^3866 ≤ 266^480 := by decide +kernel

private theorem scale₂ (n : ℕ) : ((266 : ℤ)^(10*n^2))^2 ≤ (720*266^(2*n))^(10*n) := by
  calc
    _ = ((266 : ℤ)^(2*n))^(10*n) := by rw [← pow_mul, ← pow_mul]; ring_nf
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith [show 0 < (266 : ℤ)^(2*n) by positivity]) _

private theorem scale₁ (n : ℕ) : (2 : ℤ)^(3866*n^3) ≤ (120000*266^(10*n^2))^(48*n) := by
  rw [pow_mul]
  calc
    _ ≤ ((266 : ℤ)^480)^(n^3) := pow_le_pow_left₀ (by positivity) height _
    _ = ((266 : ℤ)^(10*n^2))^(48*n) := by rw [← pow_mul, ← pow_mul]; ring_nf
    _ ≤ _ := pow_le_pow_left₀ (by positivity)
      (by linarith [show 0 < (266 : ℤ)^(10*n^2) by positivity]) _

theorem finite_bound {N : ℕ} (hN : 0 < N) (n : ℕ) (hn : (N : ℤ) ≤ 2^(3866*n^3)) :
    ∃ S : Finset ℕ, S ⊆ Icc 1 N ∧
      (∀ a r : ℕ, (∀ i : ℕ, i < 7 → a + i * r ∈ S) → r = 0) ∧
      denominator^n * N ≤ numerator^n * overhead n * #S := by
  have E : ((266 : ℤ)^(2*n))^2 = 266^(4*n) := by rw [← pow_mul]; ring_nf
  have T : (8 : ℤ)^(4*n) * 266^(4*n) ≤
      266^(4*n) * #(words 266 alphabet (4*n)) := by
    rw [words_card (by decide) alphabet_bound, alphabet_card, Nat.cast_pow, Nat.cast_ofNat,
      mul_comm]
  obtain ⟨A,hA,ha,hr⟩ := quadratic_stage (B := 266^(2*n)) (R := 8^(4*n)) (T := 266^(4*n))
    (by positivity) (10*n) E.le (by positivity) (by positivity)
    (words_bound (by decide) alphabet_bound) (quartic_words (4*n)) T
  have h : 0 < fee 720 (10*n) := fee_pos _ _
  obtain ⟨B,hB,hb,hb'⟩ := linear_stage (by positivity) (48*n) (scale₂ n)
    (R := 184^(10*n)*8^(4*n)) (T := 720^(10*n)*266^(4*n)*fee 720 (10*n))
    (by positivity) (by positivity) hA ha hr
  have h' : 0 < fee 120000 (48*n) := fee_pos _ _
  obtain ⟨S,hS,hs,h⟩ := finish hN (hn.trans (scale₁ n))
    (R := 89982^(48*n)*(184^(10*n)*8^(4*n)))
    (T := 120000^(48*n)*(720^(10*n)*266^(4*n)*fee 720 (10*n))*fee 120000 (48*n))
    (by positivity) hB hb hb'
  refine ⟨S,hS,hs,?_⟩
  have D : denominator^n = 89982^(48*n)*(184^(10*n)*8^(4*n)) := by
    unfold denominator
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_assoc]
  have C : numerator^n * overhead n =
      2*(120000^(48*n)*(720^(10*n)*266^(4*n)*fee 720 (10*n))*fee 120000 (48*n)) := by
    unfold numerator overhead
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    ring
  rwa [D,C]

end TruthMines.Results.SevenTermProgressions
