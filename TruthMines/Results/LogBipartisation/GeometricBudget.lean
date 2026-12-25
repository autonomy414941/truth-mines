module

public import TruthMines.Results.LogBipartisation.BlockBudget

/-!
# Summing the deletion budget over rapidly growing blocks

Earlier blocks have a geometric sum of bottom perimeters. There can be
only one block in the transition range m ≤ n < 2^m.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.LogBipartisation

namespace Rings

open SimpleGraph

def size : ℕ → ℕ
  | 0 => 3
  | k+1 => 2 * 2^(size k) + 1

lemma size_gap (k : ℕ) : 2^(size k) < size (k+1) := by
  rw [size]
  omega

lemma size_double (k : ℕ) : 2 * size k ≤ size (k+1) := by
  have := Nat.lt_two_pow_self (n := size k)
  rw [size]
  omega

lemma size_lower (k : ℕ) : k+3 ≤ size k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have := size_double k
    omega

lemma odd_size (k : ℕ) : size k % 2 = 1 := by
  cases k <;> rw [size]
  omega

private lemma complete_sum (k n : ℕ) (h : 2^(size k) ≤ n) :
    ∑ i ∈ range (k+1), cost (size i) n ≤ 12 * size k := by
  have h₀ : ¬ n < size k := by
    have := Nat.lt_two_pow_self (n := size k)
    omega
  rw [sum_range_succ, cost, ite_eq_right h₀, ite_eq_left h]
  induction k with
  | zero => rw [sum_range_zero]; omega
  | succ k ih =>
    have hd := size_double k
    have hp := size_gap k
    have hn : 2^(size k) ≤ n := by omega
    have hn' : ¬ n < size k := by omega
    specialize ih hn hn'
    rw [sum_range_succ, cost, ite_eq_right hn', ite_eq_left hn]
    omega

private lemma before_partial (k n : ℕ) (h : size k ≤ n) :
    ∑ i ∈ range k, cost (size i) n ≤ 12 * Nat.log 2 n := by
  cases k with
  | zero => simp
  | succ k =>
    have hm := (size_gap k).trans_le h
    have hl := Nat.log_mono_right (b := 2) hm.le
    rw [Nat.log_pow (by decide)] at hl
    exact (complete_sum k n hm.le).trans (Nat.mul_le_mul_left _ hl)

lemma sum_budget (k n : ℕ) :
    ∑ i ∈ range k, cost (size i) n ≤ 20 * Nat.log 2 n := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases h : 2^(size k) ≤ n
    · have hl := Nat.log_mono_right (b := 2) h
      rw [Nat.log_pow (by decide)] at hl
      apply (complete_sum k n h).trans
      omega
    rw [sum_range_succ, cost, ite_eq_right h]
    split
    · simpa using ih
    next hn =>
      have := size_lower k
      have := Nat.log_pos (by decide : 1 < 2) (show 2 ≤ n by omega)
      have := before_partial k n (by omega)
      omega

end Rings
end TruthMines.Results.LogBipartisation
