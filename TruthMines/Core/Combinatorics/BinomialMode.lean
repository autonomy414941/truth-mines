module

public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A largest term of an integer binomial expansion

Bound the sum by the number of terms times a term whose
index lies between the two changes of monotonicity.
-/

@[expose] public section

open Finset

namespace TruthMines.Core.Combinatorics.BinomialMode

def term (u v n k : ℕ) := u^k * v^(n-k) * n.choose k

private lemma adjacent (u v n k : ℕ) (hk : k < n) :
    term u v n (k+1) * ((k+1)*v) = term u v n k * ((n-k)*u) := by
  unfold term
  calc
    _ = u^k * u * (v^(n-(k+1))*v) * (n.choose (k+1)*(k+1)) := by
      rw [pow_succ]; ring
    _ = _ := by
      rw [← pow_succ v, show n-(k+1)+1 = n-k by omega, Nat.choose_succ_right_eq]
      ring

theorem peak {u v n m : ℕ} (hv : 0 < v) (hm : m ≤ n)
    (lo : m*(u+v) ≤ (n+1)*u) (hi : (n+1)*u ≤ (m+1)*(u+v)) :
    (u+v)^n ≤ (n+1)*term u v n m := by
  have up (k : ℕ) (h : k < m) : term u v n k ≤ term u v n (k+1) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.succ_pos k) hv)
    rw [adjacent u v n k (by omega)]
    apply Nat.mul_le_mul_left
    have hl := (Nat.mul_le_mul_right (u+v) (show k+1 ≤ m by omega)).trans lo
    nlinarith only [hl, congrArg (· * u) (Nat.sub_add_cancel (by omega : k ≤ n))]
  have down (k : ℕ) (h : m ≤ k) (hk : k < n) : term u v n (k+1) ≤ term u v n k := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.succ_pos k) hv)
    rw [adjacent u v n k hk]
    apply Nat.mul_le_mul_left
    have hh := hi.trans (Nat.mul_le_mul_right (u+v) (Nat.succ_le_succ h))
    nlinarith only [hh, congrArg (· * u) (Nat.sub_add_cancel hk.le)]
  calc
    _ = ∑ i ∈ range (n+1), term u v n i := by simp [term, add_pow]
    _ ≤ ∑ _i ∈ range (n+1), term u v n m := by
      apply sum_le_sum
      intro i hi'
      have hi'' : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi')
      rcases le_total i m with h | h
      · have grow (k : ℕ) (hk : i ≤ k) (hm' : k ≤ m) : term u v n i ≤ term u v n k := by
          induction k, hk using Nat.le_induction with
          | base => exact le_rfl
          | succ k _ ih => exact (ih (by omega)).trans (up k hm')
        exact grow m h le_rfl
      · induction i, h using Nat.le_induction with
        | base => exact le_rfl
        | succ i h ih =>
          exact (down i h hi'').trans (ih (mem_range.mpr (by omega)) (by omega))
    _ = _ := by simp

end TruthMines.Core.Combinatorics.BinomialMode
