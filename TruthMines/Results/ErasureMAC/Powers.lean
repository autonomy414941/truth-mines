module

public import TruthMines.Results.ErasureMAC.Entropy

/-!
# The gain in agreement probability when two letters are merged
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ErasureMAC

open Finset Function Real
open scoped Classical

variable {x y : ℝ} {s : ℕ}

/-- The two pure terms and all the terms with just one letter in
the minority. For at least three draws these events are disjoint. -/
theorem minority (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 3 ≤ s) :
    x^s+y^s + s * (x^(s-1)*y + y^(s-1)*x) ≤ (x+y)^s := by
  induction s, hs using Nat.le_induction with
  | base => norm_num; exact le_of_eq (by ring)
  | succ n hn ih =>
    have h := mul_le_mul_of_nonneg_right ih (add_nonneg hx hy)
    have hnx : x^(n-1)*x = x^n := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have hny : y^(n-1)*y = y^n := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [Nat.add_sub_cancel, pow_succ, pow_succ y n, pow_succ (x+y) n, Nat.cast_add, Nat.cast_one]
    have hl := show 0 ≤ (n:ℝ)*(x^(n-1)*y^2+y^(n-1)*x^2) by positivity
    linarith [congrArg (fun t ↦ n * y * t) hnx,congrArg (fun t ↦ n * x * t) hny]

theorem remainder_large (hx : 0 < x) (hy : x ≤ 2*y) (hs : 3 ≤ s) :
    x^s < (x+y)^s - x^s - y^s := by
  have hp : 0 < y := by linarith
  have he : x^(s-1)*x = x^s := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  have hn : (3:ℝ) ≤ s := by exact_mod_cast hs
  have hi := mul_lt_mul_of_pos_left (show x < s*y by nlinarith) (pow_pos hx (s-1))
  linarith [minority hx.le hp.le hs, show 0 ≤ (s:ℝ)*y^(s-1)*x by positivity]

variable {I : Type}

theorem powers_le (T : Finset I) (p : I → ℝ) (hp : ∀ i ∈ T, 0 ≤ p i) (hs : s ≠ 0) :
    ∑ i ∈ T, p i ^ s ≤ (∑ i ∈ T, p i)^s := by
  induction T using Finset.induction_on with
  | empty => simp [hs]
  | @insert i T hi ih =>
    have ht (j) (hj : j ∈ T) := hp j (mem_insert_of_mem hj)
    rw [sum_insert hi, sum_insert hi]
    exact (add_le_add_right (ih ht) _).trans
      (pow_add_pow_le (hp i (mem_insert_self ..)) (sum_nonneg ht) hs)

end TruthMines.Results.ErasureMAC
