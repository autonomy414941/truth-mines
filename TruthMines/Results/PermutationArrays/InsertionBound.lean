module

public import TruthMines.Results.PermutationArrays.BlockBound
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-!
# An upper bound for parallel insertion at arbitrary field sizes

For each block and any one symbol, the pair of its position and displaced
value determines the row. The block size is also at most the field size.
Combining these two bounds and summing gives the exponent 3/2.
-/

@[expose] public section

open Finset
open scoped Classical

namespace TruthMines.Results.PermutationArrays

variable {q r m : ℕ}

private lemma block_estimate {s c : ℕ} (size : s ≤ q) (support : 4 * s ≤ c ^ 2) :
    2 * (s : ℝ) ≤ √(q : ℝ) * c := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have h : 2 ^ 2 * s ^ 2 ≤ q * c ^ 2 := by
    nlinarith only [Nat.mul_le_mul size support]
  exact_mod_cast h

/-- Only fully inserted rows in the translation-block model are bounded here.
The maximum size of unrestricted permutation arrays may be larger. -/
theorem HasParallelInsertion.sqrt_bound (h : HasParallelInsertion q r m) (hr : 1 ≤ r) :
    (m : ℝ) ≤ q * √(q : ℝ) := by
  obtain ⟨E, I, W, _, _, _, _, hE, hW, ⟨P⟩⟩ := h
  let j : Fin r := ⟨0, hr⟩
  have cost : ∑ i, P.cost i j ≤ q + q := by
    rw [← hE]
    simp only [ParallelInsertion.cost, sum_add_distrib]
    exact Nat.add_le_add (P.total_support _) (P.total_support _)
  have total : ∑ i, (P.cost i j : ℝ) ≤ (q : ℝ) + q := by exact_mod_cast cost
  have charge (i : I) := block_estimate ((P.size_le i).trans_eq hE) (P.cost_bound i j)
  have rows : ∑ i, ((P.rows i).card : ℝ) = m := by exact_mod_cast P.total_size.trans hW
  have bound := sum_le_sum (s := univ) (fun i _ => charge i)
  rw [← mul_sum, ← mul_sum, rows] at bound
  linarith only [bound, mul_le_mul_of_nonneg_left total (Real.sqrt_nonneg (q : ℝ))]

end TruthMines.Results.PermutationArrays
