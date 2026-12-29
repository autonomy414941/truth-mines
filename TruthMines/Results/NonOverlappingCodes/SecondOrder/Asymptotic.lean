/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.SecondOrder.Upper
public import TruthMines.Results.NonOverlappingCodes.SecondOrder.Lower

/-!
# The second term for maximum non-overlapping codes

The normalized optimum has a positive logarithmic correction.
Both bounds are uniform over alphabets, including alphabets that
vary with the length.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.SecondOrder

open Finset
noncomputable section

/-- The second-order expansion for the optimum over actual codes,
with an absolute error constant and an explicit starting length. -/
theorem logarithmic_correction {q n : ℕ} (hq : 2 ≤ q) (hn : 1024 ≤ n) :
    |(n:ℝ) * maxNonOverlappingCard q n / (q:ℝ)^n -
      (1-1/q)/Real.exp 1 * (1 + (Real.log n / Real.log q) / n)| ≤ 68/n := by
  have hn' : 0 < (n:ℝ) := by positivity
  rw [le_div_iff₀ hn']
  conv_lhs => rhs; rw [← abs_of_pos hn']
  have hl := lower hq hn
  have hu := upper hq hn
  unfold alphabetLog at hl hu
  rw [← abs_mul, sub_mul, mul_assoc ((1-1/(q:ℝ))/Real.exp 1), add_mul,
    div_mul_cancel₀ _ hn'.ne', one_mul]
  have he : (n:ℝ) * maxNonOverlappingCard q n / (q:ℝ)^n * n =
      (n:ℝ)^2 * maxNonOverlappingCard q n / (q:ℝ)^n := by ring
  rw [he, abs_le]
  constructor <;> linarith

end

end TruthMines.NonOverlappingCodes.SecondOrder
