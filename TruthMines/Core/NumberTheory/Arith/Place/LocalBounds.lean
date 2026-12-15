-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702ba), Transcendence/Schanuel/Places/Height.
-- Modified for Truth Mines and Lean 4.35.0. Use normalized number-field
-- places, separate a constant term, and allow a common absolute bound.
module

public import TruthMines.Core.NumberTheory.Arith.Place.Defs

/-!
# Finite sums at number-field places

Only at infinite places is there a cost for the number of summands.
Keeping the constant term separate also covers the empty sum.
-/

public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Arith.Place

open Real
open scoped Classical

variable {K ι : Type*} [Field K] [NumberField K] (v : Place K)

/-- The archimedean cost of the number of summands, with a constant term. -/
theorem sum_with_constant_le {x : K} {s : Finset ι} {f : ι → K} {B : ℝ}
    (hx : v.abv x ≤ B) (hf : ∀ i ∈ s, v.abv (f i) ≤ B) :
    v.abv (x + ∑ i ∈ s, f i) ≤ if v.IsInf then (s.card + 1 : ℝ) * B else B := by
  split
  · rw [add_mul, one_mul, add_comm _ B]
    refine (v.abv.add_le ..).trans (add_le_add hx ((v.abv.sum_le ..).trans ?_))
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ hf
  · rename_i h
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa only [Finset.sum_empty, add_zero] using hx
    have hu := v.isNonarchimedean h
    exact (hu ..).trans (max_le hx ((hu.apply_sum_le_sup hs).trans (Finset.sup'_le _ _ hf)))

/-- A local exponential bound controls the nonnegative contribution to height. -/
theorem log_max_le {x : K} {r : ℝ} (hr : 0 ≤ r) (hx : v.abv x ≤ exp r) :
    log (max (v.abv x) 1) ≤ r :=
  (log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_right ..))).mpr
    (max_le hx (one_le_exp_iff.mpr hr))

end TruthMines.Core.NumberTheory.Arith.Place
