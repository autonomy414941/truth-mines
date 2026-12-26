module

import Mathlib.Analysis.SpecificLimits.Normed

/-! # A bounded ratio somewhere in a sequence of polynomial growth -/

public section

namespace TruthMines.MahlerPeriods

open Filter

theorem slow_growth (r : ℕ → ℕ) {C d : ℕ}
    (hp : 0 < r 0) (hr : ∀ m, r m ≤ C * (m + 1) ^ d) (N : ℕ) :
    ∃ m, r (m + N) ≤ 2 * r m := by
  by_contra! h
  have he (j : ℕ) : 2 ^ j ≤ r (j * N) := by
    induction j with
    | zero => rw [pow_zero, zero_mul]; exact hp
    | succ j ih =>
      rw [Nat.succ_mul j, pow_succ']
      exact (Nat.mul_le_mul_left 2 ih).trans (h _).le
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1 : ℝ) < 2)).const_mul
    ((C * (N + 1) ^ d : ℕ) : ℝ)
  rw [mul_zero] at ht
  obtain ⟨j, hj, hj'⟩ := ((ht.eventually (gt_mem_nhds zero_lt_one)).and
    (eventually_gt_atTop 0)).exists
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at hj
  have hh : C * (N + 1) ^ d * j ^ d < 2 ^ j := by exact_mod_cast hj
  apply hh.not_ge
  apply (he j).trans ((hr _).trans _)
  rw [mul_assoc, ← mul_pow, add_mul, one_mul, mul_comm N]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

end TruthMines.MahlerPeriods
