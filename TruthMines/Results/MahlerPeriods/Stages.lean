module

public import TruthMines.Results.MahlerPeriods.AnalyticValues
import Mathlib.Data.Nat.Log

/-!
# Sampling a geometric orbit

At the chosen stages the power of the argument is small enough for the
analytic approximation, but still small enough as an *exponent* to give
linear logarithmic height. Neither the base nor the initial argument
needs to be shared by different values to which we apply the theorem.
-/

public section
noncomputable section

open TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

namespace TruthMines.MahlerPeriods
open TruthMines.Core.Combinatorics.Words (Sampling)

open Filter

/-- Sample the orbit at exponents comparable to the index. -/
theorem exists_stages [Sampling] {q : ℕ} (hq : 1 < q) {a : ℂ} (ha : ‖a‖ < 1) :
    ∃ (s : ℕ → ℕ) (L : ℝ), 0 ≤ L ∧
      (∀ᶠ n in atTop, (q : ℝ) ^ s n ≤ L * n) ∧
      (fun n => a ^ (q ^ s n)) ∈ growth (-1) := by
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (Real.exp_pos (-1)) ha
  let s (n : ℕ) := Nat.log q ((m + 1) * n) + 1
  refine ⟨s, ((m + 1) * q : ℕ), Nat.cast_nonneg _, ?_, mem_growth ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hu := Nat.mul_le_mul_right q (Nat.pow_log_le_self q
      (show (m + 1) * n ≠ 0 by positivity))
    rw [mul_right_comm (m + 1) n] at hu
    change q ^ s n ≤ (m + 1) * q * n at hu
    exact_mod_cast hu
  · apply Eventually.of_forall
    intro n
    have hlo : m * n ≤ q ^ s n :=
      (Nat.mul_le_mul_right n (Nat.le_succ m)).trans
        (Nat.lt_pow_succ_log_self hq ((m + 1) * n)).le
    rw [norm_pow, scale, mul_comm, Real.exp_nat_mul]
    refine (pow_le_pow_of_le_one (norm_nonneg _) ha.le hlo).trans ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) hm.le _

end TruthMines.MahlerPeriods
