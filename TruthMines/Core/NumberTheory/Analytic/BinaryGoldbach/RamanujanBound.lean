module

public import TruthMines.Core.NumberTheory.Analytic.ThreePrimes.RamanujanSum

/-!
# Ramanujan sums on average

`|c_q(n)|` can be as large as `φ(q)`, but its average over `n ≤ N` is at most the number of divisors
of `q` (`sum_norm_ramanujanSum_le`). This makes the tail of the binary singular series small for
almost all `n`.

## References

* R. C. Vaughan, *The Hardy–Littlewood Method*, §3.2.
-/

@[expose] public section

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace TruthMines.Core.NumberTheory.Analytic

/-- `|c_q(n)|` is at most the sum of the common divisors of `q` and `n`. -/
theorem norm_ramanujanSum_le_sum_divisors (q n : ℕ) :
    ‖ramanujanSum q n‖ ≤ ∑ d ∈ q.divisors with d ∣ n, (d : ℝ) := by
  rw [ramanujanSum_eq_divisorCoeff_mul_moebius, Complex.norm_real, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal fun a b ↦ divisorCoeff n a * (μ : ArithmeticFunction ℝ) b,
    sum_filter]
  refine (norm_sum_le _ _).trans (sum_le_sum fun d _ ↦ ?_)
  rw [norm_mul, divisorCoeff_apply, intCoe_apply]
  have h1 : ‖((μ (q / d) : ℤ) : ℝ)‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    exact_mod_cast abs_moebius_le_one
  split_ifs with h
  · rw [Real.norm_of_nonneg (Nat.cast_nonneg d)]
    exact mul_le_of_le_one_right (Nat.cast_nonneg d) h1
  · simp

/-- On average over `n ≤ N`, `|c_q(n)|` is at most the number of divisors of `q`. -/
theorem sum_norm_ramanujanSum_le (q N : ℕ) :
    ∑ n ∈ Ioc 0 N, ‖ramanujanSum q n‖ ≤ N * #q.divisors := by
  calc ∑ n ∈ Ioc 0 N, ‖ramanujanSum q n‖
      ≤ ∑ n ∈ Ioc 0 N, ∑ d ∈ q.divisors, if d ∣ n then (d : ℝ) else 0 :=
        sum_le_sum fun n _ ↦ (norm_ramanujanSum_le_sum_divisors q n).trans_eq (sum_filter _ _)
    _ = ∑ d ∈ q.divisors, ∑ n ∈ Ioc 0 N, if d ∣ n then (d : ℝ) else 0 := sum_comm
    _ ≤ ∑ _d ∈ q.divisors, (N : ℝ) := sum_le_sum fun d _ ↦ by
        rw [← sum_filter, sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul]
        exact_mod_cast Nat.div_mul_le_self N d
    _ = N * #q.divisors := by rw [sum_const, nsmul_eq_mul, mul_comm]

end TruthMines.Core.NumberTheory.Analytic
