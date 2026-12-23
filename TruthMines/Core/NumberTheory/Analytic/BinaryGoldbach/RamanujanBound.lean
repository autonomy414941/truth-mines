module

public import TruthMines.Core.NumberTheory.Analytic.ThreePrimes.RamanujanSum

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

end TruthMines.Core.NumberTheory.Analytic
