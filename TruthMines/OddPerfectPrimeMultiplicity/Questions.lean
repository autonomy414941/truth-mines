import TruthMines.Frontier
import TruthMines.OddPerfectPrimeMultiplicity.MultiplicityBounds

/-!
# Named Questions and Frontier for Odd Perfect Number Prime Multiplicity Bounds

This module registers for `#frontier`:

* `OddPerfectNumberConjecture` (**open**): no odd perfect number exists
  (`∀ N : ℕ, ¬ IsOddPerfect N`, where `IsOddPerfect N ↔ Odd N ∧ σ₁(N) = 2 N`).
* `OddPerfectLinearMultiplicityBounds` (**settled** by `oddPerfectLinearMultiplicityBounds_proved`):
  every odd perfect number `N` satisfies
  `51 * ω(N) ≤ 19 * Ω(N) + 96` (equivalently `(51 / 19 : ℚ) * ω(N) - 96 / 19 ≤ Ω(N)`),
  and every odd perfect number `N` with `3 ∤ N` satisfies
  `78 * ω(N) ≤ 29 * Ω(N) + 69` (equivalently `(78 / 29 : ℚ) * ω(N) - 69 / 29 ≤ Ω(N)`),
  together with the non-unit Euler-exponent tightenings (`51 * ω(N) ≤ 19 * Ω(N) + 37` and
  `78 * ω(N) + 21 ≤ 29 * Ω(N)`) and strict pointwise dominance for all `w ≥ 0` over the best
  published linear bounds of Clayton and Hansen (*Integers* 23 (2023), #A79, Theorems 1.1 and 1.2).
-/

set_option autoImplicit false

namespace TruthMines.OddPerfectPrimeMultiplicity

/-! ## Open benchmark conjecture -/

/-- **Odd Perfect Number Conjecture**: there is no odd natural number `N` with `σ₁(N) = 2 N`. -/
@[open_question, search_keys "odd perfect number" "OddPerfect" "Euler odd perfect" "ArithmeticFunction.sigma" "sum of divisors"]
def OddPerfectNumberConjecture : Prop :=
  ∀ N : ℕ, ¬ IsOddPerfect N

/-! ## Settled world-record linear multiplicity bounds -/

/-- **World-Record Linear Multiplicity Lower Bounds for Odd Perfect Numbers**:
1. Unconditional general bound: `51 * ω(N) ≤ 19 * Ω(N) + 96`
   (`(51 / 19 : ℚ) * ω(N) - 96 / 19 ≤ Ω(N)`).
2. Unconditional `3 ∤ N` bound: `78 * ω(N) ≤ 29 * Ω(N) + 69`
   (`(78 / 29 : ℚ) * ω(N) - 69 / 29 ≤ Ω(N)`).
3. Non-unit Euler-exponent bounds (`v_{p₀}(N) > 1`, hence `v_{p₀}(N) ≥ 5`):
   `51 * ω(N) ≤ 19 * Ω(N) + 37` in general and `78 * ω(N) + 21 ≤ 29 * Ω(N)` when `3 ∤ N`.
4. Strict pointwise improvement over Clayton–Hansen (2023) Theorems 1.1 (`99/37 · w - 187/37`)
   and 1.2 (`51/19 · w - 46/19`) for every `w ≥ 0`. -/
@[open_question, search_keys "Clayton Hansen" "2303.11974" "odd perfect number" "cardFactors" "cardDistinctFactors" "prime factors of an odd perfect number"]
def OddPerfectLinearMultiplicityBounds : Prop :=
  (∀ N : ℕ, IsOddPerfect N →
    51 * ArithmeticFunction.cardDistinctFactors N ≤
      19 * ArithmeticFunction.cardFactors N + 96) ∧
  (∀ N : ℕ, IsOddPerfect N → ¬ (3 ∣ N) →
    78 * ArithmeticFunction.cardDistinctFactors N ≤
      29 * ArithmeticFunction.cardFactors N + 69) ∧
  (∀ N : ℕ, IsOddPerfect N →
    (∀ p₀ ∈ N.primeFactors, Odd (N.factorization p₀) → 1 < N.factorization p₀) →
    51 * ArithmeticFunction.cardDistinctFactors N ≤
      19 * ArithmeticFunction.cardFactors N + 37) ∧
  (∀ N : ℕ, IsOddPerfect N → ¬ (3 ∣ N) →
    (∀ p₀ ∈ N.primeFactors, Odd (N.factorization p₀) → 1 < N.factorization p₀) →
    78 * ArithmeticFunction.cardDistinctFactors N + 21 ≤
      29 * ArithmeticFunction.cardFactors N) ∧
  (∀ N : ℕ, IsOddPerfect N →
    (51 : ℚ) / 19 * (ArithmeticFunction.cardDistinctFactors N : ℚ) - 96 / 19 ≤
      (ArithmeticFunction.cardFactors N : ℚ)) ∧
  (∀ N : ℕ, IsOddPerfect N → ¬ (3 ∣ N) →
    (78 : ℚ) / 29 * (ArithmeticFunction.cardDistinctFactors N : ℚ) - 69 / 29 ≤
      (ArithmeticFunction.cardFactors N : ℚ)) ∧
  (∀ w : ℚ, 0 ≤ w → (99 : ℚ) / 37 * w - 187 / 37 < (51 : ℚ) / 19 * w - 96 / 19) ∧
  (∀ w : ℚ, 0 ≤ w → (51 : ℚ) / 19 * w - 46 / 19 < (78 : ℚ) / 29 * w - 69 / 29)

/-- Proof of `OddPerfectLinearMultiplicityBounds`. -/
theorem oddPerfectLinearMultiplicityBounds_proved : OddPerfectLinearMultiplicityBounds :=
  ⟨fun _ hN => odd_perfect_multiplicity_bound hN,
   fun _ hN h3 => odd_perfect_not_dvd_three_multiplicity_bound hN h3,
   fun _ hN he => odd_perfect_nonunit_euler_bound hN he,
   fun _ hN h3 he => odd_perfect_not_dvd_three_nonunit_euler_bound hN h3 he,
   fun _ hN => odd_perfect_multiplicity_rat_bound hN,
   fun _ hN h3 => odd_perfect_not_dvd_three_rat_bound hN h3,
   odd_perfect_strictly_improves_clayton_hansen,
   odd_perfect_not_dvd_three_strictly_improves_clayton_hansen⟩

end TruthMines.OddPerfectPrimeMultiplicity
