module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Statements for Linear Prime Multiplicity Lower Bounds on Odd Perfect Numbers

Defines `IsOddPerfect` and states the unconditional linear lower bounds on `Ω(N)` in terms of
`ω(N)` for odd perfect numbers, both in general and when `3 ∤ N`, together with the non-unit
Euler-exponent tightenings, rational-slope formulations, strict pointwise dominance over
Clayton–Hansen (2023), and the bundled `OddPerfectLinearMultiplicityBounds` claim.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.OddPerfectPrimeMultiplicity

/-- A natural number `N` is an **odd perfect number** if `N` is odd and `σ₁(N) = 2 N`. -/
def IsOddPerfect (N : ℕ) : Prop :=
  Odd N ∧ ArithmeticFunction.sigma 1 N = 2 * N

/-! ## Claims -/

/-- Unconditional general linear multiplicity bound: `51 * ω(N) ≤ 19 * Ω(N) + 96`. -/
def Claim.odd_perfect_multiplicity_bound : Prop :=
  ∀ {N : ℕ}, IsOddPerfect N →
    51 * ArithmeticFunction.cardDistinctFactors N ≤
      19 * ArithmeticFunction.cardFactors N + 96

/-- Unconditional `3 ∤ N` linear multiplicity bound: `78 * ω(N) ≤ 29 * Ω(N) + 69`. -/
def Claim.odd_perfect_not_dvd_three_multiplicity_bound : Prop :=
  ∀ {N : ℕ}, IsOddPerfect N → ¬ (3 ∣ N) →
    78 * ArithmeticFunction.cardDistinctFactors N ≤
      29 * ArithmeticFunction.cardFactors N + 69

/-- General non-unit Euler-exponent bound: `51 * ω(N) ≤ 19 * Ω(N) + 37`. -/
def Claim.odd_perfect_nonunit_euler_bound : Prop :=
  ∀ {N : ℕ}, IsOddPerfect N →
    (∀ p₀ ∈ N.primeFactors, Odd (N.factorization p₀) → 1 < N.factorization p₀) →
    51 * ArithmeticFunction.cardDistinctFactors N ≤
      19 * ArithmeticFunction.cardFactors N + 37

/-- `3 ∤ N` non-unit Euler-exponent bound: `78 * ω(N) + 21 ≤ 29 * Ω(N)`. -/
def Claim.odd_perfect_not_dvd_three_nonunit_euler_bound : Prop :=
  ∀ {N : ℕ}, IsOddPerfect N → ¬ (3 ∣ N) →
    (∀ p₀ ∈ N.primeFactors, Odd (N.factorization p₀) → 1 < N.factorization p₀) →
    78 * ArithmeticFunction.cardDistinctFactors N + 21 ≤
      29 * ArithmeticFunction.cardFactors N

/-- Rational-slope formulation of `odd_perfect_multiplicity_bound`. -/
def Claim.odd_perfect_multiplicity_rat_bound : Prop :=
  ∀ {N : ℕ}, IsOddPerfect N →
    (51 : ℚ) / 19 * (ArithmeticFunction.cardDistinctFactors N : ℚ) - 96 / 19 ≤
      (ArithmeticFunction.cardFactors N : ℚ)

/-- Rational-slope formulation of `odd_perfect_not_dvd_three_multiplicity_bound`. -/
def Claim.odd_perfect_not_dvd_three_rat_bound : Prop :=
  ∀ {N : ℕ}, IsOddPerfect N → ¬ (3 ∣ N) →
    (78 : ℚ) / 29 * (ArithmeticFunction.cardDistinctFactors N : ℚ) - 69 / 29 ≤
      (ArithmeticFunction.cardFactors N : ℚ)

/-- Strict pointwise dominance over Clayton–Hansen (2023) Theorem 1.1 for every `w ≥ 0`. -/
def Claim.odd_perfect_strictly_improves_clayton_hansen : Prop :=
  ∀ (w : ℚ), 0 ≤ w →
    (99 : ℚ) / 37 * w - 187 / 37 < (51 : ℚ) / 19 * w - 96 / 19

/-- Strict pointwise dominance over Clayton–Hansen (2023) Theorem 1.2 for every `w ≥ 0`. -/
def Claim.odd_perfect_not_dvd_three_strictly_improves_clayton_hansen : Prop :=
  ∀ (w : ℚ), 0 ≤ w →
    (51 : ℚ) / 19 * w - 46 / 19 < (78 : ℚ) / 29 * w - 69 / 29

/-- Bundled world-record linear multiplicity lower bounds for odd perfect numbers. -/
def Claim.oddPerfectLinearMultiplicityBounds : Prop :=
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

end TruthMines.Results.OddPerfectPrimeMultiplicity
