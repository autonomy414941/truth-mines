module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Nat.Factors
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Statements for the Polynomial Power-Saving Bound on Prime Divisors of Odd Perfect Numbers

States `Claim.prime_divisor_power_saving` and `Claim.largest_prime_factor_power_saving` in pure
Mathlib primitives: there exists `C > 0` such that every prime divisor `q` (and hence the largest
prime factor `P₁(N) = N.primeFactors.sup id`) of every odd perfect number `N` satisfies
`q ^ 163 ≤ C * N ^ 54` (`54 / 163 = 1 / 3 - 1 / 489`).
-/

@[expose] public section

namespace TruthMines.Results.OddPerfectPowerSaving

/-! ## Claims -/

/-- Unconditional polynomial power-saving upper bound below `N^{1/3}` for every prime divisor `q`
of an odd perfect number `N` (`54 / 163 = 1 / 3 - 1 / 489`). -/
def Claim.prime_divisor_power_saving : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ N q : ℕ,
    Odd N → ArithmeticFunction.sigma 1 N = 2 * N → q.Prime → q ∣ N →
      q ^ 163 ≤ C * N ^ 54

/-- Unconditional polynomial power-saving upper bound `P₁(N)^163 ≤ C * N^54` for the largest prime
factor `P₁(N) = N.primeFactors.sup id` of every odd perfect number `N`. -/
def Claim.largest_prime_factor_power_saving : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ N : ℕ,
    Odd N → ArithmeticFunction.sigma 1 N = 2 * N →
      (N.primeFactors.sup id) ^ 163 ≤ C * N ^ 54

end TruthMines.Results.OddPerfectPowerSaving
