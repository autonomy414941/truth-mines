module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Divisors

/-!
# Definitions and Claims for Primitive Weird Prime Powers and Hasler's Primitivity Criterion

Declares the arithmetic definitions (`divisorSum`, `omegaCount`, `maxPrimeFactor`, `IsAbundant`,
`IsDeficient`, `IsSemiperfect`, `IsWeird`, `IsPrimitiveAbundant`, `IsPrimitiveWeird`) and the
three settled headline claims for primitive weird prime powers (`arXiv:1802.07178` §6, OEIS
`A002975`, MathOverflow #506281).
-/

set_option autoImplicit false

open scoped BigOperators

@[expose] public section

namespace TruthMines.Results.PrimitiveWeirdPrimePowers

/-- Sum of positive divisors `σ₁(n)` of a natural number `n`. -/
def divisorSum (n : ℕ) : ℕ :=
  ArithmeticFunction.sigma 1 n

/-- Number of prime factors of `n` counted with multiplicity (`Ω(n)`). -/
def omegaCount (n : ℕ) : ℕ :=
  n.factorization.support.sum n.factorization

/-- Largest prime factor `P⁺(n)` of `n` (`0` when `n ≤ 1`). -/
def maxPrimeFactor (n : ℕ) : ℕ :=
  n.primeFactors.sup id

/-- A positive integer `n` is abundant if `2n < σ(n)`. -/
def IsAbundant (n : ℕ) : Prop :=
  1 ≤ n ∧ 2 * n < divisorSum n

/-- A positive integer `n` is deficient if `σ(n) < 2n`. -/
def IsDeficient (n : ℕ) : Prop :=
  1 ≤ n ∧ divisorSum n < 2 * n

/-- A positive integer `n` is semiperfect (pseudoperfect) if it equals the sum of a subset of its
proper positive divisors. -/
def IsSemiperfect (n : ℕ) : Prop :=
  1 ≤ n ∧ ∃ S : Finset ℕ, S ⊆ n.properDivisors ∧ ∑ d ∈ S, d = n

/-- A positive integer `n` is weird (Benkoski–Erdős 1974, OEIS `A006037`) if it is abundant and not
semiperfect. -/
def IsWeird (n : ℕ) : Prop :=
  IsAbundant n ∧ ¬ IsSemiperfect n

/-- A positive integer `n` is primitive abundant (Amato–Hasler–Melfi–Parton 2019, Definition 2.1,
OEIS `A071395`) if `n` is abundant and every proper positive divisor of `n` is strictly deficient. -/
def IsPrimitiveAbundant (n : ℕ) : Prop :=
  IsAbundant n ∧ ∀ d ∈ n.properDivisors, IsDeficient d

/-- A positive integer `n` is primitive weird (OEIS `A002975`) if `n` is weird and no proper
positive divisor of `n` is weird. -/
def IsPrimitiveWeird (n : ℕ) : Prop :=
  IsWeird n ∧ ∀ d ∈ n.properDivisors, ¬ IsWeird d


/-- **Affirmative Settlement of Open Question 6.3 (`arXiv:1802.07178` §6) and Sharp `2^k * p * q^e`
Threshold**:
There exist primitive weird numbers whose largest prime factor appears to an exponent `≥ 2`
(specifically `70385835920384 = 2^10 * 4091 * 4099^2` at `Ω = 13`), while inside the family
`2^k * p * q^e` (`k ≥ 1`, `3 ≤ p < q` primes, `p` to exponent `1`, `e ≥ 2`) every primitive weird
member satisfies `e = 2`, `13 ≤ Ω`, and `70385835920384 ≤ 2^k * p * q^e`. -/
def PrimitiveWeirdLargestPrimeSquaredSettlement : Prop :=
  (∃ n : ℕ, IsPrimitiveWeird n ∧ (maxPrimeFactor n) ^ 2 ∣ n) ∧
  IsPrimitiveWeird 70385835920384 ∧
  (maxPrimeFactor 70385835920384) ^ 2 ∣ 70385835920384 ∧
  (∀ k p q e : ℕ, 1 ≤ k → Nat.Prime p → Nat.Prime q → 3 ≤ p → p < q → 2 ≤ e →
    IsPrimitiveWeird (2 ^ k * p * q ^ e) →
      e = 2 ∧ 13 ≤ omegaCount (2 ^ k * p * q ^ e) ∧ 70385835920384 ≤ 2 ^ k * p * q ^ e)

/-- **Higher-Power Obstruction in `2^k * p * q^e` (`e ≥ 3`)**:
For all `k ≥ 1`, all odd primes `3 ≤ p < q` (with `p` to exponent `1`), and all `e ≥ 3`,
`2^k * p * q^e` is never primitive abundant (and never primitive weird). -/
def TwoPowPrimePrimeCubeObstruction : Prop :=
  ∀ k p q e : ℕ, 1 ≤ k → Nat.Prime p → Nat.Prime q → 3 ≤ p → p < q → 3 ≤ e →
    ¬ IsPrimitiveAbundant (2 ^ k * p * q ^ e) ∧ ¬ IsPrimitiveWeird (2 ^ k * p * q ^ e)

/-- **Repeated-Odd-Prime Jump Obstruction and Arbitrary-`ω` / Three-Prime Settlement for Hasler's
Primitivity Conjecture** (OEIS `A002975`; Open Question 6.4 of `arXiv:1802.07178`). -/
def HaslerWeirdPrimitivityReductionAndThreePrimeSettlement : Prop :=
  (∀ w : ℕ, IsWeird w →
    (∀ r : ℕ, Nat.Prime r → 3 ≤ r → r < maxPrimeFactor w → ¬ r ^ 2 ∣ w) →
      (IsPrimitiveWeird w ↔ ¬ IsWeird (w / maxPrimeFactor w))) ∧
  (∀ k p q b c : ℕ, 1 ≤ k → 1 ≤ b → b ≤ 2 → 1 ≤ c →
    Nat.Prime p → Nat.Prime q → 3 ≤ p → p < q →
    IsWeird (2 ^ k * p ^ b * q ^ c) →
      (IsPrimitiveWeird (2 ^ k * p ^ b * q ^ c) ↔
        ¬ IsWeird (2 ^ k * p ^ b * q ^ c / maxPrimeFactor (2 ^ k * p ^ b * q ^ c))))

/-! ## Claims -/

def Claim.primitiveWeirdLargestPrimeSquaredSettlement : Prop :=
  PrimitiveWeirdLargestPrimeSquaredSettlement

def Claim.twoPowPrimePrimeCubeObstruction : Prop :=
  TwoPowPrimePrimeCubeObstruction

def Claim.haslerWeirdPrimitivityReductionAndThreePrimeSettlement : Prop :=
  HaslerWeirdPrimitivityReductionAndThreePrimeSettlement

end TruthMines.Results.PrimitiveWeirdPrimePowers
