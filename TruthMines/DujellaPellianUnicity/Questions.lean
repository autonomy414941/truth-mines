import TruthMines.Frontier
import TruthMines.DujellaPellianUnicity.ThreePrimeUnicity

/-!
# Named Questions and Frontier for Dujella's Pellian Unicity Conjecture

Problem 4.1 in Andrej Dujella's *Open problems on Diophantine m-tuples and elliptic curves*
(December 1, 2026) asks whether for every integer `k ≥ 2`, the Pellian equation

`x^2 - (k^2 + 1) * y^2 = k^2`

admits at most one positive integer solution `(x, y)` in the strict strip `0 < y < k - 1`.
An affirmative answer for parameter `k` immediately yields a purely elementary, Baker-free proof
that no `D(-1)`-quadruple of the form `{1, b, c, k^2 + 1}` exists.

Externally, unicity had been proved for `k = p^m` and `k = 2 * p^m` (Filipin–Fujita–Mignotte 2012),
`k = p^m * q^n` (Srinivasan 2015; Le–Srinivasan 2023), and odd `k` with `ω(k) ≤ 3` (Swiers 2026),
leaving even parameters with `ω(k) = 3` open.

This module registers our formally verified theorems advancing the unconditional frontier:

* `DujellaUnicityTwoMulTwoOddPrimePowers`: full unconditional unicity `DujellaUnicityHolds k` for
  the open three-prime even family `k = 2 * p^m * q^n` (`p, q` distinct odd primes, `m, n ≥ 1`
  not both even, i.e. `k ≠ 2 * s^2`).
* `DujellaPrimitiveUnicityThreePrimePowers`: universal primitive (`gcd(x, y) = 1`) unicity for all
  `k = a * b * c` factored into three pairwise coprime prime powers, covering all even
  `k = 2^a * p^m * q^n` (`a, m, n ≥ 1`) and all odd `k = p^m * q^n * r^l`.
* `DujellaUnicitySubfamilies`: unified Baker-free unicity across `k = 2^a`, `k = p^m`,
  `k = 2 * p^m`, and `k = p^m * q^n`.
* `NoDMinusOneQuadrupleTwoMulTwoOddPrimePowers`: elementary Baker-free non-existence of
  `D(-1)`-quadruples `{1, b, c, (2 * p^m * q^n)^2 + 1}` (`¬(Even m ∧ Even n)`).

together with the remaining open frontier questions for `#frontier`:

* `DujellaUnicityEvenThreePrimePowers`: full (including non-primitive) unicity for all
  `k = 2^a * p^m * q^n` (`a, m, n ≥ 1`, including `k = 2 * p^(2m') * q^(2n')` and `a ≥ 2`).
* `DujellaUnicityConjecture`: Dujella's general unicity conjecture for every integer `k ≥ 2`.
-/

set_option autoImplicit false

namespace TruthMines.DujellaPellianUnicity

/-! ## Settled questions -/

/-- **Full Unconditional Dujella Unicity for the Three-Prime Even Family `k = 2 * p^m * q^n`**:
For all distinct odd primes `p, q` and all exponents `m, n ≥ 1` not both even (`k ≠ 2 * s^2`),
`x^2 - (k^2 + 1) * y^2 = k^2` admits at most one positive integer solution with `0 < y < k - 1`. -/
@[open_question, search_keys "Dujella unicity conjecture" "x^2 - (k^2 + 1) y^2 = k^2" "2 p^m q^n" "Le Srinivasan 2023"]
def DujellaUnicityTwoMulTwoOddPrimePowers : Prop :=
  ∀ (p q m n : ℕ),
    Nat.Prime p → Nat.Prime q → p ≠ 2 → q ≠ 2 → p ≠ q →
    1 ≤ m → 1 ≤ n → ¬ (Even m ∧ Even n) →
    DujellaUnicityHolds (2 * (p : ℤ) ^ m * (q : ℤ) ^ n)

/-- Proof of `DujellaUnicityTwoMulTwoOddPrimePowers`. -/
theorem dujellaUnicityTwoMulTwoOddPrimePowers_proved :
    DujellaUnicityTwoMulTwoOddPrimePowers :=
  fun _ _ _ _ hp hq hp2 hq2 hpq hm hn hne =>
    dujella_unicity_two_mul_two_odd_prime_powers hp hq hp2 hq2 hpq hm hn hne

/-- **Universal Primitive (`gcd(x, y) = 1`) Dujella Unicity for All `ω(k) = 3` (Even and Odd)**:
For any three pairwise coprime prime powers `a, b, c` (covering all even `k = 2^e * p^m * q^n`
with `e, m, n ≥ 1` and all odd `k = p^m * q^n * r^l`), `k = a * b * c` admits at most one coprime
positive solution `(x, y)` in `0 < y < k - 1`. -/
@[open_question, search_keys "Dujella unicity conjecture" "primitive solutions" "2^a p^m q^n" "three prime divisors"]
def DujellaPrimitiveUnicityThreePrimePowers : Prop :=
  ∀ (a b c x₁ y₁ x₂ y₂ : ℤ),
    IsPrimePowerFactor a → IsPrimePowerFactor b → IsPrimePowerFactor c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    IsExceptionalDujellaSolution (a * b * c) x₁ y₁ → IsCoprime x₁ y₁ →
    IsExceptionalDujellaSolution (a * b * c) x₂ y₂ → IsCoprime x₂ y₂ →
    x₁ = x₂ ∧ y₁ = y₂

/-- Proof of `DujellaPrimitiveUnicityThreePrimePowers`. -/
theorem dujellaPrimitiveUnicityThreePrimePowers_proved :
    DujellaPrimitiveUnicityThreePrimePowers :=
  fun _ _ _ _ _ _ _ ha hb hc hab hac hbc he1 hc1 he2 hc2 =>
    primitive_dujella_unicity_three_prime_powers ha hb hc hab hac hbc he1 hc1 he2 hc2

/-- **Unified Baker-Free Dujella Unicity for `2^a`, `p^m`, `2 * p^m`, and `p^m * q^n`**. -/
@[open_question, search_keys "Dujella unicity conjecture" "Filipin Fujita Mignotte 2012" "Le Srinivasan 2023" "Pellian equation"]
def DujellaUnicitySubfamilies : Prop :=
  (∀ a : ℕ, 1 ≤ a → DujellaUnicityHolds ((2 : ℤ) ^ a)) ∧
  (∀ p m : ℕ, Nat.Prime p → p ≠ 2 → 1 ≤ m → DujellaUnicityHolds ((p : ℤ) ^ m)) ∧
  (∀ p m : ℕ, Nat.Prime p → p ≠ 2 → 1 ≤ m → DujellaUnicityHolds (2 * (p : ℤ) ^ m)) ∧
  (∀ p q m n : ℕ, Nat.Prime p → Nat.Prime q → p ≠ 2 → q ≠ 2 → p ≠ q →
    1 ≤ m → 1 ≤ n → DujellaUnicityHolds ((p : ℤ) ^ m * (q : ℤ) ^ n))

/-- Proof of `DujellaUnicitySubfamilies`. -/
theorem dujellaUnicitySubfamilies_proved :
    DujellaUnicitySubfamilies :=
  ⟨fun _ ha => dujella_unicity_two_pow ha,
   fun _ _ hp hp2 hm => dujella_unicity_odd_prime_pow hp hp2 hm,
   fun _ _ hp hp2 hm => dujella_unicity_two_mul_odd_prime_pow hp hp2 hm,
   fun _ _ _ _ hp hq hp2 hq2 hpq hm hn =>
     dujella_unicity_two_odd_prime_powers hp hq hp2 hq2 hpq hm hn⟩

/-- **Elementary Baker-Free Non-Existence of `D(-1)`-Quadruples `{1, b, c, (2 * p^m * q^n)^2 + 1}`**
for all distinct odd primes `p, q` and `m, n ≥ 1` not both even. -/
@[open_question, search_keys "D(-1)-quadruples" "1 b c k^2 + 1" "Dujella unicity" "Diophantine m-tuples"]
def NoDMinusOneQuadrupleTwoMulTwoOddPrimePowers : Prop :=
  ∀ (p q m n : ℕ) (b c : ℤ),
    Nat.Prime p → Nat.Prime q → p ≠ 2 → q ≠ 2 → p ≠ q →
    1 ≤ m → 1 ≤ n → ¬ (Even m ∧ Even n) →
    ¬ IsDMinusOneQuadruple 1 b c ((2 * (p : ℤ) ^ m * (q : ℤ) ^ n) ^ 2 + 1)

/-- Proof of `NoDMinusOneQuadrupleTwoMulTwoOddPrimePowers`. -/
theorem noDMinusOneQuadrupleTwoMulTwoOddPrimePowers_proved :
    NoDMinusOneQuadrupleTwoMulTwoOddPrimePowers :=
  fun _ _ _ _ b c hp hq hp2 hq2 hpq hm hn hne =>
    no_d_minus_one_quadruple_two_mul_two_odd_prime_powers hp hq hp2 hq2 hpq hm hn hne b c

/-! ## Open next questions in the vein -/

/-- **Full Unconditional Dujella Unicity for All Even Three-Prime-Power Parameters `2^a * p^m * q^n`**:
Does `DujellaUnicityHolds ((2 : ℤ) ^ a * (p : ℤ) ^ m * (q : ℤ) ^ n)` hold for all distinct odd
primes `p, q` and all `a, m, n ≥ 1` (including the double-square case `k = 2 * p^(2m') * q^(2n')`
and higher 2-adic powers `a ≥ 2`)? -/
@[open_question, search_keys "Dujella unicity conjecture" "2^a p^m q^n" "x^2 - (k^2 + 1) y^2 = k^2" "even three primes"]
def DujellaUnicityEvenThreePrimePowers : Prop :=
  ∀ (p q a m n : ℕ),
    Nat.Prime p → Nat.Prime q → p ≠ 2 → q ≠ 2 → p ≠ q →
    1 ≤ a → 1 ≤ m → 1 ≤ n →
    DujellaUnicityHolds ((2 : ℤ) ^ a * (p : ℤ) ^ m * (q : ℤ) ^ n)

/-- **Dujella's General Pellian Unicity Conjecture (Dujella Problem 4.1)**:
Does `DujellaUnicityHolds k` hold for every integer `k ≥ 2`? -/
@[open_question, search_keys "Dujella unicity conjecture" "Problem 4.1" "x^2 - (k^2 + 1) y^2 = k^2" "MathOverflow 88929"]
def DujellaUnicityConjecture : Prop :=
  ∀ k : ℤ, 2 ≤ k → DujellaUnicityHolds k

end TruthMines.DujellaPellianUnicity
