import TruthMines.Frontier
import TruthMines.DujellaPellianUnicity.ThreePrimeUnicity
import TruthMines.DujellaPellianUnicity.DominantPrimePowerUnicity
import TruthMines.DujellaPellianUnicity.ValuationLatticeObstruction
import TruthMines.DujellaPellianUnicity.HalfSumSectorReduction

/-!
# Named Questions and Frontier for Dujella's Pellian Unicity Conjecture

Problem 4.1 in Andrej Dujella's *Open problems on Diophantine m-tuples and elliptic curves*
(December 2026) asks whether for every integer `k ≥ 2`, the Pellian equation

`x^2 - (k^2 + 1) * y^2 = k^2`

admits at most one positive integer solution `(x, y)` in the strict strip `0 < y < k - 1`.
An affirmative answer for parameter `k` immediately yields a purely elementary, Baker-free proof
that no `D(-1)`-quadruple of the form `{1, b, c, k^2 + 1}` exists.

Externally, unicity had been proved for `k = p^m` and `k = 2 * p^m` (Filipin–Fujita–Mignotte 2012),
`k = p^m * q^n` (Srinivasan 2015; Le–Srinivasan 2023), odd `k` with `ω(k) ≤ 3` (Swiers 2026), and
two-prime `k = 2^a * p^m` (`a ≥ 2`, `2 * k` not a square; `yachi/lean-playground#64`), leaving
three-prime even parameters (`ω(k) = 3`), double-square families `k = 2 * s^2` (`a ≥ 3` or
`ω(k) ≥ 3`), and parameters with `ω(k) ≥ 4` open.

This module registers our formally verified theorems, reductions, and obstructions:

* `DujellaUnicityTwoMulTwoOddPrimePowers`: full unconditional unicity `DujellaUnicityHolds k` for
  the three-prime even family `k = 2 * p^m * q^n` (`p, q` distinct odd primes, `m, n ≥ 1` not both
  even, i.e. `k ≠ 2 * s^2`).
* `DujellaPrimitiveUnicityThreePrimePowers`: universal primitive (`gcd(x, y) = 1`) unicity for all
  `k = a * b * c` factored into three pairwise coprime prime powers, covering all even
  `k = 2^a * p^m * q^n` (`a, m, n ≥ 1`) and all odd `k = p^m * q^n * r^l`.
* `DujellaUnicityArbitraryOmegaDominantPrime`: unconditional unicity `DujellaUnicityHolds (P₀ * q)`
  for arbitrary `P₀ ≥ 1` (arbitrary `ω(P₀)`) and odd prime `q ∤ P₀` with `P₀^3 < 2 * q`, yielding
  infinite families with arbitrarily large `ω(k)`.
* `DujellaUnicityEvenDominantPrimePowers`: unconditional unicity `DujellaUnicityHolds (2^a * P₀ * q^n)`
  across `2^(3 * (a - 1)) * P₀^3 < q^n` (`2 ≤ n → 2^(a - 1) * P₀ < q`), including infinite families
  of two-prime and multi-prime double-squares `k = 2 * s^2`.
* `DujellaThreePrimeValuationLatticePhaseTransition`: sharp 3D smooth valuation-lattice unicity
  above `p^3 < 2 * q^n` together with machine-checked counterexample lattices at `k = 60` and
  `k = 180` obstructing 3-prime smooth valuation-direction and 3-split box-closure proofs below that
  threshold.
* `DujellaEvenThreePrimesHalfSumSectorReduction`: half-sum quadratic-order (`ℤ[(1 + √(4*k₀^2 + 1))/2]`)
  classification reducing higher 2-adic three-prime parameters `k = 2^a * p^m * q^n` (`a ≥ 2`) to
  the explicit double-square solution or three symmetric full-square prime-isolation sectors
  (purely via identities in `ℤ[(1 + √(4*k₀^2 + 1))/2]`, valid even when `4*k₀^2 + 1` has odd square
  factors).
* `DujellaUnicitySubfamilies` and `NoDMinusOneQuadrupleTwoMulTwoOddPrimePowers`.

together with the remaining open frontier questions for `#frontier`:

* `DujellaUnicityEvenThreePrimePowers`: full (including non-primitive) unicity for all
  `k = 2^a * p^m * q^n` (`a, m, n ≥ 1`).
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

/-- **Unconditional Dujella Unicity for Arbitrarily Many Prime Factors via a Dominant Odd Prime
Factor (`k = P₀ * q`, `P₀^3 < 2 * q`)**. -/
@[open_question, search_keys "Dujella unicity conjecture" "arbitrary number of prime factors" "x^2 - (k^2 + 1) y^2 = k^2" "dominant prime factor"]
def DujellaUnicityArbitraryOmegaDominantPrime : Prop :=
  ∀ (P₀ : ℤ) (q : ℕ),
    1 ≤ P₀ → Nat.Prime q → q ≠ 2 → IsCoprime P₀ (q : ℤ) → P₀ ^ 3 < 2 * (q : ℤ) →
    DujellaUnicityHolds (P₀ * (q : ℤ))

/-- Proof of `DujellaUnicityArbitraryOmegaDominantPrime`. -/
theorem dujellaUnicityArbitraryOmegaDominantPrime_proved :
    DujellaUnicityArbitraryOmegaDominantPrime :=
  fun _ _ hP₀ hq hq2 hcop hdom =>
    dujella_unicity_of_large_odd_prime_factor hP₀ hq hq2 hcop hdom

/-- **Unconditional Dujella Unicity for Even Dominant Prime-Power Parameters `k = 2^a * P₀ * q^n`
(Including Infinite Families of Two-Prime and Multi-Prime Double-Squares `k = 2 * s^2`)**. -/
@[open_question, search_keys "Dujella unicity conjecture" "double-square parameters 2 s^2" "2^a p^m q^n" "x^2 - (k^2 + 1) y^2 = k^2"]
def DujellaUnicityEvenDominantPrimePowers : Prop :=
  ∀ (a n : ℕ) (P₀ : ℤ) (q : ℕ),
    1 ≤ a → 1 ≤ n → 1 ≤ P₀ → IsCoprime P₀ (2 : ℤ) →
    Nat.Prime q → q ≠ 2 → IsCoprime P₀ (q : ℤ) →
    (2 : ℤ) ^ (3 * (a - 1)) * P₀ ^ 3 < (q : ℤ) ^ n →
    (2 ≤ n → (2 : ℤ) ^ (a - 1) * P₀ < (q : ℤ)) →
    DujellaUnicityHolds ((2 : ℤ) ^ a * P₀ * (q : ℤ) ^ n)

/-- Proof of `DujellaUnicityEvenDominantPrimePowers`. -/
theorem dujellaUnicityEvenDominantPrimePowers_proved :
    DujellaUnicityEvenDominantPrimePowers :=
  fun _ _ _ _ ha hn hP₀ hP₀2 hq hq2 hPq hpow hbase =>
    dujella_unicity_even_dominant_prime_pow ha hn hP₀ hP₀2 hq hq2 hPq hpow hbase

/-- **Sharp 3D Smooth Valuation-Lattice Phase Transition (`p^3 < 2 * q^n`) and Machine-Checked
Obstructions at `k = 60` and `k = 180`**. -/
@[open_question, search_keys "Dujella unicity conjecture" "valuation direction lattice" "three-prime obstruction" "x^2 - (k^2 + 1) y^2 = k^2"]
def DujellaThreePrimeValuationLatticePhaseTransition : Prop :=
  (∀ (n p q : ℕ) (S : AddSubgroup (ℤ × ℤ × ℤ)) (v w : ℤ × ℤ × ℤ),
    1 ≤ n → 3 ≤ p → p < q → p ^ 3 < 2 * q ^ n →
    IsValidSmoothDirectionSubgroup 1 1 n p q S →
    v ∈ S → w ∈ S → IsMixedSolVec3 1 1 n v → IsMixedSolVec3 1 1 n w →
    v = w ∨ v = -w) ∧
  (IsValidSmoothDirectionSubgroup 1 1 1 3 5 obstructionSubgroup60 ∧
    ∃ v₁ v₂ v₃ : ℤ × ℤ × ℤ,
      v₁ ∈ obstructionSubgroup60 ∧ v₂ ∈ obstructionSubgroup60 ∧ v₃ ∈ obstructionSubgroup60 ∧
      IsMixedSolVec3 1 1 1 v₁ ∧ IsMixedSolVec3 1 1 1 v₂ ∧ IsMixedSolVec3 1 1 1 v₃ ∧
      v₁ + v₂ = v₃ ∧ v₁ ≠ v₂ ∧ v₁ ≠ -v₂ ∧ v₁ ≠ v₃ ∧ v₁ ≠ -v₃ ∧ v₂ ≠ v₃ ∧ v₂ ≠ -v₃) ∧
  (IsValidSmoothDirectionSubgroup 1 2 1 3 5 obstructionSubgroup180 ∧
    (2, -4, (0 : ℤ)) ∈ obstructionSubgroup180 ∧ (2, 2, (-2 : ℤ)) ∈ obstructionSubgroup180 ∧
    IsMixedSolVec3 1 2 1 (2, -4, 0) ∧ IsMixedSolVec3 1 2 1 (2, 2, -2) ∧
    (∀ u ∈ obstructionSubgroup180, IsMixedSolVec3 1 2 1 u →
      u = (2, -4, 0) ∨ u = (-2, 4, 0) ∨ u = (2, 2, -2) ∨ u = (-2, -2, 2)))

/-- Proof of `DujellaThreePrimeValuationLatticePhaseTransition`. -/
theorem dujellaThreePrimeValuationLatticePhaseTransition_proved :
    DujellaThreePrimeValuationLatticePhaseTransition :=
  ⟨fun _ _ _ S _ _ hn hp hpq hdom hS hv hw hvs hws =>
    lattice3_unicity_A1_m1 hn hp hpq hdom S hS hv hw hvs hws,
   three_prime_valuation_lattice_obstruction.2,
   ⟨three_prime_box_closure_obstruction.2.1,
    three_prime_box_closure_obstruction.2.2.1,
    three_prime_box_closure_obstruction.2.2.2.1,
    three_prime_box_closure_obstruction.2.2.2.2.1,
    three_prime_box_closure_obstruction.2.2.2.2.2.1,
    three_prime_box_closure_obstruction.2.2.2.2.2.2.2.2⟩⟩

/-- **Half-Sum Quadratic-Order Three-Sector Classification for All `k = 2^a * p^m * q^n` (`a ≥ 2`)**. -/
@[open_question, search_keys "Dujella unicity conjecture" "half-sum quadratic order" "2^a p^m q^n" "sector reduction"]
def DujellaEvenThreePrimesHalfSumSectorReduction : Prop :=
  ∀ (p q a m n : ℕ) (x y : ℤ),
    Nat.Prime p → Nat.Prime q → p ≠ 2 → q ≠ 2 → p ≠ q →
    2 ≤ a → 1 ≤ m → 1 ≤ n →
    IsExceptionalDujellaSolution ((2 : ℤ) ^ a * (p : ℤ) ^ m * (q : ℤ) ^ n) x y →
    let k₀ := (2 : ℤ) ^ (a - 1) * (p : ℤ) ^ m * (q : ℤ) ^ n
    ((2 : ℤ) ^ a * (p : ℤ) ^ m * (q : ℤ) ^ n = 2 * y ^ 2 ∧
      x = y * ((2 : ℤ) ^ a * (p : ℤ) ^ m * (q : ℤ) ^ n + 1)) ∨
    InHalfSumIsolationSector k₀ p q 2 m n (a - 1) x y ∨
    InHalfSumIsolationSector k₀ 2 q p (a - 1) n m x y ∨
    InHalfSumIsolationSector k₀ 2 p q (a - 1) m n x y

/-- Proof of `DujellaEvenThreePrimesHalfSumSectorReduction`. -/
theorem dujellaEvenThreePrimesHalfSumSectorReduction_proved :
    DujellaEvenThreePrimesHalfSumSectorReduction :=
  fun _ _ _ _ _ _ _ hp hq hp2 hq2 hpq ha hm hn hexc =>
    even_three_primes_halfsum_sector_classification hp hq hp2 hq2 hpq ha hm hn hexc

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
primes `p, q` and all `a, m, n ≥ 1` (including the remaining non-dominant cases of
`k = 2 * p^(2m') * q^(2n')` and `a ≥ 2`)? -/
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
