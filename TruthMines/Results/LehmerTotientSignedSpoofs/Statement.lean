module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Totient

/-!
# Definitions and Claims for Lehmer's Totient Problem and Signed-Prime Spoofs

This module defines classical Lehmer numbers (`IsLehmerNumber`), signed primes (`IsSignedPrime`),
distinct signed-prime `k`-Lehmer factorizations (`IsDistinctSignedPrimeLehmer`), and their positive
prime base sets (`posPrimes`), and declares the four proved headline claims on **Molnar and Singh's
Distinct Signed-Prime `k`-Lehmer Problem** (`arXiv:2409.17076v2`, November 17, 2025, Section 5) and
**Lehmer's Totient Problem** (D. H. Lehmer, *Bull. Amer. Math. Soc.* 38, 1932, 745–751).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.LehmerTotientSignedSpoofs

/-- A **Lehmer number** is a composite integer `n ≥ 2` satisfying `φ(n) ∣ (n - 1)` (a putative
counterexample to Lehmer's 1932 Totient Conjecture). -/
def IsLehmerNumber (n : ℕ) : Prop :=
  ¬ n.Prime ∧ 2 ≤ n ∧ Nat.totient n ∣ (n - 1)

/-- An integer `x : ℤ` is a **signed prime** (`x ∈ {±p : p prime}`) if `x.natAbs` is prime. -/
def IsSignedPrime (x : ℤ) : Prop :=
  Nat.Prime x.natAbs

/-- A finite set `F : Finset ℤ` of pairwise distinct integers forms a **distinct signed-prime
`k`-Lehmer factorization** (`k : ℤ`, Molnar–Singh `arXiv:2409.17076v2`, Section 5) if `F` is
nonempty, every element of `F` is a signed prime, and
`k * ∏ x ∈ F, (x - 1) = (∏ x ∈ F, x) - 1`. -/
def IsDistinctSignedPrimeLehmer (F : Finset ℤ) (k : ℤ) : Prop :=
  F.Nonempty ∧
    (∀ x ∈ F, IsSignedPrime x) ∧
    k * (∏ x ∈ F, (x - 1)) = (∏ x ∈ F, x) - 1

/-- Positive prime bases `{ p ∈ ℕ | (p : ℤ) ∈ F }` of a signed-prime set `F`. -/
def posPrimes (F : Finset ℤ) : Finset ℕ :=
  (F.filter (fun x => 0 < x)).image Int.natAbs

/-! ## Settled propositions -/

/-- **Universal Index Positivity (`2 ≤ k`), Exclusion of `±2`, and Signed Lieuwens Mod-3 Dichotomy**:
For every distinct signed-prime `k`-Lehmer factorization `(F, k)` with `k ≠ 1`, every element of
`F` is an odd signed prime of magnitude at least `3`, the index satisfies `2 ≤ k` unconditionally,
and if `3 ∈ F` or `-3 ∈ F`, every base `x ∈ F` with `x.natAbs ≠ 3` satisfies `x % 3 = 2`, forcing
`k % 3 = 1 ∧ 4 ≤ k` when exactly one of `±3` lies in `F` and `k % 3 = 2` when both `±3` lie in
`F`. -/
def SignedPrimeLehmerUniversalPositivityAndMod3Dichotomy : Prop :=
  ∀ (F : Finset ℤ) (k : ℤ),
    IsDistinctSignedPrimeLehmer F k → k ≠ 1 →
      (∀ x ∈ F, 3 ≤ x.natAbs ∧ x.natAbs % 2 = 1) ∧
      2 ≤ k ∧
      ((3 : ℤ) ∈ F ∨ (-3 : ℤ) ∈ F →
        (∀ x ∈ F, x.natAbs ≠ 3 → x % 3 = 2 ∧ (x - 1) % 3 = 1) ∧
        (((3 : ℤ) ∈ F ↔ ¬ (-3 : ℤ) ∈ F) → k % 3 = 1 ∧ 4 ≤ k) ∧
        ((3 : ℤ) ∈ F ∧ (-3 : ℤ) ∈ F → k % 3 = 2))

/-- **Unconditional 11-Positive-Prime Lower Bound for Distinct Signed-Prime `k`-Lehmer
Factorizations**:
Every distinct signed-prime `k`-Lehmer factorization `(F, k)` with `k ≠ 1` contains at least `11`
positive primes (`11 ≤ (posPrimes F).card`), hence satisfies `11 ≤ F.card`, `12 ≤ F.card` whenever
`F` contains at least one negative prime, and implies `11 ≤ n.primeFactors.card` for every
classical Lehmer number `n`. -/
def DistinctSignedPrimeLehmerFactor11LowerBound : Prop :=
  (∀ (F : Finset ℤ) (k : ℤ),
    IsDistinctSignedPrimeLehmer F k → k ≠ 1 →
      11 ≤ (posPrimes F).card ∧
      11 ≤ F.card ∧
      ((∃ x ∈ F, x < 0) → 12 ≤ F.card)) ∧
  (∀ n : ℕ, IsLehmerNumber n → 11 ≤ n.primeFactors.card)

/-- **Exact Sharpness Barrier of Pairwise C-Compatibility and Mod-3 Euler Bounds**:
There exists an `11`-element set of primes `≥ 5` that is pairwise C-compatible
(`∀ p, q ∈ S, ¬ (p ∣ q - 1)`) and strictly exceeds Euler threshold `2`
(`2 * ∏ p ∈ S, (p - 1) < ∏ p ∈ S, p`), proving that `11` is the exact ceiling of lower-bound
arguments relying solely on pairwise C-compatibility, the mod-3 Lieuwens dichotomy, and
Euler-product monotonicity. -/
def PairwiseCCompatibilityEulerBarrierAt11 : Prop :=
  ∃ S : Finset ℕ,
    S.card = 11 ∧
    (∀ p ∈ S, Nat.Prime p ∧ 5 ≤ p) ∧
    (∀ p ∈ S, ∀ q ∈ S, ¬ (p ∣ (q - 1))) ∧
    2 * (∏ p ∈ S, (p - 1)) < ∏ p ∈ S, p

/-- **Molnar–Singh Twin-Prime `1`-Lehmer Equivalence and Two-Factor Divisor Completion**:
For every prime `p ≥ 5`, `{(p : ℤ), 2 - (p : ℤ)}` is a distinct signed-prime `1`-Lehmer
factorization iff `p - 2` is prime, and for any `P, Q, k : ℤ` with `k * Q - P ≠ 0`, two-factor
extensions `k * Q * (x - 1) * (y - 1) = P * x * y - 1` over `ℤ²` correspond bijectively to factor
pairs of `k * Q * (P - 1) + P`. -/
def TwinPrimeAndTwoFactorDivisorCompletionReductions : Prop :=
  (∀ p : ℕ, p.Prime → 5 ≤ p →
    (IsDistinctSignedPrimeLehmer {(p : ℤ), 2 - (p : ℤ)} 1 ↔ (p - 2).Prime)) ∧
  (∀ P Q k x y : ℤ, k * Q - P ≠ 0 →
    (k * Q * (x - 1) * (y - 1) = P * x * y - 1 ↔
      ((k * Q - P) * x - k * Q) * ((k * Q - P) * y - k * Q) = k * Q * (P - 1) + P))

/-! ## Claims -/

def Claim.signedPrimeLehmerUniversalPositivityAndMod3Dichotomy : Prop :=
  SignedPrimeLehmerUniversalPositivityAndMod3Dichotomy

def Claim.distinctSignedPrimeLehmerFactor11LowerBound : Prop :=
  DistinctSignedPrimeLehmerFactor11LowerBound

def Claim.pairwiseCCompatibilityEulerBarrierAt11 : Prop :=
  PairwiseCCompatibilityEulerBarrierAt11

def Claim.twinPrimeAndTwoFactorDivisorCompletionReductions : Prop :=
  TwinPrimeAndTwoFactorDivisorCompletionReductions

end TruthMines.Results.LehmerTotientSignedSpoofs
