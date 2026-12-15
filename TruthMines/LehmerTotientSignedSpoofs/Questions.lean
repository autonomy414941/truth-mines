import TruthMines.LehmerTotientSignedSpoofs.Factor11LowerBound

/-!
# Named Questions and Frontier for Lehmer's Totient Problem and Signed-Prime Spoofs

This module registers for `#frontier` our settled structural obstructions, unconditional factor-count
lower bounds, and method-sharpness barrier on **Molnar and Singh's Distinct Signed-Prime `k`-Lehmer
Problem** (`arXiv:2409.17076v2`, November 17, 2025, Section 5) and **Lehmer's Totient Problem**
(D. H. Lehmer, *Bull. Amer. Math. Soc.* 38, 1932, 745–751):

* `SignedPrimeLehmerUniversalPositivityAndMod3Dichotomy` (**settled**): in any distinct
  signed-prime `k`-Lehmer factorization `(F, k)` with `k ≠ 1`, neither `+2` nor `-2` occurs in `F`,
  the index satisfies `2 ≤ k` unconditionally (`k ≤ 0` has zero solutions for all `|F| ≥ 1`), and
  whenever `3 ∈ F` or `-3 ∈ F`, every `x ∈ F` with `x.natAbs ≠ 3` satisfies `x % 3 = 2`, forcing
  `k % 3 = 1 ∧ 4 ≤ k` when `+3` xor `-3` lies in `F` (extending Lieuwens 1970 to signed primes) and
  `k % 3 = 2` when both `+3, -3 ∈ F`.
* `DistinctSignedPrimeLehmerFactor11LowerBound` (**settled**): every distinct signed-prime
  `k`-Lehmer factorization `(F, k)` with `k ≠ 1` has `11 ≤ (posPrimes F).card` (hence `11 ≤ F.card`,
  `12 ≤ F.card` whenever `F` contains a negative prime, and `11 ≤ n.primeFactors.card` for every
  classical Lehmer number `n`).
* `PairwiseCCompatibilityEulerBarrierAt11` (**settled**): the explicit `11`-prime set
  `{5, 7, 13, 17, 19, 23, 37, 59, 67, 73, 83}` is pairwise C-compatible, avoids `2` and `3`, and
  strictly exceeds Euler ratio `2`, proving that `11` is the exact sharp ceiling of lower-bound
  arguments using only pairwise C-compatibility, the mod-3 Lieuwens dichotomy, and Euler-product
  monotonicity.
* `TwinPrimeAndTwoFactorDivisorCompletionReductions` (**settled**): formalizes Molnar–Singh's
  twin-prime `1`-Lehmer equivalence (`{p, 2 - p}` is a signed-prime `1`-Lehmer factorization iff
  `p - 2` is prime) and the exact two-factor divisor completion identity over `ℤ²`.
* `MolnarSinghDistinctSignedPrimeLehmerQuestion` (**open**): does there exist any distinct
  signed-prime `k`-Lehmer factorization `(F, k)` with `k ≠ 1`?
* `LehmerTotientConjecture` (**open**): does `φ(n) ∣ (n - 1)` imply that `n` is prime for every
  `n ≥ 2` (equivalently, `¬ ∃ n, IsLehmerNumber n`)?
-/

set_option autoImplicit false

namespace TruthMines.LehmerTotientSignedSpoofs

/-! ## Settled questions -/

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

/-- Proof of `SignedPrimeLehmerUniversalPositivityAndMod3Dichotomy`. -/
theorem signedPrimeLehmerUniversalPositivityAndMod3Dichotomy_proved :
    SignedPrimeLehmerUniversalPositivityAndMod3Dichotomy := by
  intro F k hL hk
  exact ⟨distinctSignedPrimeLehmer_odd_and_ge_3 hL hk,
    (distinctSignedPrimeLehmer_index_ge_2 hL hk).1,
    fun h3 => distinctSignedPrimeLehmer_mod_3_dichotomy hL hk h3⟩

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

/-- Proof of `DistinctSignedPrimeLehmerFactor11LowerBound`. -/
theorem distinctSignedPrimeLehmerFactor11LowerBound_proved :
    DistinctSignedPrimeLehmerFactor11LowerBound := by
  refine ⟨fun F k hL hk => ⟨distinctSignedPrimeLehmer_posPrimes_card_ge_11 hL hk,
    distinctSignedPrimeLehmer_card_ge_11 hL hk,
    distinctSignedPrimeLehmer_card_ge_12_of_neg hL hk⟩,
    fun _ hn => isLehmerNumber_primeFactors_card_ge_11 hn⟩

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

/-- Proof of `PairwiseCCompatibilityEulerBarrierAt11`. -/
theorem pairwiseCCompatibilityEulerBarrierAt11_proved :
    PairwiseCCompatibilityEulerBarrierAt11 :=
  ⟨primeCompatibilityBarrier11Set, pairwise_c_compatible_euler_barrier_11⟩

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

/-- Proof of `TwinPrimeAndTwoFactorDivisorCompletionReductions`. -/
theorem twinPrimeAndTwoFactorDivisorCompletionReductions_proved :
    TwinPrimeAndTwoFactorDivisorCompletionReductions :=
  ⟨fun _ hp hp5 => twin_prime_signed_lehmer_iff hp hp5,
   fun _ _ _ _ _ hD => two_factor_divisor_completion_iff hD⟩

/-! ## Open questions in the vein -/

/-- **Molnar–Singh Distinct Signed-Prime `k`-Lehmer Problem** (`arXiv:2409.17076v2`, November 17,
2025, Section 5):
Does there exist *no* `k`-Lehmer factorization `k · ∏_{x ∈ F} (x - 1) = (∏_{x ∈ F} x) - 1`
consisting of pairwise distinct signed primes `x ∈ {±p : p prime}` with `k ≠ 1`?
By our settled theorems above, any solution must satisfy `2 ≤ k`, avoid `±2`, contain at least `11`
positive primes (`11 ≤ (posPrimes F).card`), and have `12 ≤ F.card` whenever any negative prime
occurs in `F`. -/
def MolnarSinghDistinctSignedPrimeLehmerQuestion : Prop :=
  ¬ ∃ (F : Finset ℤ) (k : ℤ), k ≠ 1 ∧ IsDistinctSignedPrimeLehmer F k

/-- **Lehmer's Totient Conjecture** (D. H. Lehmer, *Bull. Amer. Math. Soc.* 38, 1932, 745–751):
There exists no composite integer `n ≥ 2` such that `φ(n) ∣ (n - 1)` (equivalently,
`¬ ∃ n : ℕ, IsLehmerNumber n`). Note that `MolnarSinghDistinctSignedPrimeLehmerQuestion` strictly
implies `LehmerTotientConjecture` via `exists_distinctSignedPrimeLehmer_of_isLehmerNumber`. -/
def LehmerTotientConjecture : Prop :=
  ¬ ∃ n : ℕ, IsLehmerNumber n

end TruthMines.LehmerTotientSignedSpoofs
