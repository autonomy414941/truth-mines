import TruthMines.Frontier
import TruthMines.GiugaPrimalityConjecture.AdamsAndSvininClasses

/-!
# Named Questions and Frontier for Giuga's Primality Conjecture and Svinin's Bernoulli Classes

This module registers for `#frontier` our settled results, unconditional resolution of Svinin's
October 2026 conjecture (`arXiv:2607.18607v2`, §§3–4), lower bounds, and method barriers on
**Giuga's Primality Conjecture** (G. Giuga, 1950):

* `SvininBernoulliClassTenConjectureAndObstruction` (**settled — resolves Svinin's October 2026
  conjecture**): establishes Adams's Theorem (1878) on Bernoulli numerators, Svinin's unified
  Giuga–Bernoulli integrality theorem (`(svininChi n).den = 1 ↔ n.Prime ∨ IsGiugaCounterexample n`
  for all odd `n ≥ 3`), our new Adams–von Staudt–Clausen closure obstruction for `SvininPrimeClass μ`,
  unconditionally settles Svinin's conjecture `SvininPrimeClass 10 = ∅`, proves the infinite
  empty-class theorem `SvininPrimeClass (2 * q) = ∅` for every prime `q ≥ 5` with `q % 12 ≠ 11`,
  and proves emptiness across all nine missing even values `μ ∈ {10, 14, 26, 28, 30, 34, 38, 44, 50}`
  in `μ ≤ 50`.
* `GiugaWeakAndCarmichaelCharacterization` (**settled**): every prime `p` satisfies
  `IsGiugaSum p`, and a composite integer `n ≥ 2` satisfies `IsGiugaSum n` iff it is both a
  weak Giuga number and a Carmichael number; moreover every Giuga counterexample is odd and
  normal (`¬ (p ∣ q - 1)` for all `p, q ∈ n.primeFactors`).
* `GiugaWeakAndCarmichaelWitnessSeparation` (**settled**): `30, 858, 1722` are weak Giuga
  numbers failing the Carmichael condition, whereas `561, 1105, 1729` are Carmichael numbers
  failing the weak Giuga condition.
* `GiugaTwentySevenPrimeLowerBound` (**settled**): every Giuga counterexample has at least `27`
  distinct odd prime factors (`27 ≤ n.primeFactors.card`).
* `GiugaReciprocalBarrierAndParityLaw` (**settled**): the `27`-prime set
  `{5, 7, ..., 109}` of the first `27` primes `≥ 5` exceeds reciprocal sum `1` (sharp ceiling
  of the relaxed two-branch estimate where the `3 ∉ S` branch retains no pairwise normality
  exclusions among primes `≥ 5`), two-prime Giuga completions reduce to divisors of
  `P^2 - u`, and any odd Giuga product satisfies `(S.card : ZMod 4) - (v : ZMod 4) = 1`.
* `GiugaSumPrimalityConjecture` (**open**): every integer `n ≥ 2` satisfying
  `1 + ∑_{i=1}^{n-1} i^{n-1} ≡ 0 (mod n)` is prime.
-/

set_option autoImplicit false

namespace TruthMines.GiugaPrimalityConjecture

/-! ## Settled questions -/

/-- **Resolution of Svinin's October 2026 Bernoulli–Giuga Class Conjecture (`arXiv:2607.18607v2`),
Adams's Theorem (1878), and Infinite Empty-Class Obstruction**:
1. For every prime `q` and `k ≥ 1` with `¬ (q - 1 ∣ 2 * k)`, `¬ q ∣ (bernoulli (2 * k) / (2 * k : ℚ)).den`
   and `∀ e, q ^ e ∣ 2 * k → q ^ e ∣ (bernoulli (2 * k)).num.natAbs` (Adams 1878).
2. For every odd `n ≥ 3`, `(svininChi n).den = 1 ↔ n.Prime ∨ IsGiugaCounterexample n`.
3. `SvininPrimeClass 10 = ∅` (settling Svinin's conjecture), `SvininPrimeClass (2 * q) = ∅` for
   every prime `q ≥ 5` with `q % 12 ≠ 11`, and `SvininPrimeClass μ = ∅` for every odd `μ` and all
   nine excluded even values `μ ∈ {10, 14, 26, 28, 30, 34, 38, 44, 50}` up to `50`. -/
@[open_question, search_keys "arXiv:2607.18607" "Svinin Bernoulli Giuga" "P_10 empty Bernoulli" "Adams theorem Bernoulli"]
def SvininBernoulliClassTenConjectureAndObstruction : Prop :=
  (∀ q k : ℕ, q.Prime → 1 ≤ k → ¬ ((q - 1) ∣ 2 * k) →
    ¬ q ∣ (bernoulli (2 * k) / (2 * k : ℚ)).den ∧
    ∀ e : ℕ, q ^ e ∣ 2 * k → q ^ e ∣ (bernoulli (2 * k)).num.natAbs) ∧
  (∀ n : ℕ, 3 ≤ n → n % 2 = 1 →
    ((svininChi n).den = 1 ↔ n.Prime ∨ IsGiugaCounterexample n)) ∧
  SvininPrimeClass 10 = ∅ ∧
  (∀ q : ℕ, q.Prime → 5 ≤ q → q % 12 ≠ 11 → SvininPrimeClass (2 * q) = ∅) ∧
  ((∀ μ : ℕ, μ % 2 = 1 → SvininPrimeClass μ = ∅) ∧
    SvininPrimeClass 10 = ∅ ∧ SvininPrimeClass 14 = ∅ ∧ SvininPrimeClass 26 = ∅ ∧
    SvininPrimeClass 28 = ∅ ∧ SvininPrimeClass 30 = ∅ ∧ SvininPrimeClass 34 = ∅ ∧
    SvininPrimeClass 38 = ∅ ∧ SvininPrimeClass 44 = ∅ ∧ SvininPrimeClass 50 = ∅)

/-- Proof of `SvininBernoulliClassTenConjectureAndObstruction`. -/
theorem svininBernoulliClassTenConjectureAndObstruction_proved :
    SvininBernoulliClassTenConjectureAndObstruction :=
  ⟨fun _ _ hq hk hnot => ⟨(adams_bernoulli_theorem hq hk hnot).2.1,
     fun e hdvd => ((adams_bernoulli_theorem hq hk hnot).2.2 e hdvd).2⟩,
   fun _ hn3 hodd => svininChi_int_iff_prime_or_giugaCounterexample hn3 hodd,
   svininPrimeClass_ten_empty,
   fun _ hq hq5 hmod => svininPrimeClass_two_mul_prime_empty hq hq5 hmod,
   svininPrimeClass_empty_even_le_fifty⟩

/-- **Giuga's 1950 Characterization, Oddness, and Normality**: every prime satisfies `IsGiugaSum`,
a composite `n ≥ 2` satisfies `IsGiugaSum n` iff `IsWeakGiuga n ∧ IsCarmichael n`, and every
Giuga counterexample is odd (`n % 2 = 1`) and normal (`¬ (p ∣ q - 1)`). -/
@[open_question, search_keys "Giuga conjecture characterization" "Giuga number Carmichael" "Borwein Girgensohn Giuga" "Giuga normality"]
def GiugaWeakAndCarmichaelCharacterization : Prop :=
  (∀ p : ℕ, p.Prime → IsGiugaSum p) ∧
  (∀ n : ℕ, 2 ≤ n → ¬ n.Prime → (IsGiugaSum n ↔ IsWeakGiuga n ∧ IsCarmichael n)) ∧
  (∀ n : ℕ, IsGiugaCounterexample n →
    n % 2 = 1 ∧ (∀ p ∈ n.primeFactors, 3 ≤ p) ∧
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ¬ (p ∣ (q - 1))))

/-- Proof of `GiugaWeakAndCarmichaelCharacterization`. -/
theorem giugaWeakAndCarmichaelCharacterization_proved :
    GiugaWeakAndCarmichaelCharacterization :=
  ⟨fun _ hp => prime_isGiugaSum hp,
   fun _ hn hc => isGiugaCounterexample_iff hn hc,
   fun _ hn => ⟨(isGiugaCounterexample_odd hn).1, (isGiugaCounterexample_odd hn).2,
     fun _ hp _ hq => isGiugaCounterexample_normal hn hp hq⟩⟩

/-- **Non-Redundancy of Weak Giuga and Carmichael Conditions**: `30, 858, 1722` satisfy
`IsWeakGiuga` without `IsCarmichael`, while `561, 1105, 1729` satisfy `IsCarmichael` without
`IsWeakGiuga`. -/
@[open_question, search_keys "weak Giuga numbers 30 858 1722" "Carmichael numbers 561 1105 1729"]
def GiugaWeakAndCarmichaelWitnessSeparation : Prop :=
  ((IsWeakGiuga 30 ∧ ¬ IsCarmichael 30) ∧
   (IsWeakGiuga 858 ∧ ¬ IsCarmichael 858) ∧
   (IsWeakGiuga 1722 ∧ ¬ IsCarmichael 1722)) ∧
  ((IsCarmichael 561 ∧ ¬ IsWeakGiuga 561) ∧
   (IsCarmichael 1105 ∧ ¬ IsWeakGiuga 1105) ∧
   (IsCarmichael 1729 ∧ ¬ IsWeakGiuga 1729))

/-- Proof of `GiugaWeakAndCarmichaelWitnessSeparation`. -/
theorem giugaWeakAndCarmichaelWitnessSeparation_proved :
    GiugaWeakAndCarmichaelWitnessSeparation :=
  ⟨weakGiuga_witnesses, carmichael_witnesses⟩

/-- **Unconditional 27-Prime Lower Bound**: every Giuga counterexample `n` has at least `27`
distinct odd prime factors (`27 ≤ n.primeFactors.card`). -/
@[open_question, search_keys "Giuga conjecture 27 prime factors" "Borwein Maitland Skerritt Giuga"]
def GiugaTwentySevenPrimeLowerBound : Prop :=
  ∀ n : ℕ, IsGiugaCounterexample n → 27 ≤ n.primeFactors.card

/-- Proof of `GiugaTwentySevenPrimeLowerBound`. -/
theorem giugaTwentySevenPrimeLowerBound_proved :
    GiugaTwentySevenPrimeLowerBound :=
  fun _ hn => isGiugaCounterexample_primeFactors_card_ge_27 hn

/-- **Reciprocal-Sum Barrier at 27, Two-Prime Completion, and Mod-4 Parity Law**:
the `27`-prime set `{5, 7, ..., 109}` exceeds reciprocal sum `1`, two-prime Giuga completions
reduce to divisors of `P^2 - u`, and odd Giuga sequences satisfy `(S.card : ZMod 4) - v = 1`. -/
@[open_question, search_keys "Giuga reciprocal sum barrier" "Giuga two-prime completion" "Giuga mod 4 parity"]
def GiugaReciprocalBarrierAndParityLaw : Prop :=
  (barrierTwentySevenPrimes.card = 27 ∧
    (∀ p ∈ barrierTwentySevenPrimes, p.Prime ∧ 5 ≤ p) ∧
    (∏ p ∈ barrierTwentySevenPrimes, p) <
      ∑ p ∈ barrierTwentySevenPrimes, ∏ q ∈ barrierTwentySevenPrimes.erase p, q) ∧
  (∀ u P x y : ℤ, u ≠ 0 →
    (u * x * y = P * (x + y) - 1 ↔ (u * x - P) * (u * y - P) = P ^ 2 - u)) ∧
  (∀ (S : Finset ℕ) (v : ℕ),
    (∀ q ∈ S, q % 2 = 1) →
    ∑ q ∈ S, (∏ r ∈ S, r) / q = v * (∏ r ∈ S, r) + 1 →
    (S.card : ZMod 4) - (v : ZMod 4) = 1)

/-- Proof of `GiugaReciprocalBarrierAndParityLaw`. -/
theorem giugaReciprocalBarrierAndParityLaw_proved :
    GiugaReciprocalBarrierAndParityLaw :=
  ⟨reciprocal_normality_two_branch_barrier_at_27,
   two_prime_giuga_completion_iff,
   fun _ _ hodd hsum => odd_giuga_mod_four_parity_law hodd hsum⟩

/-! ## Open question -/

/-- **Giuga's Primality Conjecture (1950)**: every integer `n ≥ 2` satisfying
`1 + ∑_{i=1}^{n-1} i^{n-1} ≡ 0 (mod n)` is prime. -/
@[open_question, search_keys "Giuga conjecture" "Giuga primality conjecture" "Agoh Giuga conjecture"]
def GiugaSumPrimalityConjecture : Prop :=
  GiugaConjecture

end TruthMines.GiugaPrimalityConjecture
