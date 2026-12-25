module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.Bernoulli

/-!
# Definitions and Claims for Giuga's Primality Conjecture and Svinin's Bernoulli Classes

This module defines `IsGiugaSum`, `IsWeakGiuga`, `IsCarmichael`, `IsGiugaCounterexample`,
`svininChi`, and `SvininPrimeClass`, and declares the three proved headline claims settling
Svinin's October 2026 Bernoulli–Giuga class conjecture (`arXiv:2607.18607v2`), Adams's Theorem
(1878), and Giuga's 1950 characterization and witness separation.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.GiugaPrimalityConjecture

/-- **Giuga's Power-Sum Condition**: `2 ≤ n` and `n ∣ 1 + ∑_{i=0}^{n-1} i^{n-1}`. -/
def IsGiugaSum (n : ℕ) : Prop :=
  2 ≤ n ∧ n ∣ (1 + ∑ i ∈ Finset.range n, i ^ (n - 1))

/-- A **weak Giuga number** (Borwein–Borwein–Borwein–Girgensohn 1996) is a composite integer
`n ≥ 2` such that `p ∣ (n / p - 1)` for every prime `p ∈ n.primeFactors`. -/
def IsWeakGiuga (n : ℕ) : Prop :=
  ¬ n.Prime ∧ 2 ≤ n ∧ ∀ p ∈ n.primeFactors, p ∣ (n / p - 1)

/-- A **Carmichael number** (characterized by Korselt's criterion) is a composite squarefree
integer `n ≥ 2` such that `(p - 1) ∣ (n - 1)` for every prime `p ∈ n.primeFactors`. -/
def IsCarmichael (n : ℕ) : Prop :=
  ¬ n.Prime ∧ 2 ≤ n ∧ Squarefree n ∧ ∀ p ∈ n.primeFactors, (p - 1) ∣ (n - 1)

/-- A **counterexample to Giuga's conjecture** is a composite integer `n` satisfying
`IsGiugaSum n`. -/
def IsGiugaCounterexample (n : ℕ) : Prop :=
  ¬ n.Prime ∧ IsGiugaSum n

/-- **Svinin's Bernoulli–Giuga function** (`arXiv:2607.18607v2`, October 2026):
`χ(n) = denom(B_{n-1} / (n - 1)) / (n * denom(B_{n-1} + 1 / n))`. -/
noncomputable def svininChi (n : ℕ) : ℚ :=
  ((bernoulli (n - 1) / ((n - 1 : ℕ) : ℚ)).den : ℚ) /
    ((n : ℚ) * ((bernoulli (n - 1) + 1 / (n : ℚ)).den : ℚ))

/-- Svinin's prime class `P_μ = {p prime : 3 ≤ p ∧ χ(p) = μ}` (`arXiv:2607.18607v2`, §3). -/
def SvininPrimeClass (μ : ℕ) : Set ℕ :=
  {p : ℕ | p.Prime ∧ 3 ≤ p ∧ svininChi p = (μ : ℚ)}

/-! ## Settled propositions -/

/-- **Resolution of Svinin's October 2026 Bernoulli–Giuga Class Conjecture (`arXiv:2607.18607v2`),
Adams's Theorem (1878), and Infinite Empty-Class Obstruction**. -/
def SvininBernoulliClass10ConjectureAndObstruction : Prop :=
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

/-- **Giuga's 1950 Characterization, Oddness, and Normality**. -/
def GiugaWeakAndCarmichaelCharacterization : Prop :=
  (∀ p : ℕ, p.Prime → IsGiugaSum p) ∧
  (∀ n : ℕ, 2 ≤ n → ¬ n.Prime → (IsGiugaSum n ↔ IsWeakGiuga n ∧ IsCarmichael n)) ∧
  (∀ n : ℕ, IsGiugaCounterexample n →
    n % 2 = 1 ∧ (∀ p ∈ n.primeFactors, 3 ≤ p) ∧
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ¬ (p ∣ (q - 1))))

/-- **Non-Redundancy of Weak Giuga and Carmichael Conditions**. -/
def GiugaWeakAndCarmichaelWitnessSeparation : Prop :=
  ((IsWeakGiuga 30 ∧ ¬ IsCarmichael 30) ∧
   (IsWeakGiuga 858 ∧ ¬ IsCarmichael 858) ∧
   (IsWeakGiuga 1722 ∧ ¬ IsCarmichael 1722)) ∧
  ((IsCarmichael 561 ∧ ¬ IsWeakGiuga 561) ∧
   (IsCarmichael 1105 ∧ ¬ IsWeakGiuga 1105) ∧
   (IsCarmichael 1729 ∧ ¬ IsWeakGiuga 1729))

/-! ## Claims -/

def Claim.svininBernoulliClass10ConjectureAndObstruction : Prop :=
  SvininBernoulliClass10ConjectureAndObstruction

def Claim.giugaWeakAndCarmichaelCharacterization : Prop :=
  GiugaWeakAndCarmichaelCharacterization

def Claim.giugaWeakAndCarmichaelWitnessSeparation : Prop :=
  GiugaWeakAndCarmichaelWitnessSeparation

end TruthMines.Results.GiugaPrimalityConjecture
