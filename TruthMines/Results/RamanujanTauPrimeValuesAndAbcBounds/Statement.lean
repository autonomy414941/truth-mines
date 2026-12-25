module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Statements for Prime Values of Ramanujan's `τ`-Function and Sharp `abc` Layer Exponents

Self-contained definitions and headline claims for
`TruthMines.Results.RamanujanTauPrimeValuesAndAbcBounds`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.RamanujanTauPrimeValuesAndAbcBounds

open scoped BigOperators Polynomial
open Polynomial

/-- Canonical finite `q`-product definition of Ramanujan's `τ(n)` (`Δ(q) = q ∏_{m ≥ 1} (1 - q^m)^{24}`). -/
noncomputable def ramanujanTau (n : ℕ) : ℤ :=
  ((X : ℤ[X]) * ∏ m ∈ Finset.Icc 1 n, (1 - (X : ℤ[X]) ^ m) ^ 24).coeff n

/-- Normalized level-1 weight-12 integer Hecke eigenform recurrence (Mordell 1917). -/
structure IsWeight12HeckeEigenSeq (τ : ℕ → ℤ) : Prop where
  tau_one : τ 1 = 1
  tau_mul_coprime : ∀ {m n : ℕ}, m.Coprime n → τ (m * n) = τ m * τ n
  tau_prime_pow_succ : ∀ {p r : ℕ}, p.Prime →
    τ (p ^ (r + 2)) = τ p * τ (p ^ (r + 1)) - (p : ℤ) ^ 11 * τ (p ^ r)

/-- Non-occurrence of `±1` for `n ≥ 2` (Lygeros–Rozier 2013; Balakrishnan–Craig–Ono 2022). -/
def NoUnitValuesAfterOne (τ : ℕ → ℤ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → |τ n| ≠ 1

/-- The finite set of prime divisors of `n : ℕ`. -/
def natPrimeDivisors (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter (fun p ↦ p.Prime ∧ p ∣ n)

/-- Radical `rad(n) = ∏_{p ∣ n, p prime} p` on `ℕ` (`natRadical 0 = 1`). -/
def natRadical (n : ℕ) : ℕ :=
  ∏ p ∈ natPrimeDivisors n, p

/-- Integer radical `rad(z) = rad(|z|)`. -/
def intRadical (z : ℤ) : ℕ :=
  natRadical z.natAbs

/-- The **Masser–Oesterlé `abc` Conjecture** (`arXiv:2603.29970v3`, Section 1). -/
def AbcConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧
      ∀ a b c : ℤ, a ≠ 0 → b ≠ 0 → c ≠ 0 →
        IsCoprime a b → a + b = c →
          |(c : ℝ)| ≤ C * ((intRadical (a * b * c) : ℝ) ^ (1 + ε))

/-- Finite set of primes `ℓ ≤ X` occurring as `|τ(n)| = ℓ` for some `n ≥ 1`. -/
noncomputable def tauPrimeValueFinset (τ : ℕ → ℤ) (X : ℝ) : Finset ℕ :=
  open Classical in
  (Finset.Icc 1 ⌊X⌋₊).filter (fun ℓ ↦ ℓ.Prime ∧ ∃ n : ℕ, 1 ≤ n ∧ |τ n| = (ℓ : ℤ))

/-- Prime-value counting function `S(X) := #{ℓ ≤ X : ℓ prime and ∃ n ≥ 1, |τ(n)| = ℓ}`. -/
noncomputable def tauPrimeValueCount (τ : ℕ → ℤ) (X : ℝ) : ℕ :=
  (tauPrimeValueFinset τ X).card

/-- Layer-`k` prime-value finset `#{ℓ ≤ X : ℓ prime and ∃ p prime, |τ(p^{2k})| = ℓ}`. -/
noncomputable def tauLayerPrimeValueFinset (τ : ℕ → ℤ) (k : ℕ) (X : ℝ) : Finset ℕ :=
  open Classical in
  (Finset.Icc 1 ⌊X⌋₊).filter (fun ℓ ↦ ℓ.Prime ∧ ∃ p : ℕ, p.Prime ∧ |τ (p ^ (2 * k))| = (ℓ : ℤ))

/-- Layer-`k` prime-value counting function `S_k(X)`. -/
noncomputable def tauLayerPrimeValueCount (τ : ℕ → ℤ) (k : ℕ) (X : ℝ) : ℕ :=
  (tauLayerPrimeValueFinset τ k X).card

/-- Asymptotic tail bound on layers `k > K` with logarithmic layer cutoff `log X / (2 log 2)`. -/
def XiongHigherLayerBound (τ : ℕ → ℤ) (K : ℕ) (θ : ℝ) : Prop :=
  ∃ X_min C_tail : ℝ, 2 ≤ X_min ∧ 0 < C_tail ∧
    ∀ X : ℝ, X_min ≤ X →
      (∀ k : ℕ, K < k → (tauLayerPrimeValueCount τ k X : ℝ) ≤ C_tail * X ^ θ) ∧
      (∀ k : ℕ, Real.log X / (2 * Real.log 2) ≤ (k : ℝ) →
        tauLayerPrimeValueCount τ k X = 0)

/-- `Proposition 9` of Angdinata, Chen, Ono et al. (`arXiv:2603.29970v3`) / Xiong (`arXiv:2311.12073v4`). -/
abbrev XiongProposition9 (τ : ℕ → ℤ) : Prop :=
  XiongHigherLayerBound τ 2 ((1 : ℝ) / 2)

/-- Unconditional odd-square parity characterization `Odd (τ(n)) ↔ ∃ k, n = (2k + 1)^2`. -/
def RamanujanTauOddSquareParity : Prop :=
  ∀ n : ℕ, Odd (ramanujanTau n) ↔ ∃ k : ℕ, n = (2 * k + 1) ^ 2

def Claim.ramanujanTauOddSquareParity_settled : Prop :=
  RamanujanTauOddSquareParity

/-- Universal fixed-layer `abc` upper bound `S_k(X) = O_{k, η}(X^{2/9 + η})` across all `k ≥ 1`. -/
def RamanujanTauAbcAllLayers2Over9Bound : Prop :=
  AbcConjecture →
    ∀ (τ : ℕ → ℤ), IsWeight12HeckeEigenSeq τ →
      ∀ k : ℕ, 1 ≤ k →
        ∀ η : ℝ, 0 < η →
          ∃ C : ℝ, 0 < C ∧
            ∀ X : ℝ, 1 ≤ X →
              (tauLayerPrimeValueCount τ k X : ℝ) ≤ C * X ^ ((2 : ℝ) / 9 + η)

def Claim.ramanujanTauAbcAllLayers2Over9Bound_settled : Prop :=
  RamanujanTauAbcAllLayers2Over9Bound

/-- Upgrade of `Theorem 1` of Angdinata, Chen, Ono et al. (`arXiv:2603.29970v3`) to `O(X^{1/2} log X)`. -/
def RamanujanTauTheorem1HalfLogUpgrade : Prop :=
  AbcConjecture →
    IsWeight12HeckeEigenSeq ramanujanTau →
      NoUnitValuesAfterOne ramanujanTau →
        XiongProposition9 ramanujanTau →
          ∃ X_start C_total : ℝ, 2 ≤ X_start ∧ 0 < C_total ∧
            ∀ X : ℝ, X_start ≤ X →
              (tauPrimeValueCount ramanujanTau X : ℝ) ≤
                C_total * X ^ ((1 : ℝ) / 2) * Real.log X

def Claim.ramanujanTauTheorem1HalfLogUpgrade_settled : Prop :=
  RamanujanTauTheorem1HalfLogUpgrade

end TruthMines.Results.RamanujanTauPrimeValuesAndAbcBounds

end
