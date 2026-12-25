module

public import TruthMines.Core.NumberTheory.PowerFree.BelyiDivisors
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Order.Real

/-!
# Definitions and Claims for Power-Free Values of Separable Polynomials at Prime Arguments

Defines the local invertible-residue fibers, Euler-product densities (`primeDensity`,
`singlePrimeDensity`), prime counting functions (`familyPrimeCount`, `singlePrimeCount`),
and all five headline asymptotic density and local-to-global dichotomy claims.
-/

@[expose] public noncomputable section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree
open scoped Topology Classical

namespace TruthMines.Results.PrimePolynomialPowerFree

/-- The $\ell$-primary divisor $\ell^{v_\ell(q)}$ of a modulus $q$. -/
def qPart (q ℓ : ℕ) : ℕ := ℓ ^ q.factorization ℓ

/-- Combined $\ell$-adic exponent $\max(v_\ell(q), k)$ needed to resolve both $n \bmod q_\ell$ and
$F(n) \bmod \ell^k$. -/
def localExp (k q ℓ : ℕ) : ℕ := max (q.factorization ℓ) k

/-- Combined $\ell$-primary modulus $\ell^{\max(v_\ell(q), k)}$. -/
def localMod (k q ℓ : ℕ) : ℕ := ℓ ^ localExp k q ℓ

/-- Invertible residues modulo `localMod k q ℓ` lying over `a mod qPart q ℓ`. -/
def unitFiber (k q a ℓ : ℕ) : Finset ℕ :=
  (range (localMod k q ℓ)).filter fun u =>
    u.Coprime (localMod k q ℓ) ∧ u ≡ a [MOD qPart q ℓ]

/-- Invertible residues in `unitFiber k q a ℓ` where at least one $F \in \mathcal{F}$ is divisible
by $\ell^k$. -/
def badFiber (ℱ : Finset ℤ[X]) (k q a ℓ : ℕ) : Finset ℕ :=
  (unitFiber k q a ℓ).filter fun u => ∃ F ∈ ℱ, ℓ ^ k ∣ value F u

/-- Fraction of invertible residues in `unitFiber k q a ℓ` obstructed at $\ell^k$. -/
def localBadFreq (ℱ : Finset ℤ[X]) (k q a ℓ : ℕ) : ℝ :=
  (#(badFiber ℱ k q a ℓ) : ℝ) / (#(unitFiber k q a ℓ) : ℝ)

/-- Global prime-argument Euler-product density in the residue class $p \equiv a \pmod q$. -/
def primeDensity (ℱ : Finset ℤ[X]) (k q a : ℕ) : ℝ :=
  (q.totient : ℝ)⁻¹ * ∏' p : Nat.Primes, (1 - localBadFreq ℱ k q a p.val)

/-- Number of invertible roots $\rho_F^*(m) = \#\{0 \le u < m : \gcd(u, m) = 1 \land m \mid |F(u)|\}$
modulo $m$. -/
def coprimeRootCount (F : ℤ[X]) (m : ℕ) : ℕ :=
  #((range m).filter fun u => u.Coprime m ∧ m ∣ value F u)

/-- Canonical modulus-$1$ prime-argument Euler-product density
$c_{F,k}^* = \prod_p (1 - \rho_F^*(p^k) / \varphi(p^k))$ for a single polynomial $F$. -/
def singlePrimeDensity (F : ℤ[X]) (k : ℕ) : ℝ :=
  ∏' p : Nat.Primes, (1 - (coprimeRootCount F (p.val ^ k) : ℝ) / ((p.val ^ k).totient : ℝ))

/-- Number of primes $p \le N$ satisfying $p \equiv a \pmod q$ such that $|F(p)|$ is $k$-free for
every $F \in \mathcal{F}$. -/
def familyPrimeCount (ℱ : Finset ℤ[X]) (k q a N : ℕ) : ℕ :=
  #(N.primesLE.filter fun p : ℕ => p ≡ a [MOD q] ∧ ∀ F ∈ ℱ, Free k (value F p))

/-- Number of primes $p \le N$ such that $|F(p)|$ is $k$-free. -/
def singlePrimeCount (F : ℤ[X]) (k N : ℕ) : ℕ :=
  #(N.primesLE.filter fun p : ℕ => Free k (value F p))

/-- Unconditional asymptotic prime density of simultaneous $k$-free values for any finite family
of separable integer polynomials along primes in any coprime arithmetic progression. -/
def Claim.family_progression_power_free : Prop :=
  ∀ {ℱ : Finset ℤ[X]} {k q a : ℕ},
    (∀ F ∈ ℱ, Simple F) → 2 ≤ k → 1 ≤ q → a.Coprime q →
    Tendsto (fun N : ℕ => (familyPrimeCount ℱ k q a N : ℝ) / (N.primeCounting : ℝ))
      atTop (𝓝 (primeDensity ℱ k q a)) ∧
    Tendsto (fun N : ℕ => (familyPrimeCount ℱ k q a N : ℝ) / ((N : ℝ) / log (N : ℝ)))
      atTop (𝓝 (primeDensity ℱ k q a))

/-- Sharp local-to-global positivity dichotomy for simultaneous $k$-free values along primes
in coprime arithmetic progressions. -/
def Claim.family_progression_positivity_dichotomy : Prop :=
  ∀ {ℱ : Finset ℤ[X]} {k q a : ℕ},
    (∀ F ∈ ℱ, Simple F) → 2 ≤ k → 1 ≤ q → a.Coprime q →
    0 ≤ primeDensity ℱ k q a ∧
    (primeDensity ℱ k q a = 0 →
      {p : ℕ | p.Prime ∧ p ≡ a [MOD q] ∧ ∀ F ∈ ℱ, Free k (value F p)}.Subsingleton) ∧
    (0 < primeDensity ℱ k q a ↔
      {p : ℕ | p.Prime ∧ p ≡ a [MOD q] ∧ ∀ F ∈ ℱ, Free k (value F p)}.Infinite) ∧
    (0 < primeDensity ℱ k q a ↔
      ∃ p₁ p₂ : ℕ, p₁ ≠ p₂ ∧ p₁.Prime ∧ p₂.Prime ∧ p₁ ≡ a [MOD q] ∧ p₂ ≡ a [MOD q] ∧
        (∀ F ∈ ℱ, Free k (value F p₁)) ∧ (∀ F ∈ ℱ, Free k (value F p₂))) ∧
    (0 < primeDensity ℱ k q a ↔
      ∀ ℓ : Nat.Primes,
        ∃ n : ℕ, n.Coprime ℓ.val ∧ n ≡ a [MOD q] ∧ ∀ F ∈ ℱ, ¬ ℓ.val ^ k ∣ value F n)

/-- Unconditional $k$-th-power-free prime-argument density limit for a single separable
polynomial $F \in \mathbb{Z}[X]$ and every $k \ge 2$. -/
def Claim.prime_power_free : Prop :=
  ∀ {F : ℤ[X]} {k : ℕ}, Simple F → 2 ≤ k →
    HasProd (fun p : Nat.Primes =>
      1 - (coprimeRootCount F (p.val ^ k) : ℝ) / ((p.val ^ k).totient : ℝ))
      (singlePrimeDensity F k) ∧
    Tendsto (fun N : ℕ => (singlePrimeCount F k N : ℝ) / (N.primeCounting : ℝ))
      atTop (𝓝 (singlePrimeDensity F k)) ∧
    Tendsto (fun N : ℕ => (singlePrimeCount F k N : ℝ) / ((N : ℝ) / log (N : ℝ)))
      atTop (𝓝 (singlePrimeDensity F k))

/-- Unconditional squarefree prime-argument density limit stated directly via `Squarefree`. -/
def Claim.prime_squarefree_values : Prop :=
  ∀ {F : ℤ[X]}, (F.map (algebraMap ℤ ℚ)).Separable →
    HasProd (fun p : Nat.Primes =>
      1 - (coprimeRootCount F (p.val ^ 2) : ℝ) / ((p.val ^ 2).totient : ℝ))
      (singlePrimeDensity F 2) ∧
    Tendsto (fun N : ℕ =>
      (#(N.primesLE.filter fun p : ℕ => Squarefree (F.eval (p : ℤ))) : ℝ) /
        (N.primeCounting : ℝ))
      atTop (𝓝 (singlePrimeDensity F 2)) ∧
    Tendsto (fun N : ℕ =>
      (#(N.primesLE.filter fun p : ℕ => Squarefree (F.eval (p : ℤ))) : ℝ) /
        ((N : ℝ) / log (N : ℝ)))
      atTop (𝓝 (singlePrimeDensity F 2))

/-- Sharp local-to-global dichotomy for squarefree values of a separable polynomial at primes. -/
def Claim.prime_squarefree_dichotomy : Prop :=
  ∀ {F : ℤ[X]}, (F.map (algebraMap ℤ ℚ)).Separable →
    0 ≤ singlePrimeDensity F 2 ∧
    (singlePrimeDensity F 2 = 0 →
      {p : ℕ | p.Prime ∧ Squarefree (F.eval (p : ℤ))}.Subsingleton) ∧
    (0 < singlePrimeDensity F 2 ↔
      {p : ℕ | p.Prime ∧ Squarefree (F.eval (p : ℤ))}.Infinite) ∧
    (0 < singlePrimeDensity F 2 ↔
      ∃ p₁ p₂ : ℕ, p₁ ≠ p₂ ∧ p₁.Prime ∧ p₂.Prime ∧
        Squarefree (F.eval (p₁ : ℤ)) ∧ Squarefree (F.eval (p₂ : ℤ))) ∧
    (0 < singlePrimeDensity F 2 ↔
      ∀ ℓ : Nat.Primes, ∃ n : ℕ, n.Coprime ℓ.val ∧ ¬ ((ℓ.val : ℤ) ^ 2) ∣ F.eval (n : ℤ))

end TruthMines.Results.PrimePolynomialPowerFree
