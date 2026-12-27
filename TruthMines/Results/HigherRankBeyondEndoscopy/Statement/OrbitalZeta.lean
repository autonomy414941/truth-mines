-- SPDX-License-Identifier: Apache-2.0
module

public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TruthMines.Core.NumberTheory.Arith.Place.Residue

/-!
# Definitions for All-Rank Monogenic Orbital Zeta and Beyond Endoscopy Zero-Frequency Series

Canonical, proxy-free arithmetic objects for the all-rank averaged reduced monogenic ideal-zeta
series and Beyond Endoscopy zero-frequency Kloosterman–orbital Dirichlet series over arbitrary
discrete valuation rings and arbitrary number fields `K`:

* `steinbergCharPoly` and `MonogenicOrder`: the monic degree-`n` characteristic polynomial
  `P_{a,c}(X) = X^n + ∑_{i < n-1} (-1)^{i+1} a_i X^{n-1-i} + (-1)^n c` on the `GL_n`
  Steinberg–Hitchin fiber at determinant `c ∈ R` and trace coordinates `a ∈ R^{n-1}`, and its
  monogenic quotient ring `R[X] ⧸ (P_{a,c}(X))` (`AdjoinRoot (steinbergCharPoly n a c)`).
* `residueCard`, `localIdealCount`, `localOrbitalCoeff`, and `qBinom`: the finite-index ideal
  counts `N_n(a, c; k) = #{I ◁ R_{a,c} : |R_{a,c} ⧸ I| = q^k}`, reduced coefficients
  `C_n(a, c; k) = [q^{-k s}]((1 - q^{-s}) Z_{R_{a,c}}(s))`, and Gaussian `q`-binomial polynomial
  `[e + m choose m]_x = ∑_{d_0 + ⋯ + d_m = e} x^{∑_i i d_i}`.
* `HasIndexIdeal`, `globalIdealCount`, `idealMoebius`, and `globalOrbitalCoeff`: global
  `(𝓞 K)`-ideal-indexed ideal counts `N_{n,K}(a, c; 𝔪)` and Dedekind-zeta Möbius-deconvolved
  orbital coefficients `C_{n,K}(a, c; 𝔪)` across all `(a, c) ∈ (𝓞 K)^{n-1} × (𝓞 K)`.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.HigherRankBeyondEndoscopy

open NumberField Polynomial
open scoped BigOperators Classical Polynomial
open TruthMines.Core.NumberTheory.Arith

/-! ### 1. Steinberg–Hitchin Monogenic Orders -/

/-- Monic degree-`n` characteristic polynomial on the `GL_n` Steinberg–Hitchin fiber at
determinant `c ∈ R` with trace coordinates `a : Fin (n - 1) → R`:
`P_{a,c}(X) = X^n + ∑_{i < n-1} (-1)^{i+1} a_i X^{n-1-i} + (-1)^n c`. -/
def steinbergCharPoly {R : Type*} [CommRing R] (n : ℕ)
    (a : Fin (n - 1) → R) (c : R) : R[X] :=
  X ^ n +
    (∑ i : Fin (n - 1),
      C ((-1 : R) ^ ((i : ℕ) + 1) * a i) * X ^ (n - 1 - (i : ℕ))) +
    C ((-1 : R) ^ n * c)

/-- The monogenic `R`-order `R[X] ⧸ (P_{a,c}(X))`, defined uniformly across both the regular
semisimple locus `disc(P_{a,c}) ≠ 0` and the singular discriminant locus `disc(P_{a,c}) = 0`. -/
abbrev MonogenicOrder (R : Type*) [CommRing R] (n : ℕ)
    (a : Fin (n - 1) → R) (c : R) : Type _ :=
  AdjoinRoot (steinbergCharPoly n a c)

/-! ### 2. Local DVR Ideal-Counting & Reduced Orbital Coefficients -/

/-- Residue field cardinality `q = |R ⧸ 𝔪_R|` of a local commutative ring `R`. -/
def residueCard (R : Type*) [CommRing R] [IsLocalRing R] : ℕ :=
  Nat.card (IsLocalRing.ResidueField R)

/-- Number `N_n(a, c; k)` of ideals `I ◁ R[X] ⧸ (P_{a,c}(X))` of finite quotient cardinality
`|R_{a,c} ⧸ I| = q^k`. -/
def localIdealCount (R : Type*) [CommRing R] [IsLocalRing R]
    (n : ℕ) (a : Fin (n - 1) → R) (c : R) (k : ℕ) : ℕ :=
  Nat.card {I : Ideal (MonogenicOrder R n a c) //
    Nat.card (MonogenicOrder R n a c ⧸ I) = (residueCard R) ^ k}

/-- Reduced local orbital coefficient `C_n(a, c; k) = [q^{-k s}] ((1 - q^{-s}) Z_{R_{a,c}}(s))`. -/
def localOrbitalCoeff (R : Type*) [CommRing R] [IsLocalRing R]
    (n : ℕ) (a : Fin (n - 1) → R) (c : R) : ℕ → ℤ
  | 0 => (localIdealCount R n a c 0 : ℤ)
  | k + 1 => (localIdealCount R n a c (k + 1) : ℤ) - (localIdealCount R n a c k : ℤ)

/-- Gaussian `q`-binomial / complete homogeneous symmetric polynomial
`[e + m choose m]_x = h_e(1, x, x^2, …, x^m) = ∑_{d_0 + ⋯ + d_m = e} x^{∑_{i=0}^m i d_i}`. -/
def qBinom (e m : ℕ) (x : ℂ) : ℂ :=
  ∑ d ∈ (Fintype.piFinset fun _ : Fin (m + 1) => Finset.range (e + 1)).filter
      (fun d => (∑ i : Fin (m + 1), d i) = e),
    x ^ (∑ i : Fin (m + 1), (i : ℕ) * d i)

/-! ### 3. Global Number-Field Ideal-Indexed Orbital Coefficients -/

/-- An ideal `I ◁ (𝓞 K)[X] ⧸ (P_{a,c}(X))` has `(𝓞 K)`-Jordan–Hölder index ideal `𝔪` (`𝔪 ≠ ⊥`) if
`𝔪 ≠ ⊥`, `𝔪 · R_{a,c} ⊆ I`, and at every finite place `v : FinPlace K` its `v`-primary quotient
`R_{a,c} ⧸ (I + 𝔭_v^{v(𝔪)} R_{a,c})` has cardinality `(Nm 𝔭_v)^{v(𝔪)}`. -/
def HasIndexIdeal {K : Type*} [Field K] [NumberField K] {n : ℕ}
    {a : Fin (n - 1) → 𝓞 K} {c : 𝓞 K}
    (I : Ideal (MonogenicOrder (𝓞 K) n a c)) (𝔪 : Ideal (𝓞 K)) : Prop :=
  𝔪 ≠ ⊥ ∧
    Ideal.map (algebraMap (𝓞 K) (MonogenicOrder (𝓞 K) n a c)) 𝔪 ≤ I ∧
    ∀ v : FinPlace K,
      Nat.card (MonogenicOrder (𝓞 K) n a c ⧸
        (I ⊔ Ideal.map (algebraMap (𝓞 K) (MonogenicOrder (𝓞 K) n a c))
          (v.asIdeal ^ multiplicity v.asIdeal 𝔪))) =
        v.asIdeal.absNorm ^ multiplicity v.asIdeal 𝔪

/-- Global count `N_{n,K}(a, c; 𝔪)` of ideals `I ◁ (𝓞 K)[X] ⧸ (P_{a,c}(X))` with index ideal `𝔪`. -/
def globalIdealCount (K : Type*) [Field K] [NumberField K]
    (n : ℕ) (a : Fin (n - 1) → 𝓞 K) (c : 𝓞 K) (𝔪 : Ideal (𝓞 K)) : ℕ :=
  Nat.card {I : Ideal (MonogenicOrder (𝓞 K) n a c) // HasIndexIdeal I 𝔪}

/-- Arithmetic Möbius function `μ(𝔞) ∈ {-1, 0, 1}` on integral ideals of `𝓞 K`. -/
def idealMoebius {K : Type*} [Field K] [NumberField K] (𝔞 : Ideal (𝓞 K)) : ℤ :=
  if 𝔞 = ⊥ then 0
  else if ∃ v : FinPlace K, v.asIdeal ^ 2 ∣ 𝔞 then 0
  else (-1 : ℤ) ^ Nat.card {v : FinPlace K // v.asIdeal ∣ 𝔞}

/-- Global reduced orbital coefficient `C_{n,K}(a, c; 𝔪) = ∑_{𝔞 · 𝔡 = 𝔪} μ(𝔞) N_{n,K}(a, c; 𝔡)`
obtained by Dedekind-zeta Möbius deconvolution. -/
def globalOrbitalCoeff (K : Type*) [Field K] [NumberField K]
    (n : ℕ) (a : Fin (n - 1) → 𝓞 K) (c : 𝓞 K) (𝔪 : Ideal (𝓞 K)) : ℤ :=
  ∑' p : {p : Ideal (𝓞 K) × Ideal (𝓞 K) // p.1 ≠ ⊥ ∧ p.2 ≠ ⊥ ∧ p.1 * p.2 = 𝔪},
    idealMoebius p.1.1 * (globalIdealCount K n a c p.1.2 : ℤ)

end TruthMines.Results.HigherRankBeyondEndoscopy
