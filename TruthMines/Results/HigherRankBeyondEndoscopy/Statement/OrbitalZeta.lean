-- SPDX-License-Identifier: Apache-2.0
module

public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.Trace.Basic
public import TruthMines.Core.NumberTheory.Arith.Place.Residue
public import TruthMines.Core.NumberTheory.Automorphic.LocalIntegralDeterminant
public import TruthMines.Core.NumberTheory.Automorphic.Spherical
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.DedekindZeta

/-!
# Definitions for Higher-Rank `GL_n(K)` Beyond Endoscopy Orbital & Kloosterman Series

Canonical, proxy-free arithmetic and automorphic objects for the all-rank Beyond Endoscopy
Steinberg–Hitchin orbital completion, Yun trace-dual zeta function, quartic overorder obstruction,
zero-frequency Kloosterman–orbital Dirichlet series, and spherical Hecke / Satake matching over
arbitrary discrete valuation rings and arbitrary number fields `K`.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.HigherRankBeyondEndoscopy

open NumberField Polynomial
open scoped BigOperators Classical Polynomial Topology
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic

/-! ### 1. Steinberg–Hitchin Monogenic Orders and Yun's Trace-Dual Module -/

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

/-- The generic-fiber `F`-algebra `F[X] ⧸ (P_{a,c}(X))` over an `R`-algebra field `F`. -/
abbrev EtaleFiberAlgebra (R F : Type*) [CommRing R] [Field F] [Algebra R F]
    (n : ℕ) (a : Fin (n - 1) → R) (c : R) : Type _ :=
  AdjoinRoot ((steinbergCharPoly n a c).map (algebraMap R F))

/-- Canonical ring homomorphism `R[X] ⧸ (P_{a,c}) →+* F[X] ⧸ (P_{a,c})`. -/
def monogenicToEtale (R F : Type*) [CommRing R] [Field F] [Algebra R F]
    (n : ℕ) (a : Fin (n - 1) → R) (c : R) :
    MonogenicOrder R n a c →+* EtaleFiberAlgebra R F n a c :=
  AdjoinRoot.map (algebraMap R F) (steinbergCharPoly n a c)
    ((steinbergCharPoly n a c).map (algebraMap R F)) dvd_rfl

/-- Canonical `MonogenicOrder R n a c`-module structure on `EtaleFiberAlgebra R F n a c`
induced by `monogenicToEtale`. -/
instance instModuleMonogenicEtale (R F : Type*) [CommRing R] [Field F] [Algebra R F]
    (n : ℕ) (a : Fin (n - 1) → R) (c : R) :
    Module (MonogenicOrder R n a c) (EtaleFiberAlgebra R F n a c) :=
  Module.compHom (EtaleFiberAlgebra R F n a c) (monogenicToEtale R F n a c)

/-- The `R`-linear trace-dual `MonogenicOrder R n a c`-submodule
`R_{a,c}^∨ = {y ∈ F[X] ⧸ (P_{a,c}) | ∀ x ∈ R_{a,c}, Tr_{E/F}(y · x) ∈ algebraMap R F '' univ}`
used in Yun's orbital-integral zeta function (`[Yun13]`, `[DE26b, §2.1]`). -/
def monogenicTraceDual (R F : Type*) [CommRing R] [Field F] [Algebra R F]
    (n : ℕ) (a : Fin (n - 1) → R) (c : R) :
    Submodule (MonogenicOrder R n a c) (EtaleFiberAlgebra R F n a c) where
  carrier := {y : EtaleFiberAlgebra R F n a c |
    ∀ x : MonogenicOrder R n a c,
      Algebra.trace F (EtaleFiberAlgebra R F n a c)
        (y * monogenicToEtale R F n a c x) ∈ Set.range (algebraMap R F)}
  add_mem' {y₁ y₂} hy₁ hy₂ x := by
    rw [add_mul, map_add]
    rcases hy₁ x with ⟨r₁, hr₁⟩
    rcases hy₂ x with ⟨r₂, hr₂⟩
    exact ⟨r₁ + r₂, by rw [map_add, hr₁, hr₂]⟩
  zero_mem' x := ⟨0, by simp⟩
  smul_mem' m {y} hy x := by
    change Algebra.trace F (EtaleFiberAlgebra R F n a c)
      ((monogenicToEtale R F n a c m * y) * monogenicToEtale R F n a c x) ∈ _
    rw [mul_comm (monogenicToEtale R F n a c m) y, mul_assoc, ← map_mul]
    exact hy (m * x)

/-- Residue field cardinality `q = |R ⧸ 𝔪_R|` of a local commutative ring `R`. -/
def residueCard (R : Type*) [CommRing R] [IsLocalRing R] : ℕ :=
  Nat.card (IsLocalRing.ResidueField R)

/-- Yun's trace-dual submodule counting function `[q^{-k s}] J_{R_{a,c}}^{Yun}(s)`, counting
`MonogenicOrder R n a c`-submodules `M ⊆ R_{a,c}^∨` of quotient cardinality `q^k`. -/
def yunTraceDualCount (R F : Type*) [CommRing R] [IsLocalRing R] [Field F] [Algebra R F]
    (n : ℕ) (a : Fin (n - 1) → R) (c : R) (k : ℕ) : ℕ :=
  Nat.card {M : Submodule (MonogenicOrder R n a c) (monogenicTraceDual R F n a c) //
    Nat.card (monogenicTraceDual R F n a c ⧸ M) = (residueCard R) ^ k}

/-! ### 2. Local DVR Ideal-Counting, Reduced Orbital & Zero-Frequency Kloosterman Series -/

/-- Number `N_n(a, c; k)` of ideals `I ◁ R[X] ⧸ (P_{a,c}(X))` of finite quotient cardinality
`|R_{a,c} ⧸ I| = q^k`. Defined uniformly across all `(a, c) ∈ R^{n-1} × R`, including
`disc(P_{a,c}) = 0` and wildly ramified dyadic local rings. -/
def localIdealCount (R : Type*) [CommRing R] [IsLocalRing R]
    (n : ℕ) (a : Fin (n - 1) → R) (c : R) (k : ℕ) : ℕ :=
  Nat.card {I : Ideal (MonogenicOrder R n a c) //
    Nat.card (MonogenicOrder R n a c ⧸ I) = (residueCard R) ^ k}

/-- Reduced Arthur–Yun local orbital coefficient
`C_n(a, c; k) = [q^{-k s}] ((1 - q^{-s}) Z_{R_{a,c}}(s))`. -/
def localOrbitalCoeff (R : Type*) [CommRing R] [IsLocalRing R]
    (n : ℕ) (a : Fin (n - 1) → R) (c : R) : ℕ → ℤ
  | 0 => (localIdealCount R n a c 0 : ℤ)
  | k + 1 => (localIdealCount R n a c (k + 1) : ℤ) - (localIdealCount R n a c k : ℤ)

/-- Local Beyond Endoscopy zero-frequency Kloosterman–orbital average at level `k`:
`q^{-(n-1)k} ∑_{α ∈ (R ⧸ 𝔪_R^k)^{n-1}} C_n(α, c; k)`.
By Nakayama mod-`𝔪_R^k` periodicity (`Claim.all_rank_gorenstein_duality_and_nakayama_periodicity`),
`localOrbitalCoeff` is invariant on every coset modulo `𝔪_R^k`. -/
def localZeroFreqCoeff (R : Type*) [CommRing R] [IsLocalRing R]
    (n : ℕ) (c : R) (k : ℕ) : ℂ :=
  ((residueCard R : ℂ) ^ ((n - 1) * k))⁻¹ *
    ∑' α : Fin (n - 1) → (R ⧸ (IsLocalRing.maximalIdeal R) ^ k),
      (localOrbitalCoeff R n (fun i => Quotient.out (α i)) c k : ℂ)

/-- Gaussian `q`-binomial / complete homogeneous symmetric polynomial
`[e + m choose m]_x = h_e(1, x, x^2, …, x^m) = ∑_{d_0 + ⋯ + d_m = e} x^{∑_{i=0}^m i d_i}`,
analytic across all `x ∈ ℂ` (including `x = 1` and roots of unity). -/
def qBinom (e m : ℕ) (x : ℂ) : ℂ :=
  ∑ d ∈ (Fintype.piFinset fun _ : Fin (m + 1) => Finset.range (e + 1)).filter
      (fun d => (∑ i : Fin (m + 1), d i) = e),
    x ^ (∑ i : Fin (m + 1), (i : ℕ) * d i)

/-! ### 3. Quartic `ℤ_2[2^{1/4}]` Overorder Lattice for Deng–Espinosa's `GL_4` Obstruction -/

/-- The maximal `ℤ_2`-order `𝓞_E = ℤ_2[X] ⧸ (X^4 - 2)` of the totally ramified quartic local
field `E = ℚ_2(2^{1/4})`. -/
abbrev QuarticMaximalOrderZ2 : Type :=
  AdjoinRoot (X ^ 4 - C (2 : ℤ_[2]))

/-- Formal ideal-counting generating series `∑_{k ≥ 0} #{I ◁ A : |A ⧸ I| = 2^k} X^k` of a
`ℤ_2`-suborder `A ⊆ 𝓞_E`. -/
def subalgebraIdealZetaSeries (A : Subalgebra ℤ_[2] QuarticMaximalOrderZ2) : PowerSeries ℂ :=
  PowerSeries.mk fun k => (Nat.card {I : Ideal A // Nat.card (A ⧸ I) = 2 ^ k} : ℂ)

/-- A `ℤ_2`-subalgebra `A ⊆ 𝓞_E` is a regular semisimple monogenic quartic `ℤ_2`-order if it is
singly generated as `A = ℤ_2[α]` and has finite index `[𝓞_E : A] < ∞` in `𝓞_E`. -/
def IsRegularMonogenicQuarticOrderZ2 (A : Subalgebra ℤ_[2] QuarticMaximalOrderZ2) : Prop :=
  (∃ α : QuarticMaximalOrderZ2, Algebra.adjoin ℤ_[2] ({α} : Set QuarticMaximalOrderZ2) = A) ∧
    0 < Nat.card (QuarticMaximalOrderZ2 ⧸ A.toSubmodule)

/-! ### 4. Global Number-Field Ideal-Indexed Orbital Coefficients & Zero-Frequency Series -/

/-- An ideal `I ◁ (𝓞 K)[X] ⧸ (P_{a,c}(X))` has `(𝓞 K)`-Jordan–Hölder index ideal `𝔪` (`𝔪 ≠ ⊥`) if
`𝔪 · R_{a,c} ⊆ I` and at every finite place `v : FinPlace K` its `v`-primary quotient
`R_{a,c} ⧸ (I + 𝔭_v^{v(𝔪)} R_{a,c})` has cardinality `(Nm 𝔭_v)^{v(𝔪)}`. -/
def HasIndexIdeal {K : Type*} [Field K] [NumberField K] {n : ℕ}
    {a : Fin (n - 1) → 𝓞 K} {c : 𝓞 K}
    (I : Ideal (MonogenicOrder (𝓞 K) n a c)) (𝔪 : Ideal (𝓞 K)) : Prop :=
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

/-- Global reduced orbital coefficient `C_{n,K}(a, c; 𝔪)` obtained by Dedekind-zeta Möbius
deconvolution `∑_{𝔞 · 𝔡 = 𝔪} μ(𝔞) N_{n,K}(a, c; 𝔡)`. -/
def globalOrbitalCoeff (K : Type*) [Field K] [NumberField K]
    (n : ℕ) (a : Fin (n - 1) → 𝓞 K) (c : 𝓞 K) (𝔪 : Ideal (𝓞 K)) : ℤ :=
  ∑' p : {p : Ideal (𝓞 K) × Ideal (𝓞 K) // p.1 ≠ ⊥ ∧ p.2 ≠ ⊥ ∧ p.1 * p.2 = 𝔪},
    idealMoebius p.1.1 * (globalIdealCount K n a c p.1.2 : ℤ)

/-- Global Beyond Endoscopy zero-frequency Kloosterman–orbital average at nonzero ideal `𝔪`:
`(Nm 𝔪)^{-(n-1)} ∑_{α ∈ (𝓞 K ⧸ 𝔪)^{n-1}} C_{n,K}(α, c; 𝔪)`. -/
def globalZeroFreqCoeff (K : Type*) [Field K] [NumberField K]
    (n : ℕ) (c : 𝓞 K) (𝔪 : Ideal (𝓞 K)) : ℂ :=
  ((𝔪.absNorm : ℂ) ^ (n - 1))⁻¹ *
    ∑' α : Fin (n - 1) → (𝓞 K ⧸ 𝔪),
      (globalOrbitalCoeff K n (fun i => Quotient.out (α i)) c 𝔪 : ℂ)

/-! ### 5. Automorphic `GL_n(K_v)` Integral Determinant-`e` Hecke Orbit & Scaled-`ρ` Satake Data -/

/-- Right `GL_n(𝓞_v)`-coset space inside `GL_n(K_v)` (`FinitePlaceGL n v`) of integral matrices
with determinant valuation `e`: its cardinality is the trace of the unramified determinant-`e`
Hecke operator `τ_v^{(e)} = 1_{Mat_n(𝓞_v), v(det) = e}` on the trivial representation `1_{GL_n}`. -/
def integralDetOrbitQuotient {K : Type*} [Field K] [NumberField K]
    (n : ℕ) (v : FinPlace K) (e : ℕ) : Type _ :=
  {c : FinitePlaceGL n v ⧸ finitePlaceIntegralSubgroup n v //
    ∃ g : FinitePlaceGL n v, QuotientGroup.mk (s := finitePlaceIntegralSubgroup n v) g = c ∧
      (∀ i j : Fin n, ‖g.val i j‖ ≤ 1) ∧
      v.ord (Matrix.GeneralLinearGroup.det g) = (e : ℤ)}

/-- Unramified minimal-Borel Satake parameter at `(1 / m) ρ_{GL_n}` at finite place `v`, with
eigenvalues `{q_v^{(n - 1 - 2 i) / (2 m)}}_{0 ≤ i < n}` (`q_v = Nm(𝔭_v)`). -/
def scaledRhoSatakeParameter {K : Type*} [Field K] [NumberField K]
    (v : FinPlace K) (n m : ℕ) : SatakeParameter n :=
  ⟨Multiset.ofList (List.ofFn fun i : Fin n =>
      Units.mk0
        (Complex.exp
          (((((n : ℤ) - 1 - 2 * ((i : ℕ) : ℤ) : ℤ) : ℂ) / (2 * (m : ℂ))) *
            Complex.log (v.asIdeal.absNorm : ℂ)))
        (Complex.exp_ne_zero _)),
    by simp⟩

/-- Degree-`e` complete homogeneous Satake trace `[X^e] (∏_{α ∈ a} (1 - α X))⁻¹` in `ℂ[[X]]`. -/
def satakeCompleteHomogeneousTrace {n : ℕ} (a : SatakeParameter n) (e : ℕ) : ℂ :=
  PowerSeries.coeff e (Ring.inverse (↑a.eulerPolynomial : PowerSeries ℂ))

end TruthMines.Results.HigherRankBeyondEndoscopy
