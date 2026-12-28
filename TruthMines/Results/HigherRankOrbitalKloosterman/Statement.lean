-- SPDX-License-Identifier: MIT
module

public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import TruthMines.Results.HigherRankBeyondEndoscopy.Statement.IdealZeta
public import TruthMines.Results.HigherRankOrbitalKloosterman.Statement.CubicOverorder

/-!
# Two-Index `GL(3, ℚ)` Over-Ring Kloosterman Evaluation, All-Rank Veronese Collapse, and Nonzero-Frequency Orbital-Zeta Meromorphic Continuation

In *Beyond Endoscopy for $\mathrm{GL}(3, \mathbb{Q})$: Isolation of the residual spectrum via
Poisson Summation* (`arXiv:2603.21506v2`, §§1.2, 1.5, Definition 15, §7.2 equations (8)–(12), and
§8.1–8.3 equations (13)–(17)), Deng and Espinosa rewrite the `GL(3, ℚ)` regular-elliptic orbital
integrals via cubic over-ring weights `S^ε(a, b; N, f)` (including non-Gorenstein over-rings with
`a_R(q) = 1`, extended across singular classes `disc = 0` by mod-`N f^2` periodicity), evaluate the
zero-frequency (`(ξ, η) = (0, 0)`) Dirichlet series `𝔻^±(z)` in Theorem 5, and note in §§1.2 and
1.5 that understanding the nonzero-frequency sums `𝒦_{N, f}^ε(ξ, η)` in equation (12), the
completion sum `Σ(f^{p, k})`, and the shifted contours remains open. Companion arithmetic background
appears in Deng and Espinosa, *Yun's zeta function and the overorder zeta function for Gorenstein
cubic orders* (`arXiv:2608.22431v1`, Theorem 1.1 and Proposition 10.3), Zhiwei Yun, *Orbital
integrals and Dedekind zeta functions* (`arXiv:1303.2420v2`, Theorem 1.1, §2.1, and Remark 2.4,
where Euler's trace-dual identity `R_{a, c}^∨ = P'_{a, c}(γ)^{-1} R_{a, c}` identifies monogenic
ideal counting with `J_{R_{a, c}}(s)` on the reduced étale locus `disc(P_{a, c}) ≠ 0`, while
monogenic ideal counts and over-ring weights remain well-defined and mod-`M` periodic across
`disc(P_{a, c}) = 0`), and Melissa Emory, Malors Espinosa-Lara, Debanjana Kundu, and Tian An Wong,
*Beyond Endoscopy via Poisson Summation for $\mathrm{GL}(2, K)$* (`arXiv:2404.10139v2`, §§2.6.1 and
2.6.3, discussing higher-rank `GL(n)` non-archimedean orbital-integral formulas and lattice
completion).

Note on analytic scope and rank-`2` contrast:
* In equation (12) of `arXiv:2603.21506v2`, `𝒦_{N, f}^ε(ξ, η)` is weighted by the archimedean
  Fourier transform `Θ̂_{N, f}^ε(ξ / (N f^2), η / (N f^2))` (which by Definition 15 depends on
  `(N, f)` exclusively through `M = N f^2`). Evaluating `𝒦_{N, f}^c(ξ, η)`, establishing explicit
  `ξ`-uniform bounds, and continuing the arithmetic Dirichlet series resolve the exact arithmetic
  evaluation and complex-analytic pole structure of the individual nonzero-frequency transforms,
  without claiming an archimedean sum bound on `Σ((ξ, η) ≠ (0, 0))`.
* At rank `n = 2`, the unreduced ideal-count Fourier average gives `M⁻¹ S(ξ_0, c ξ_0; M)`, while
  Möbius deconvolution (`globalReducedIdealCoeff`, dividing by `ζ(s + 1)`) shifts e.g. `c = 1,
  ξ_0 = 2, M = 2` from `S(2, 2; 2) / 2 = +1/2` to `-1/2`. Under the parameterization `2 w = s + 1`
  of Eren Mehmet Kıral, *Opposite Sign Kloosterman Sum Zeta Function* (`arXiv:1504.01860v1`,
  equation (1) and Proposition 8), Selberg's rank-`2` Kloosterman zeta series converges only on
  `Re(s) > 1/2`, may carry real exceptional poles in `(0, 1/2)`, and has infinitely many non-real
  Maass cusp-form spectral poles `s = ±2 i r_j` along the line `Re(s) = 0`. At zero frequency
  (`ξ = 0`, `TruthMines.Results.HigherRankBeyondEndoscopy`), the rank-`n` series has real poles at
  `s = 1/2, 1/3, …, 1/n` in `{Re(s) > 0}`.

Extending from `GL(3, ℚ)` to arbitrary ranks `n ≥ 3` on top of
`TruthMines.Results.HigherRankBeyondEndoscopy.Statement.IdealZeta` as well as directly on
Deng–Espinosa's two-index `GL(3, ℚ)` over-ring sums `𝒦_{N, f}^c(ξ, η)`, we establish three results:

1. **All-Rank Local DVR Veronese Collapse & Explicit `(ξ, c)`-Uniform Polynomial-GCD Decay
   (`Claim.all_rank_local_orbital_kloosterman_veronese_collapse`)**:
   Over *every* discrete valuation ring `R` with finite residue field of size `q = residueCard R`
   and *every* rank `n ≥ 3`, `localOrbitalKloostermanCoeff` is invariant under changing the
   mod-`𝔪_R^k` coset section `rep`, collapses on unit-coordinate frequencies onto the rank-`1`
   Veronese cone to `q^{-k} ψ(u (y^n + (-1)^n c))`, vanishes for `k > K₀` (`K₀` quantified before
   `rep`, independent of `c`, `rep`, and `ψ`) whenever `ξ ≠ 0` lies off the Veronese cone, and
   satisfies the completely explicit `(ξ, c)`-uniform bound
   `‖localOrbitalKloostermanCoeff R n rep ξ c k ψ‖ ≤ (localFreqGcdCard R k ξ)^10 · q^{-k}` with
   constant `1` across *all* `ξ : Fin (n - 1) → R`, *all* `c ∈ R`, *all* `k ≥ 1`, *all* sections
   `rep`, and *all* level-`k` primitive characters `ψ`.
2. **All-Rank Global Continuation, Imprimitive Veronese Bad-Prime Stabilization, and Möbius–Ramanujan
   Pole Dichotomy over `ℚ` (`Claim.higher_rank_global_orbital_kloosterman_dichotomy`)**:
   For *every* `n ≥ 3`, *every* `c ∈ ℤ \ {0}`, and *every* `ξ ∈ ℤ^{n - 1} \ {0}`:
   - `orbitalKloostermanCoeff` is independent of `rep` and satisfies the explicit `(ξ, c)`-uniform
     bound `‖orbitalKloostermanCoeff n rep ξ c M‖ ≤ (freqModGcd n ξ M)^10 / M` for every `M ≥ 1`.
   - `orbitalKloostermanSeries` converges absolutely on `{s ∈ ℂ | 0 < Re(s)}` and continues to a
     meromorphic function `F` on `ℂ` that is holomorphic on `ℂ \ {-m : m ∈ ℕ}` (zero poles in
     `{Re(s) > 0}` and zero non-real poles on `Re(s) = 0`) with at most simple poles at `-m`.
   - Off the Veronese cone (`¬ IsVeroneseDualFreq n ξ`), `F` is an entire finite Dirichlet
     polynomial.
   - Across the **entire** Veronese cone (`IsVeroneseDualFreq n ξ`, including imprimitive
     frequencies `ξ = g ξ^prim` with `|g| > 1`), prime-power CRT twists `α • ξ` (`q ∤ α`) vanish for
     `k > K_q` whenever `q ∣ Θ.den` and stabilize for `k > K_q` whenever `q ∤ Θ.den` to
     `q^{-k} · W_q(α mod q^{C_q}) · exp(2πi (α · Θ.num · (Θ.den⁻¹ mod q^k)) / q^k)`, explaining
     why bad-prime denominators re-combine with good-prime Euler factors into `ZMod.LFunction`
     without generating geometric-series poles on `Re(s) = -1`.
   - On the primitive Veronese cone (`IsVeroneseDualFreq n ξ ∧ IsPrimitiveDualFreq n ξ`),
     `orbitalKloostermanCoeff` equals `M⁻¹ · exp(2πi (Θ.num · (Θ.den⁻¹ mod M)) / M)` on
     `gcd(M, R₀) = 1` (and `0` otherwise), with exact Laurent residue
     `((2πi Θ)^m / m!) · (μ(Θ.den) φ(R₀) / (φ(Θ.den) R₀))` at every `s = -m` (`m ∈ ℕ`), so `F` is
     entire iff `¬ Squarefree Θ.den` and factors when `Θ = 0` as
     `(∏_{q ∣ R₀} (1 - q^{-(s + 1)})) ζ(s + 1)`.
3. **Two-Index `GL(3, ℚ)` Cubic Over-Ring Kloosterman Evaluation, `M = N f^2` Bridge, and Bivariate
   Riemann-Zeta-Zero Cancellation (`Claim.cubic_overring_two_index_kloosterman_dichotomy`)**:
   Directly for Deng and Espinosa's two-index cubic over-ring sums `𝒦_{N, f}^c(ξ, η)`
   (`cubicOverringKloosterman`, including non-Gorenstein over-rings `a_R(q) = 1` and singular
   `disc = 0` classes):
   - `cubicOverringKloosterman` is independent of `rep` and vanishes identically for *all*
     `(ξ, η) ∈ ℤ²` whenever some prime `q` satisfies `v_q(N) ≥ 2` and
     `¬ (q^{v_q(N) - 1} ∣ ξ ∧ q^{v_q(N) - 1} ∣ η)`.
   - Whenever `ξ ≠ 0 ∧ η ≠ 0` and `gcd(N f, |c ξ η|) = 1`, `𝒦_{N, f}^c(ξ, η)` vanishes for
     non-squarefree `N` and equals `N f · exp(2πi (Θ.num · (Θ.den⁻¹ mod (N f^2))) / (N f^2))` for
     `Squarefree N` (where `Θ = -(ξ^3 + c η^3) / (ξ η)`), yielding the exact modulus-`M = N f^2`
     bridge `M^{-2} ∑_{N f^2 = M} f · 𝒦_{N, f}^c(ξ, η) = orbitalKloostermanCoeff 3 rep ![ξ, η] c M`
     for all `gcd(M, |c ξ η|) = 1`.
   - On the parabolic dual cubic locus `ξ^3 + c η^3 = 0` (`ξ ≠ 0, η ≠ 0`), the coprime two-index
     Dirichlet series `∑_{gcd(N f, S₀) = 1} 𝒦_{N, f}^c(ξ, η) N^{-(s_N + 2)} f^{-(s_f + 3)}`
     converges absolutely on `{Re(s_N) > 0, Re(s_f) > -1}` to
     `(∏_{q ∣ S₀} (1 - q^{-(s_f + 2)}) / (1 + q^{-(s_N + 1)})) · (ζ(s_N + 1) / ζ(2 s_N + 2)) · ζ(s_f + 2)`,
     exhibiting `1 / ζ(2 s_N + 2)` poles in the separated variable `s_N` that cancel identically
     against the over-ring factor `ζ(s_f + 2)` along Deng–Espinosa's approximate-functional-equation
     diagonal `s_f = 2 s_N` (`M = N f^2`) to leave `(∏_{q ∣ S₀} (1 - q^{-(s_N + 1)})) ζ(s_N + 1)`.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace TruthMines.Results.HigherRankOrbitalKloosterman

open Filter
open scoped BigOperators Classical Topology
open TruthMines.Results.HigherRankBeyondEndoscopy

/-! ### 1. Local DVR Nonzero-Frequency Orbital-Zeta Kloosterman Transforms -/

/-- An additive character `ψ : R → ℂ` on a local ring `(R, 𝔪_R)` is primitive of level `k` if
`ψ` is a homomorphism `(R, +) → (ℂ, *)` trivial on `𝔪_R ^ k` and (when `1 ≤ k`) nontrivial on
`𝔪_R ^ (k - 1)`. -/
def IsLevelPrimitiveAddChar (R : Type*) [CommRing R] [IsLocalRing R]
    (k : ℕ) (ψ : R → ℂ) : Prop :=
  ψ 0 = 1 ∧
    (∀ x y : R, ψ (x + y) = ψ x * ψ y) ∧
    (∀ m ∈ (IsLocalRing.maximalIdeal R) ^ k, ψ m = 1) ∧
    (1 ≤ k → ¬ ∀ m ∈ (IsLocalRing.maximalIdeal R) ^ (k - 1), ψ m = 1)

/-- Normalized level-`k` local orbital-zeta Kloosterman Fourier transform of the reduced
monogenic ideal-zeta coefficient `localReducedIdealCoeff` over a local ring `(R, 𝔪_R)` at
determinant `c ∈ R` and dual trace frequency `ξ : Fin (n - 1) → R`:
`q^{-(n - 1) k} ∑_{α ∈ (R ⧸ 𝔪_R^k)^{n - 1}} C_n(rep_k(α), c; k) · ψ(∑_i rep_k(α_i) ξ_i)`. -/
def localOrbitalKloostermanCoeff (R : Type*) [CommRing R] [IsLocalRing R]
    (n : ℕ) (rep : ∀ k : ℕ, (R ⧸ (IsLocalRing.maximalIdeal R) ^ k) → R)
    (ξ : Fin (n - 1) → R) (c : R) (k : ℕ) (ψ : R → ℂ) : ℂ :=
  (((residueCard R : ℂ) ^ ((n - 1) * k))⁻¹) *
    ∑' α : Fin (n - 1) → (R ⧸ (IsLocalRing.maximalIdeal R) ^ k),
      (localReducedIdealCoeff R n (fun i => rep k (α i)) c k : ℂ) *
        ψ (∑ i : Fin (n - 1), rep k (α i) * ξ i)

/-- Local frequency-content quotient cardinality
`g_R(ξ; k) = |R ⧸ (𝔪_R^k ⊔ (ξ_0, …, ξ_{n - 2}))| = q^{min(min_i v_R(ξ_i), k)}` controlling the
`(ξ, c)`-uniform decay of `localOrbitalKloostermanCoeff`. -/
def localFreqGcdCard (R : Type*) [CommRing R] [IsLocalRing R]
    {n : ℕ} (k : ℕ) (ξ : Fin (n - 1) → R) : ℕ :=
  Nat.card (R ⧸ ((IsLocalRing.maximalIdeal R) ^ k ⊔ Ideal.span (Set.range ξ)))

/-! ### 2. Global Rational Nonzero-Frequency Orbital-Zeta Kloosterman Dirichlet Series -/

/-- Modulus-`M` normalized global orbital-zeta Kloosterman coefficient over `ℚ` at determinant
`c ∈ ℤ` and dual trace frequency `ξ : Fin (n - 1) → ℤ`, formed by Fourier-averaging
`globalReducedIdealCoeff ℚ n` over `α ∈ (ℤ ⧸ M ℤ)^{n - 1}` at index ideal `(M) ◁ 𝓞 ℚ`. -/
def orbitalKloostermanCoeff (n : ℕ) (rep : ∀ M : ℕ, ZMod M → ℤ)
    (ξ : Fin (n - 1) → ℤ) (c : ℤ) (M : ℕ) : ℂ :=
  if M = 0 then 0
  else
    (((M : ℂ) ^ (n - 1))⁻¹) *
      ∑' α : Fin (n - 1) → ZMod M,
        (globalReducedIdealCoeff ℚ n
          (fun i => ((rep M (α i) : ℤ) : NumberField.RingOfIntegers ℚ))
          (c : NumberField.RingOfIntegers ℚ)
          (Ideal.span {(M : NumberField.RingOfIntegers ℚ)}) : ℂ) *
          Complex.exp
            (2 * Real.pi * Complex.I *
              ((∑ i : Fin (n - 1), rep M (α i) * ξ i : ℤ) : ℂ) / (M : ℂ))

/-- Global nonzero-frequency orbital-zeta Kloosterman Dirichlet series
`𝓓_n(s; ξ, c) = ∑_{M ≥ 1} orbitalKloostermanCoeff(n, rep, ξ, c, M) · M^{-s}`. -/
def orbitalKloostermanSeries (n : ℕ) (rep : ∀ M : ℕ, ZMod M → ℤ)
    (ξ : Fin (n - 1) → ℤ) (c : ℤ) (s : ℂ) : ℂ :=
  ∑' M : ℕ,
    if M = 0 then (0 : ℂ) else orbitalKloostermanCoeff n rep ξ c M * (M : ℂ) ^ (-s)

/-- Greatest common divisor `gcd(|ξ_0|, …, |ξ_{n - 2}|, M)` of the dual frequency coordinates with
the modulus `M` (at `M = 0`, the integer content `gcd(|ξ_0|, …, |ξ_{n - 2}|)`). -/
def freqModGcd (n : ℕ) (ξ : Fin (n - 1) → ℤ) (M : ℕ) : ℕ :=
  (List.ofFn (fun i : Fin (n - 1) => (ξ i).natAbs)).foldr Nat.gcd M

/-- A dual frequency vector `ξ : Fin (n - 1) → ℤ` lies on the open rational Veronese normal
curve cone `𝒱_n(ℚ)` if all coordinates of `ξ` are nonzero and all `2 × 2` Hankel–Veronese minors
`ξ_i ξ_{j + 1} - ξ_{i + 1} ξ_j` (`0 ≤ i, j ≤ n - 3`) vanish. -/
def IsVeroneseDualFreq (n : ℕ) (ξ : Fin (n - 1) → ℤ) : Prop :=
  (∀ j : Fin (n - 1), ξ j ≠ 0) ∧
    ∀ (i j : ℕ) (hi : i + 1 < n - 1) (hj : j + 1 < n - 1),
      ξ ⟨i, Nat.lt_of_succ_lt hi⟩ * ξ ⟨j + 1, hj⟩ =
        ξ ⟨i + 1, hi⟩ * ξ ⟨j, Nat.lt_of_succ_lt hj⟩

/-- A nonzero dual frequency vector `ξ : Fin (n - 1) → ℤ` is primitive in `ℤ^{n - 1}` if no
prime divides all of its coordinates. -/
def IsPrimitiveDualFreq (n : ℕ) (ξ : Fin (n - 1) → ℤ) : Prop :=
  (∃ i : Fin (n - 1), ξ i ≠ 0) ∧
    ∀ p : ℕ, p.Prime → ¬ ∀ i : Fin (n - 1), (p : ℤ) ∣ ξ i

/-- Rational Veronese root parameter `λ(ξ) = -ξ_0 / ξ_1 ∈ ℚ` of a dual frequency vector `ξ`
(`n ≥ 3`). -/
def veroneseRoot {n : ℕ} (hn : 3 ≤ n) (ξ : Fin (n - 1) → ℤ) : ℚ :=
  -(ξ ⟨0, by omega⟩ : ℚ) / (ξ ⟨1, by omega⟩ : ℚ)

/-- Rational Veronese Kloosterman phase
`Θ_n(ξ, c) = ((-1)^{n - 2} ξ_{n - 2} / λ(ξ)) · (λ(ξ)^n + (-1)^n c) ∈ ℚ` (`n ≥ 3`). -/
def veronesePhase {n : ℕ} (hn : 3 ≤ n) (ξ : Fin (n - 1) → ℤ) (c : ℤ) : ℚ :=
  let lam := veroneseRoot hn ξ
  (((-1 : ℚ) ^ (n - 2) * (ξ ⟨n - 2, by omega⟩ : ℚ)) / lam) *
    (lam ^ n + (-1 : ℚ) ^ n * (c : ℚ))

namespace Claim

/-- **All-rank local DVR nonzero-frequency orbital-zeta Kloosterman Veronese collapse and explicit
`(ξ, c)`-uniform polynomial-GCD bound**:
Over *every* discrete valuation ring `R` with finite residue field of cardinality
`q = residueCard R` and *every* rank `n ≥ 3`:
1. *(Section invariance)*: For any two mod-`𝔪_R^k` coset section families `rep, rep'` and any
   additive character `ψ` trivial on `𝔪_R^k`, `localOrbitalKloostermanCoeff` is identical for
   `rep` and `rep'`.
2. *(Unit-coordinate Veronese collapse)*: For every valid section family `rep`, whenever `1 ≤ k`,
   `∃ i₀, ξ i₀ ∉ 𝔪_R`, and `ψ` is level-`k` primitive, `localOrbitalKloostermanCoeff R n rep ξ c k ψ`
   vanishes if some coordinate of `ξ` lies in `𝔪_R` or some `2 × 2` Veronese minor fails to lie in
   `𝔪_R ^ k`; otherwise there exist `y, u ∈ R` with `y * ξ_1 + ξ_0 ∈ 𝔪_R ^ k` and
   `u * y - (-1)^{n - 2} * ξ_{n - 2} ∈ 𝔪_R ^ k`, and for every such pair `(y, u)`,
   `localOrbitalKloostermanCoeff R n rep ξ c k ψ = q^{-k} * ψ (u * (y ^ n + (-1) ^ n * c))`.
3. *(Section-uniform off-Veronese finite-exponent vanishing)*: Whenever `ξ ≠ 0` and either some
   `ξ_j = 0` or some `2 × 2` Veronese minor is nonzero in `R`, there exists `K₀ : ℕ` (quantified
   *before* `rep`, `c`, and `ψ`) such that for every valid section family `rep`, every `k > K₀`,
   every `c ∈ R`, and every level-`k` primitive `ψ`,
   `localOrbitalKloostermanCoeff R n rep ξ c k ψ = 0`.
4. *(Explicit `(ξ, c)`-uniform polynomial-GCD bound)*: For *every* valid section family `rep`,
   *every* `ξ : Fin (n - 1) → R`, *every* `c ∈ R`, *every* `k ≥ 1`, and *every* level-`k`
   primitive `ψ`,
   `‖localOrbitalKloostermanCoeff R n rep ξ c k ψ‖ ≤ (localFreqGcdCard R k ξ : ℝ) ^ 10 * ((q : ℝ) ^ k)⁻¹`. -/
def all_rank_local_orbital_kloosterman_veronese_collapse : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Finite (IsLocalRing.ResidueField R)]
    {n : ℕ} (_hn : 3 ≤ n),
    (∀ (rep rep' : ∀ k : ℕ, (R ⧸ (IsLocalRing.maximalIdeal R) ^ k) → R) (k : ℕ),
      (∀ x : R ⧸ (IsLocalRing.maximalIdeal R) ^ k,
        Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R) ^ k) (rep k x) = x) →
      (∀ x : R ⧸ (IsLocalRing.maximalIdeal R) ^ k,
        Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R) ^ k) (rep' k x) = x) →
      ∀ (ξ : Fin (n - 1) → R) (c : R) (ψ : R → ℂ),
        (∀ x y : R, ψ (x + y) = ψ x * ψ y) →
        (∀ m ∈ (IsLocalRing.maximalIdeal R) ^ k, ψ m = 1) →
        localOrbitalKloostermanCoeff R n rep ξ c k ψ =
          localOrbitalKloostermanCoeff R n rep' ξ c k ψ) ∧
    (∀ (ξ : Fin (n - 1) → R),
      (∃ i₀ : Fin (n - 1), ξ i₀ ≠ 0) →
      ((∃ j : Fin (n - 1), ξ j = 0) ∨
        (∃ (i j : ℕ) (hi : i + 1 < n - 1) (hj : j + 1 < n - 1),
          ξ ⟨i, Nat.lt_of_succ_lt hi⟩ * ξ ⟨j + 1, hj⟩ ≠
            ξ ⟨i + 1, hi⟩ * ξ ⟨j, Nat.lt_of_succ_lt hj⟩)) →
      ∃ K₀ : ℕ,
        ∀ (rep : ∀ k : ℕ, (R ⧸ (IsLocalRing.maximalIdeal R) ^ k) → R),
          (∀ (k : ℕ) (x : R ⧸ (IsLocalRing.maximalIdeal R) ^ k),
            Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R) ^ k) (rep k x) = x) →
          ∀ (k : ℕ), K₀ < k → ∀ (c : R) (ψ : R → ℂ),
            IsLevelPrimitiveAddChar R k ψ →
            localOrbitalKloostermanCoeff R n rep ξ c k ψ = 0) ∧
    ∀ (rep : ∀ k : ℕ, (R ⧸ (IsLocalRing.maximalIdeal R) ^ k) → R),
      (∀ (k : ℕ) (x : R ⧸ (IsLocalRing.maximalIdeal R) ^ k),
        Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R) ^ k) (rep k x) = x) →
      (∀ (ξ : Fin (n - 1) → R) (c : R) (k : ℕ) (ψ : R → ℂ),
        1 ≤ k →
        (∃ i₀ : Fin (n - 1), ξ i₀ ∉ IsLocalRing.maximalIdeal R) →
        IsLevelPrimitiveAddChar R k ψ →
        if (∃ j : Fin (n - 1), ξ j ∈ IsLocalRing.maximalIdeal R) ∨
            (∃ (i j : ℕ) (hi : i + 1 < n - 1) (hj : j + 1 < n - 1),
              ξ ⟨i, Nat.lt_of_succ_lt hi⟩ * ξ ⟨j + 1, hj⟩ -
                ξ ⟨i + 1, hi⟩ * ξ ⟨j, Nat.lt_of_succ_lt hj⟩ ∉
                  (IsLocalRing.maximalIdeal R) ^ k)
        then localOrbitalKloostermanCoeff R n rep ξ c k ψ = 0
        else
          (∃ y u : R,
            y * ξ ⟨1, by omega⟩ + ξ ⟨0, by omega⟩ ∈ (IsLocalRing.maximalIdeal R) ^ k ∧
            u * y - (-1 : R) ^ (n - 2) * ξ ⟨n - 2, by omega⟩ ∈
              (IsLocalRing.maximalIdeal R) ^ k) ∧
          ∀ y u : R,
            y * ξ ⟨1, by omega⟩ + ξ ⟨0, by omega⟩ ∈ (IsLocalRing.maximalIdeal R) ^ k →
            u * y - (-1 : R) ^ (n - 2) * ξ ⟨n - 2, by omega⟩ ∈
              (IsLocalRing.maximalIdeal R) ^ k →
            localOrbitalKloostermanCoeff R n rep ξ c k ψ =
              (((residueCard R : ℂ) ^ k)⁻¹) * ψ (u * (y ^ n + (-1 : R) ^ n * c))) ∧
      (∀ (ξ : Fin (n - 1) → R) (c : R) (k : ℕ) (ψ : R → ℂ),
        1 ≤ k →
        IsLevelPrimitiveAddChar R k ψ →
        ‖localOrbitalKloostermanCoeff R n rep ξ c k ψ‖ ≤
          ((localFreqGcdCard R k ξ : ℝ) ^ 10) * (((residueCard R : ℝ) ^ k)⁻¹))

/-- **Higher-rank global orbital-zeta Kloosterman continuation, imprimitive Veronese bad-prime
stabilization, and Möbius–Ramanujan pole dichotomy**:
For *every* rank `n ≥ 3`, *every* nonzero determinant `c ∈ ℤ`, *every* nonzero dual frequency
`ξ : Fin (n - 1) → ℤ`, and *every* valid family of mod-`M` coset sections `rep`:
1. `orbitalKloostermanCoeff` is invariant under changing `rep`, satisfies the explicit
   `(ξ, c)`-uniform bound `‖orbitalKloostermanCoeff n rep ξ c M‖ ≤ (freqModGcd n ξ M : ℝ)^10 / M`
   for every `M ≥ 1`, and `orbitalKloostermanSeries` converges absolutely (`Summable`) on
   `{s ∈ ℂ | 0 < s.re}`.
2. *(Imprimitive & primitive Veronese prime-power CRT stabilization)*: Whenever
   `IsVeroneseDualFreq n ξ`, let `Θ = veronesePhase hn ξ c`. For every prime `q`:
   - if `q ∣ Θ.den`, there exists `K_q : ℕ` such that for all `k > K_q` and all `α ∈ ℤ` with
     `¬ (q : ℤ) ∣ α`, `orbitalKloostermanCoeff n rep (fun i => α * ξ i) c (q ^ k) = 0`;
   - if `¬ (q ∣ Θ.den)`, there exist `K_q C_q : ℕ` and a periodic weight
     `W_q : ZMod (q ^ C_q) → ℂ` such that for all `k > K_q` and all `α ∈ ℤ` with `¬ (q : ℤ) ∣ α`,
     `orbitalKloostermanCoeff n rep (fun i => α * ξ i) c (q ^ k) = (q ^ k : ℂ)⁻¹ * W_q (α : ZMod (q ^ C_q)) * exp(2πi * (α * Θ.num * (Θ.den⁻¹ mod q^k)) / q^k)`.
3. There exists a global function `F : ℂ → ℂ` agreeing with `orbitalKloostermanSeries n rep ξ c`
   on `{s ∈ ℂ | 0 < s.re}` such that `MeromorphicOn F Set.univ`,
   `AnalyticOnNhd ℂ F {s : ℂ | ∀ m : ℕ, s ≠ -(m : ℂ)}` (zero poles on `{0 < s.re}` and zero
   non-real poles on `{s.re = 0}` or `{s.re = -1}`), and `F` has at most a simple pole at
   `-(m : ℂ)` for each `m : ℕ`:
   - *(Off-Veronese entire finite Dirichlet polynomial)*: If `¬ IsVeroneseDualFreq n ξ`, then
     `orbitalKloostermanCoeff n rep ξ c M = 0` for all `M > M₀` and `AnalyticOnNhd ℂ F Set.univ`.
   - *(Primitive Veronese exact evaluation, all-pole Möbius–Ramanujan residues, and `Θ = 0`
     Riemann-zeta factorization)*: If `IsVeroneseDualFreq n ξ ∧ IsPrimitiveDualFreq n ξ`, let
     `lam = veroneseRoot hn ξ`, `Θ = veronesePhase hn ξ c`, and `R₀ = lam.num.natAbs * lam.den`.
     Then `orbitalKloostermanCoeff n rep ξ c M` vanishes when `Nat.gcd M R₀ ≠ 1` and equals
     `M⁻¹ * exp(2πi * (Θ.num * (Θ.den⁻¹ mod M)) / M)` when `Nat.gcd M R₀ = 1`; for every `m : ℕ`,
     `lim_{s → -m, s ≠ -m} (s + m) F(s) = ((2πi Θ)^m / m!) * (μ(Θ.den) φ(R₀) / (φ(Θ.den) R₀))`;
     `AnalyticAt ℂ F 0 ↔ ¬ Squarefree Θ.den`; `meromorphicOrderAt F 0 = (-1 : ℤ) ↔ Squarefree Θ.den`;
     `¬ Squarefree Θ.den → AnalyticOnNhd ℂ F Set.univ`; and when `Θ = 0`,
     `AnalyticOnNhd ℂ F ({0}ᶜ)` with
     `F s = (∏ q ∈ R₀.primeFactors, (1 - q^{-(s + 1)})) * riemannZeta (s + 1)` on `{0 < s.re}`. -/
def higher_rank_global_orbital_kloosterman_dichotomy : Prop :=
  ∀ {n : ℕ} (hn : 3 ≤ n) {c : ℤ}, c ≠ 0 →
    ∀ (ξ : Fin (n - 1) → ℤ), (∃ i₀ : Fin (n - 1), ξ i₀ ≠ 0) →
      ∀ (rep : ∀ M : ℕ, ZMod M → ℤ),
        (∀ (M : ℕ), 1 ≤ M → ∀ x : ZMod M, ((rep M x : ℤ) : ZMod M) = x) →
        (∀ (rep' : ∀ M : ℕ, ZMod M → ℤ),
          (∀ (M : ℕ), 1 ≤ M → ∀ x : ZMod M, ((rep' M x : ℤ) : ZMod M) = x) →
          ∀ M : ℕ, orbitalKloostermanCoeff n rep ξ c M = orbitalKloostermanCoeff n rep' ξ c M) ∧
        (∀ M : ℕ, 1 ≤ M →
          ‖orbitalKloostermanCoeff n rep ξ c M‖ ≤
            ((freqModGcd n ξ M : ℝ) ^ 10) / (M : ℝ)) ∧
        (∀ s : ℂ, 0 < s.re →
          Summable (fun M : ℕ =>
            if M = 0 then (0 : ℂ) else orbitalKloostermanCoeff n rep ξ c M * (M : ℂ) ^ (-s))) ∧
        (IsVeroneseDualFreq n ξ →
          let Θ := veronesePhase hn ξ c
          ∀ q : ℕ, q.Prime →
            (q ∣ Θ.den →
              ∃ K_q : ℕ, ∀ (k : ℕ), K_q < k → ∀ (α : ℤ), ¬ (q : ℤ) ∣ α →
                orbitalKloostermanCoeff n rep (fun i => α * ξ i) c (q ^ k) = 0) ∧
            (¬ (q ∣ Θ.den) →
              ∃ (K_q C_q : ℕ) (W_q : ZMod (q ^ C_q) → ℂ),
                ∀ (k : ℕ), K_q < k → ∀ (α : ℤ), ¬ (q : ℤ) ∣ α →
                  orbitalKloostermanCoeff n rep (fun i => α * ξ i) c (q ^ k) =
                    (((q ^ k : ℕ) : ℂ)⁻¹) *
                      W_q (α : ZMod (q ^ C_q)) *
                      Complex.exp
                        (2 * Real.pi * Complex.I *
                          (((α * Θ.num * (((Θ.den : ZMod (q ^ k))⁻¹.val : ℕ) : ℤ) : ℤ) : ℂ) /
                            ((q ^ k : ℕ) : ℂ))))) ∧
        ∃ F : ℂ → ℂ,
          (∀ s : ℂ, 0 < s.re → F s = orbitalKloostermanSeries n rep ξ c s) ∧
          MeromorphicOn F Set.univ ∧
          AnalyticOnNhd ℂ F {s : ℂ | ∀ m : ℕ, s ≠ -(m : ℂ)} ∧
          (∀ m : ℕ, ∃ R_m : ℂ,
            Tendsto (fun s : ℂ => (s + (m : ℂ)) * F s)
              (nhdsWithin (-(m : ℂ)) ({-(m : ℂ)}ᶜ)) (nhds R_m)) ∧
          (¬ IsVeroneseDualFreq n ξ →
            (∃ M₀ : ℕ, ∀ M : ℕ, M₀ < M → orbitalKloostermanCoeff n rep ξ c M = 0) ∧
              AnalyticOnNhd ℂ F Set.univ) ∧
          (IsVeroneseDualFreq n ξ ∧ IsPrimitiveDualFreq n ξ →
            let lam := veroneseRoot hn ξ
            let Θ := veronesePhase hn ξ c
            let R₀ := lam.num.natAbs * lam.den
            (∀ M : ℕ, 1 ≤ M →
              orbitalKloostermanCoeff n rep ξ c M =
                if Nat.gcd M R₀ ≠ 1 then 0
                else
                  ((M : ℂ)⁻¹) *
                    Complex.exp
                      (2 * Real.pi * Complex.I *
                        (((Θ.num * (((Θ.den : ZMod M)⁻¹.val : ℕ) : ℤ) : ℤ) : ℂ) / (M : ℂ)))) ∧
            (∀ m : ℕ,
              Tendsto (fun s : ℂ => (s + (m : ℂ)) * F s)
                (nhdsWithin (-(m : ℂ)) ({-(m : ℂ)}ᶜ))
                (nhds
                  (((2 * Real.pi * Complex.I * (Θ : ℂ)) ^ m / (Nat.factorial m : ℂ)) *
                    (((ArithmeticFunction.moebius Θ.den : ℤ) : ℂ) * (Nat.totient R₀ : ℂ) /
                      ((Nat.totient Θ.den : ℂ) * (R₀ : ℂ)))))) ∧
            (AnalyticAt ℂ F 0 ↔ ¬ Squarefree Θ.den) ∧
            (meromorphicOrderAt F 0 = (-1 : ℤ) ↔ Squarefree Θ.den) ∧
            (¬ Squarefree Θ.den → AnalyticOnNhd ℂ F Set.univ) ∧
            (Θ = 0 →
              AnalyticOnNhd ℂ F ({0}ᶜ) ∧
                ∀ s : ℂ, 0 < s.re →
                  F s =
                    (∏ q ∈ R₀.primeFactors, (1 - (q : ℂ) ^ (-(s + 1)))) *
                      riemannZeta (s + 1)))

/-- **Two-index `GL(3, ℚ)` cubic over-ring Kloosterman evaluation, `M = N f^2` bridge, and
bivariate Riemann-zeta-zero cancellation (`arXiv:2603.21506v2`, §7.2 eqs. (9)–(12) & §8)**:
For *every* nonzero determinant `c ∈ ℤ`, *every* dual frequency pair `(ξ, η) ∈ ℤ²`, and *every*
valid family of mod-`M` coset sections `rep`:
1. *(Section invariance across regular and singular `disc = 0` classes)*:
   `cubicOverringKloosterman rep ξ η c N f` is invariant under changing `rep` for all `N, f : ℕ`.
2. *(Universal high-`N`-power vanishing across all `(ξ, η) ∈ ℤ²`)*:
   Whenever `1 ≤ N`, `1 ≤ f`, and some prime `q` satisfies `2 ≤ N.factorization q` with
   `¬ (((q ^ (N.factorization q - 1) : ℕ) : ℤ) ∣ ξ ∧ ((q ^ (N.factorization q - 1) : ℕ) : ℤ) ∣ η)`,
   `cubicOverringKloosterman rep ξ η c N f = 0`.
3. *(Exact two-index formula including non-Gorenstein over-rings, `M = N f^2` bridge to
   `orbitalKloostermanCoeff 3`, and bivariate `(s_N, s_f)` zeta-zero cancellation)*:
   Whenever `ξ ≠ 0 ∧ η ≠ 0`, let `Θ = veronesePhase (by decide : 3 ≤ 3) (cubicDualVec ξ η) c`
   (`= -(ξ^3 + c η^3) / (ξ η)`) and `S₀ = (c * ξ * η).natAbs`:
   - For all `1 ≤ N` and `1 ≤ f` with `Nat.gcd (N * f) S₀ = 1`,
     `cubicOverringKloosterman rep ξ η c N f` vanishes when `¬ Squarefree N` and equals
     `(N * f : ℂ) * exp(2πi * (Θ.num * (Θ.den⁻¹ mod (N * f^2))) / (N * f^2))` when `Squarefree N`.
   - For every `1 ≤ M` with `Nat.gcd M S₀ = 1`, regrouping along `N * f^2 = M` (`arXiv:2603.21506v2`,
     Definition 15 and equation (12)) gives
     `((M : ℂ)^2)⁻¹ * ∑_{(N, f) : N * f^2 = M} f * cubicOverringKloosterman rep ξ η c N f = orbitalKloostermanCoeff 3 rep (cubicDualVec ξ η) c M`.
   - Whenever `ξ ^ 3 + c * η ^ 3 = 0`, for all `s_N s_f : ℂ` with `0 < s_N.re ∧ -1 < s_f.re`, the
     joint two-index Dirichlet series over `{(N, f) : 1 ≤ N ∧ 1 ≤ f ∧ gcd(N f, S₀) = 1}` is
     `Summable` on `ℕ × ℕ` and equals
     `(∏ q ∈ S₀.primeFactors, (1 - q^{-(s_f + 2)}) / (1 + q^{-(s_N + 1)})) * (riemannZeta (s_N + 1) / riemannZeta (2 * s_N + 2)) * riemannZeta (s_f + 2)`,
     whose `1 / riemannZeta (2 * s_N + 2)` denominator cancels identically along the AFE diagonal
     `s_f = 2 * s_N` (`0 < s_N.re`) to yield
     `(∏ q ∈ S₀.primeFactors, (1 - q^{-(s_N + 1)})) * riemannZeta (s_N + 1)`. -/
def cubic_overring_two_index_kloosterman_dichotomy : Prop :=
  ∀ {c : ℤ}, c ≠ 0 →
    ∀ (ξ η : ℤ) (rep : ∀ M : ℕ, ZMod M → ℤ),
      (∀ (M : ℕ), 1 ≤ M → ∀ x : ZMod M, ((rep M x : ℤ) : ZMod M) = x) →
      (∀ (rep' : ∀ M : ℕ, ZMod M → ℤ),
        (∀ (M : ℕ), 1 ≤ M → ∀ x : ZMod M, ((rep' M x : ℤ) : ZMod M) = x) →
        ∀ N f : ℕ,
          cubicOverringKloosterman rep ξ η c N f = cubicOverringKloosterman rep' ξ η c N f) ∧
      (∀ (N f q : ℕ),
        1 ≤ N → 1 ≤ f → q.Prime → 2 ≤ N.factorization q →
        ¬ ((((q ^ (N.factorization q - 1) : ℕ) : ℤ) ∣ ξ) ∧
            (((q ^ (N.factorization q - 1) : ℕ) : ℤ) ∣ η)) →
        cubicOverringKloosterman rep ξ η c N f = 0) ∧
      (ξ ≠ 0 ∧ η ≠ 0 →
        let Θ := veronesePhase (by decide : 3 ≤ 3) (cubicDualVec ξ η) c
        let S₀ := (c * ξ * η).natAbs
        (∀ (N f : ℕ), 1 ≤ N → 1 ≤ f → Nat.gcd (N * f) S₀ = 1 →
          cubicOverringKloosterman rep ξ η c N f =
            if Squarefree N then
              (((N * f : ℕ) : ℂ)) *
                Complex.exp
                  (2 * Real.pi * Complex.I *
                    (((Θ.num * (((Θ.den : ZMod (N * f ^ 2))⁻¹.val : ℕ) : ℤ) : ℤ) : ℂ) /
                      (((N * f ^ 2 : ℕ) : ℂ))))
            else 0) ∧
        (∀ (M : ℕ), 1 ≤ M → Nat.gcd M S₀ = 1 →
          ((((M : ℂ) ^ 2)⁻¹) *
            ∑ p ∈ (Nat.divisors M ×ˢ Nat.divisors M).filter (fun p => p.1 * p.2 ^ 2 = M),
              (p.2 : ℂ) * cubicOverringKloosterman rep ξ η c p.1 p.2) =
            orbitalKloostermanCoeff 3 rep (cubicDualVec ξ η) c M) ∧
        (ξ ^ 3 + c * η ^ 3 = 0 →
          (∀ (s_N s_f : ℂ), 0 < s_N.re → -1 < s_f.re →
            let term : ℕ × ℕ → ℂ := fun p =>
              if 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ Nat.gcd (p.1 * p.2) S₀ = 1 then
                cubicOverringKloosterman rep ξ η c p.1 p.2 *
                  (p.1 : ℂ) ^ (-(s_N + 2)) * (p.2 : ℂ) ^ (-(s_f + 3))
              else 0
            Summable term ∧
              (∑' p : ℕ × ℕ, term p) =
                (∏ q ∈ S₀.primeFactors,
                  ((1 - (q : ℂ) ^ (-(s_f + 2))) / (1 + (q : ℂ) ^ (-(s_N + 1))))) *
                  (riemannZeta (s_N + 1) / riemannZeta (2 * s_N + 2)) *
                  riemannZeta (s_f + 2)) ∧
          (∀ s_N : ℂ, 0 < s_N.re →
            (∑' p : ℕ × ℕ,
              if 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ Nat.gcd (p.1 * p.2) S₀ = 1 then
                cubicOverringKloosterman rep ξ η c p.1 p.2 *
                  (p.1 : ℂ) ^ (-(s_N + 2)) * (p.2 : ℂ) ^ (-(2 * s_N + 3))
              else (0 : ℂ)) =
              (∏ q ∈ S₀.primeFactors, (1 - (q : ℂ) ^ (-(s_N + 1)))) *
                riemannZeta (s_N + 1))))

end Claim

end TruthMines.Results.HigherRankOrbitalKloosterman
