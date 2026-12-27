/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.RingTheory.AdjoinRoot

/-!
# Negative Resolution and Dynkin 2-Vertex Kloosterman Inversion of Arthur's Dual Characteristic-Polynomial Stratification

In *A stratification related to characteristic polynomials* (*Adv. Math.* **327** (2018), 425–469,
§§4–6, pp. 40–64), James Arthur formulates a candidate dual stratification of the Poisson
frequency lattice $\Xi(N - 1, \mathbb{Z}) = \mathbb{Z}^{N - 1}$ on the Steinberg–Hitchin
characteristic-polynomial base of $\mathrm{GL}_N$ ($N \ge 2$) intended to mirror the
Moeglin–Waldspurger discrete Speh decomposition $I_{\mathrm{disc}}(f) = \sum_{a \mid N}
I_{\mathrm{disc}}^0(a - 1, f)$:
* **Construction 5.1** (`(5.1)–(5.2)`): For each composite factorization $N = a \cdot b_0$
  ($a, b_0 \ge 2$), starting from the weighted Dynkin diagram
  $0^{a - 1} - 2 - 0^{a - 1} - \cdots - 2 - 0^{a - 1}$ of the partition $(b_0^a)$, Arthur sets
  every Dynkin `2`-vertex coordinate $\xi_{s a}$ ($1 \le s \le b_0 - 1$) to $0$ and embeds
  $\eta \in \Xi^0(a - 1, \mathbb{Z})$ diagonally across all $b_0$ blocks of `0`-vertices:
  $\Xi^0(a - 1, N - 1, \mathbb{Z}) = \{(\eta, 0, \eta, 0, \dots, 0, \eta)\}$
  (at $N = 4, a = b_0 = 2$: $\Xi^0(1, 3, \mathbb{Z}) = \{(\eta_1, 0, \eta_1) : \eta_1 \neq 0\}$).
* **Hypothesis 5.3**: Posits isotropic dual rescaling $p^{k / N} \xi_j$ across all coordinates
  $1 \le j \le N - 1$ in the Poisson expansion of the regular elliptic trace term.
* **Question 5.2**: Asks whether the dual Poisson sum over $\Xi^0(a - 1, N - 1, \mathbb{Z})$
  asymptotically matches the intermediate discrete Speh spectral stratum $I_{\mathrm{disc}}^0(a - 1, f)$.

Prior Beyond Endoscopy Poisson-summation papers treated only prime ranks $N = 2$ (Altuğ 2015) and
$N = 3$ (Deng–Espinosa, `arXiv:2603.21506v2`, August 2026), where no proper divisor $1 < a < N$
exists and Construction 5.1 is vacuous. Here we resolve Construction 5.1, Hypothesis 5.3, and
Question 5.2 across composite ranks $N = a \cdot b_0 \ge 4$:
1. **Universal Square-Root Modulus Divisibility Obstruction (`Claim.all_composite_arthur_stratum_sqrt_divisibility`)**:
   Across all composite factorizations $N = a \cdot b_0$ ($a, b_0 \ge 2$), all moduli $M \ge 1$,
   and all determinants $c \in \mathbb{Z}$ (including dyadic and ramified divisors), the finite-ring
   Fourier transform $\widehat{C}_{N, M}(\xi; c)$ of Yun's reduced monogenic orbital zeta
   coefficients vanishes identically on Arthur's stratum $\Xi^0(a - 1, N - 1, \mathbb{Z})$ unless
   $q^{\lceil r / 2 \rceil} \mid \gcd(\eta)$ for every prime power $q^r \mid M$ (killing every
   non-zero-mode squarefree modulus), and at the $\mathrm{GL}_4$ half-exponent boundary
   $M = q^{2 k_0}$ reduces to the non-oscillatory indicator $q^{5 k_0} \mathbf{1}_{q^{k_0} \mid (c - 1)}$.
2. **Exact Dynkin `2`-Vertex Kloosterman Inversion (`Claim.all_composite_dynkin_two_kloosterman_inversion`)**:
   At degree-$a$ prime-power moduli $M = q^a$ ($q \nmid c$, including $q = 2$), the missing
   $\mathrm{GL}_2$ Kloosterman oscillations live strictly outside Arthur's plane, on the
   complementary Dynkin `2`-vertex subspace (`dynkinTwoEmbed`, where Construction 5.1 placed `0`).
3. **Totally-Complex Elliptic Isolation & Cohomological Speh Positivity (`Claim.gl4_totally_complex_elliptic_irreducibility_and_speh_positivity`)**:
   On compact subsets of the open totally-complex regular elliptic chamber $U_{0, 2} \subset \mathbb{R}^3$,
   every rescaled integer quartic $P_{b, p}(X)$ for sufficiently large prime $p$ is $\mathbb{Q}$-irreducible
   with $\Delta(P_{b, p}) > 0$ (so $I_{\mathrm{ell, reg}} = \overline{I}_{\mathrm{ell, reg}}$ requires
   no lattice completion), while the Weyl-normalized character of $\operatorname{Speh}(D_\kappa, 2)$
   has weight-independent strictly positive diagonal limit $+8 \sin^2 \theta > 0$.
4. **Anisotropic Poisson Scaling & Sub-Speh Decay (`Claim.gl4_arthur_stratum_sub_speh_decay`)**:
   Both primary and dual halves of the Gorenstein approximate functional equation on $U_{0, 2}$
   expand unconditionally via anisotropic rescaling $(p^{1/4}\xi_1/M, p^{2/4}\xi_2/M, p^{3/4}\xi_3/M)$
   (refuting Hypothesis 5.3) and satisfy $O_\varepsilon(p^{3/8 + \varepsilon}) = o(p^{1/2})$ on
   $\Xi^0(1, 3, \mathbb{Z})$ as $p \to \infty$, strictly below the $\asymp p^{1/2}$ $\mathrm{GL}_2$-Speh
   discrete spectrum (answering Question 5.2 in the negative for Construction 5.1).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.ArthurStratificationInversion

open MeasureTheory Polynomial
open scoped BigOperators Classical Polynomial ArithmeticFunction.Moebius

noncomputable section

/-! ### 1. Monogenic Orbital Zeta Coefficients and Finite-Ring Fourier Transforms over `ℤ` -/

/-- Monic degree-`N` Steinberg–Hitchin characteristic polynomial
`P_{b,c}(X) = X^N + ∑_{i < N-1} (-1)^{i+1} b_i X^{N-1-i} + (-1)^N c`. -/
def steinbergCharPoly {R : Type*} [CommRing R] (N : ℕ) (b : Fin (N - 1) → R) (c : R) : R[X] :=
  X ^ N +
    (∑ i : Fin (N - 1),
      C ((-1 : R) ^ ((i : ℕ) + 1) * b i) * X ^ (N - 1 - (i : ℕ))) +
    C ((-1 : R) ^ N * c)

/-- The monogenic `R`-order `R[X] ⧸ (P_{b,c}(X))`. -/
abbrev MonogenicOrder (R : Type*) [CommRing R] (N : ℕ) (b : Fin (N - 1) → R) (c : R) : Type _ :=
  AdjoinRoot (steinbergCharPoly N b c)

/-- Count `N_N(b, c; M)` of ideals `I ◁ ℤ[X] ⧸ (P_{b,c}(X))` of finite quotient cardinality `M`. -/
def intIdealCount (N : ℕ) (b : Fin (N - 1) → ℤ) (c : ℤ) (M : ℕ) : ℕ :=
  Nat.card {I : Ideal (MonogenicOrder ℤ N b c) //
    Nat.card (MonogenicOrder ℤ N b c ⧸ I) = M}

/-- Reduced monogenic orbital zeta coefficient
`C_N(b, c; M) = [M^{-s}](Z_{R_{b,c}}(s) / ζ_ℚ(s)) = ∑_{d ∣ M} μ(M / d) N_N(b, c; d)`. -/
def intReducedIdealCoeff (N : ℕ) (b : Fin (N - 1) → ℤ) (c : ℤ) (M : ℕ) : ℤ :=
  ∑ d ∈ M.divisors, μ (M / d) * (intIdealCount N b c d : ℤ)

/-- Standard additive character `e_M(z) = exp(2πi z / M)` modulo `M`. -/
def addCharMod (M : ℕ) (z : ℤ) : ℂ :=
  Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * (z : ℂ)) / (M : ℂ))

/-- Canonical integer lift `Fin (N - 1) → ℤ` of a residue tuple in `Fin (N - 1) → ZMod M`. -/
def zmodLiftVec (N M : ℕ) (β : Fin (N - 1) → ZMod M) : Fin (N - 1) → ℤ :=
  fun i => ((β i).val : ℤ)

/-- Finite-ring Fourier transform modulo `M` under Arthur's `e(-x · ξ)` sign convention:
`Ĉ_{N, M}(ξ; c) = ∑_{β ∈ (ℤ/Mℤ)^{N-1}} C_N(β, c; M) e_M(-β · ξ)`. -/
def monogenicFourierCoeff (N M : ℕ) [NeZero M] (c : ℤ) (ξ : Fin (N - 1) → ℤ) : ℂ :=
  ∑ β : Fin (N - 1) → ZMod M,
    (intReducedIdealCoeff N (zmodLiftVec N M β) c M : ℂ) *
      addCharMod M (-(∑ i : Fin (N - 1), ((β i).val : ℤ) * ξ i))

/-- Classical `GL_2` Kloosterman sum `S(m, n; q) = ∑_{u ∈ (ℤ/qℤ)ˣ} e_q(u m + u⁻¹ n)`. -/
def kloostermanSum (q : ℕ) [NeZero q] (m n : ℤ) : ℂ :=
  ∑ u : (ZMod q)ˣ,
    addCharMod q
      ((((u : ZMod q).val : ℤ) * m) + (((((u⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℤ) * n)))

/-- Canonical modular inverse representative in `{0, …, q - 1}` via `ZMod.inv`. -/
def modInvRep (q : ℕ) (x : ℤ) : ℤ :=
  ((ZMod.inv q (x : ZMod q)).val : ℤ)

/-! ### 2. Arthur's Construction 5.1 Dual Stratum vs. Complementary Dynkin `2`-Vertex Subspace -/

/-- Arthur's Construction 5.1 diagonal embedding `(η, 0, η, 0, …, 0, η) ∈ ℤ^{a·b₀ - 1}`,
placing `0` at every Dynkin `2`-vertex `j = s · a` (`1 ≤ s ≤ b₀ - 1`) and repeating `η` on each
of the `b₀` blocks of `a - 1` Dynkin `0`-vertices. -/
def arthurDualEmbed (a b0 : ℕ) (η : Fin (a - 1) → ℤ) : Fin (a * b0 - 1) → ℤ :=
  fun i =>
    if (i.1 + 1) % a = 0 then 0
    else if hlt : (i.1 + 1) % a - 1 < a - 1 then η ⟨(i.1 + 1) % a - 1, hlt⟩
    else 0

/-- Complementary Dynkin `2`-vertex embedding `Fin (b₀ - 1) → ℤ ↪ ℤ^{a·b₀ - 1}`, supported
exclusively on the `b₀ - 1` coordinates `j = s · a` (`1 ≤ s ≤ b₀ - 1`) where Construction 5.1
places `0`. -/
def dynkinTwoEmbed (a b0 : ℕ) (ζ : Fin (b0 - 1) → ℤ) : Fin (a * b0 - 1) → ℤ :=
  fun i =>
    if (i.1 + 1) % a = 0 then
      if hlt : (i.1 + 1) / a - 1 < b0 - 1 then ζ ⟨(i.1 + 1) / a - 1, hlt⟩
      else 0
    else 0

/-! ### 3. Archimedean Totally-Complex Elliptic Chamber, Speh Character, and Anisotropic AFE Sums -/

/-- Discriminant of the monic real quartic `X^4 - y₀ X^3 + y₁ X^2 - y₂ X + c`. -/
def quarticDiscReal (y : Fin 3 → ℝ) (c : ℝ) : ℝ :=
  let b := -y 0
  let m := y 1
  let d := -y 2
  256 * c ^ 3 - 192 * b * d * c ^ 2 - 128 * m ^ 2 * c ^ 2 + 144 * m * d ^ 2 * c
    - 27 * d ^ 4 + 144 * b ^ 2 * m * c ^ 2 - 6 * b ^ 2 * d ^ 2 * c - 80 * b * m ^ 2 * d * c
    + 18 * b * m * d ^ 3 + 16 * m ^ 4 * c - 4 * m ^ 3 * d ^ 2 - 27 * b ^ 4 * c ^ 2
    + 18 * b ^ 3 * m * d * c - 4 * b ^ 3 * d ^ 3 - 4 * b ^ 2 * m ^ 3 * c + b ^ 2 * m ^ 2 * d ^ 2

/-- Vieta coefficient map sending two upper-half-plane roots `(z₁, z₂)` to the trace tuple
`(y₀, y₁, y₂)` of `(X - z₁)(X - z̄₁)(X - z₂)(X - z̄₂)`. -/
def totallyComplexQuarticVieta (z₁ z₂ : ℂ) : Fin 3 → ℝ :=
  ![2 * (z₁.re + z₂.re),
    Complex.normSq z₁ + Complex.normSq z₂ + 4 * z₁.re * z₂.re,
    2 * (z₁.re * Complex.normSq z₂ + z₂.re * Complex.normSq z₁)]

/-- The open totally-complex regular elliptic chamber `U_{0, 2} ⊂ ℝ³` at unit determinant:
monic real quartics of determinant `+1` with two distinct conjugate pairs of non-real roots. -/
def totallyComplexQuarticChamber : Set (Fin 3 → ℝ) :=
  {y : Fin 3 → ℝ | ∃ z₁ z₂ : ℂ,
    0 < z₁.im ∧ 0 < z₂.im ∧ z₁ ≠ z₂ ∧
      Complex.normSq z₁ * Complex.normSq z₂ = 1 ∧
      y = totallyComplexQuarticVieta z₁ z₂}

/-- Weyl-normalized Harish-Chandra character `|Δ_{GL_4}(z₁, z₂)|^{1/2} Θ_{Speh(D_κ, 2)}(z₁, z₂)`
of the cohomological residual Speh representation `Speh(D_κ, 2)` on the elliptic Cartan
`T_{0, 2}(ℝ) = ℂˣ × ℂˣ` (`z_j = r_j e^{i θ_j}`, `r_j > 0`, `θ_j ∈ (0, π)`). -/
def spehNormalizedChar4 (κ : ℕ) (r₁ θ₁ r₂ θ₂ : ℝ) : ℝ :=
  4 * (((r₁ / r₂ + r₂ / r₁) * Real.sin (((κ : ℝ) - 1) * θ₁) * Real.sin (((κ : ℝ) - 1) * θ₂))
    - (Real.sin ((κ : ℝ) * θ₁) * Real.sin (((κ : ℝ) - 2) * θ₂))
    - (Real.sin ((κ : ℝ) * θ₂) * Real.sin (((κ : ℝ) - 2) * θ₁)))

/-- Anisotropic `Z_+`-rescaled Steinberg–Hitchin coordinates `(b₁ P^{-1/4}, b₂ P^{-2/4}, b₃ P^{-3/4})`. -/
def rescaledQuarticCoord (P : ℝ) (b : Fin 3 → ℤ) : Fin 3 → ℝ :=
  ![(b 0 : ℝ) / Real.rpow P ((1 : ℝ) / 4),
    (b 1 : ℝ) / Real.rpow P ((2 : ℝ) / 4),
    (b 2 : ℝ) / Real.rpow P ((3 : ℝ) / 4)]

/-- Smooth rapid-decay Lavrik approximate-functional-equation cutoff weight on `(0, ∞)` allowing
the mild logarithmic singularity `O(1 + |log x|)` at `x → 0⁺` of the dual `s = 0` Gorenstein kernel. -/
def IsAdmissibleLavrikWeight (W : ℝ → ℂ) : Prop :=
  ContDiffOn ℝ ⊤ W (Set.Ioi (0 : ℝ)) ∧
    ∀ (m A : ℕ), ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x →
      ‖iteratedDerivWithin m W (Set.Ioi (0 : ℝ)) x‖ ≤
        C * (x⁻¹ ^ m) * (1 + |Real.log x|) * ((1 + x)⁻¹ ^ A)

/-- Primary (`s = 1`, weight `M⁻¹`) physical-side summand of the Gorenstein AFE on `GL_4` at modulus `M`. -/
def afeLatticeSummandPrimary (Ψ : (Fin 3 → ℝ) → ℂ) (W : ℝ → ℂ) (p : ℕ) (M : ℕ+)
    (b : Fin 3 → ℤ) : ℂ :=
  let y := rescaledQuarticCoord (p : ℝ) b
  (((M : ℕ) : ℂ)⁻¹) * (intReducedIdealCoeff 4 b (p : ℤ) (M : ℕ) : ℂ) *
    W (((M : ℕ) : ℝ) / (Real.rpow (p : ℝ) ((3 : ℝ) / 2) * Real.sqrt (quarticDiscReal y 1))) *
    Ψ y

/-- Dual (`1 - s = 0`, weight `p^{-3/2}`) physical-side summand of the Gorenstein AFE on `GL_4` at modulus `M`. -/
def afeLatticeSummandDual (Ψ : (Fin 3 → ℝ) → ℂ) (W : ℝ → ℂ) (p : ℕ) (M : ℕ+)
    (b : Fin 3 → ℤ) : ℂ :=
  let y := rescaledQuarticCoord (p : ℝ) b
  (((Real.rpow (p : ℝ) ((3 : ℝ) / 2) : ℝ) : ℂ)⁻¹) *
    (intReducedIdealCoeff 4 b (p : ℤ) (M : ℕ) : ℂ) *
    W (((M : ℕ) : ℝ) / (Real.rpow (p : ℝ) ((3 : ℝ) / 2) * Real.sqrt (quarticDiscReal y 1))) *
    Ψ y

/-- Anisotropically rescaled archimedean Fourier transform at `(p^{1/4} ξ₁ / M, p^{2/4} ξ₂ / M, p^{3/4} ξ₃ / M)`. -/
def anisotropicArchFourier4 (Ψ : (Fin 3 → ℝ) → ℂ) (W : ℝ → ℂ) (p M : ℕ)
    (ξ : Fin 3 → ℤ) : ℂ :=
  ∫ y : Fin 3 → ℝ,
    W ((M : ℝ) / (Real.rpow (p : ℝ) ((3 : ℝ) / 2) * Real.sqrt (quarticDiscReal y 1))) *
      Ψ y *
      Complex.exp
        (-(2 * (Real.pi : ℂ) * Complex.I *
          (((((Real.rpow (p : ℝ) ((1 : ℝ) / 4) * (ξ 0 : ℝ) / (M : ℝ)) * y 0) +
             ((Real.rpow (p : ℝ) ((2 : ℝ) / 4) * (ξ 1 : ℝ) / (M : ℝ)) * y 1) +
             ((Real.rpow (p : ℝ) ((3 : ℝ) / 4) * (ξ 2 : ℝ) / (M : ℝ)) * y 2)) : ℝ) : ℂ)))

/-- Primary (`s = 1`) dual Poisson summand at `(M, ξ)` on `GL_4`. -/
def afePoissonDualPrimary (Ψ : (Fin 3 → ℝ) → ℂ) (W : ℝ → ℂ) (p : ℕ) (M : ℕ+)
    (ξ : Fin 3 → ℤ) : ℂ :=
  haveI : NeZero (M : ℕ) := ⟨M.ne_zero⟩
  (((M : ℕ) : ℂ)⁻¹) * (((Real.rpow (p : ℝ) ((3 : ℝ) / 2) : ℝ) : ℂ) / (((M : ℕ) : ℂ) ^ 3)) *
    monogenicFourierCoeff 4 (M : ℕ) (p : ℤ) ξ *
    anisotropicArchFourier4 Ψ W p (M : ℕ) ξ

/-- Dual (`1 - s = 0`) Poisson summand at `(M, ξ)` on `GL_4`. -/
def afePoissonDualSecondary (Ψ : (Fin 3 → ℝ) → ℂ) (W : ℝ → ℂ) (p : ℕ) (M : ℕ+)
    (ξ : Fin 3 → ℤ) : ℂ :=
  haveI : NeZero (M : ℕ) := ⟨M.ne_zero⟩
  ((1 : ℂ) / (((M : ℕ) : ℂ) ^ 3)) *
    monogenicFourierCoeff 4 (M : ℕ) (p : ℤ) ξ *
    anisotropicArchFourier4 Ψ W p (M : ℕ) ξ

/-! ### 4. Main Theorems -/

namespace Claim

/-- **Theorem 1 (All-Composite-Rank Square-Root Modulus Divisibility Obstruction on Arthur's Strata)**:
(a) `intReducedIdealCoeff N b c M` is periodic modulo `M` in every coordinate of `b`.
(b) Across all composite factorizations `N = a * b0` (`a ≥ 2, b0 ≥ 2`), all positive moduli `M`,
all determinants `c ∈ ℤ`, and all `η : Fin (a - 1) → ℤ`, `monogenicFourierCoeff` vanishes on
Arthur's `Construction 5.1` stratum `arthurDualEmbed a b0 η` unless `q ^ ((r + 1) / 2) ∣ η u`
for every prime power `q ^ r ∣ M` and every `u : Fin (a - 1)`.
(c) At the `GL_4` half-exponent boundary `M = q ^ (2 * k0)` (`q` any prime including `q = 2`,
`k0 ≥ 1`, `¬ ((q : ℤ) ∣ u₁)`), `Ĉ_{4, q^{2 k₀}}((q^{k₀} u₁, 0, q^{k₀} u₁); c)` equals `q^{5 k₀}`
if `q^{k₀} ∣ (c - 1)` and `0` otherwise. -/
def all_composite_arthur_stratum_sqrt_divisibility : Prop :=
  (∀ (N M : ℕ), 2 ≤ N → 1 ≤ M → ∀ (b₁ b₂ : Fin (N - 1) → ℤ) (c : ℤ),
    (∀ i : Fin (N - 1), (M : ℤ) ∣ (b₁ i - b₂ i)) →
      intReducedIdealCoeff N b₁ c M = intReducedIdealCoeff N b₂ c M) ∧
  (∀ (a b0 : ℕ) (M : ℕ+), 2 ≤ a → 2 ≤ b0 →
    haveI : NeZero (M : ℕ) := ⟨M.ne_zero⟩
    ∀ (c : ℤ) (η : Fin (a - 1) → ℤ) (q r : ℕ),
      q.Prime → 1 ≤ r → q ^ r ∣ (M : ℕ) →
      (∃ u : Fin (a - 1), ¬ (((q : ℤ) ^ ((r + 1) / 2)) ∣ η u)) →
        monogenicFourierCoeff (a * b0) (M : ℕ) c (arthurDualEmbed a b0 η) = 0) ∧
  (∀ (q k0 : ℕ) (hq : q.Prime), 1 ≤ k0 →
    haveI : NeZero (q ^ (2 * k0)) := ⟨pow_ne_zero _ hq.ne_zero⟩
    ∀ (u₁ c : ℤ), ¬ ((q : ℤ) ∣ u₁) →
      monogenicFourierCoeff 4 (q ^ (2 * k0)) c
        (arthurDualEmbed 2 2 ![((q : ℤ) ^ k0) * u₁]) =
        if ((q : ℤ) ^ k0) ∣ (c - 1) then ((q : ℂ) ^ (5 * k0)) else 0)

/-- **Theorem 2 (Structural Inversion onto the Complementary Dynkin `2`-Vertex Subspace)**:
For every prime `q` (including `q = 2`) and every `c ∈ ℤ` with `¬ ((q : ℤ) ∣ c)`:
(a) Across all `a ≥ 2` (`N = 2 * a, b0 = 2`) at modulus `M = q ^ a`, on the single Dynkin `2`-vertex
where Construction 5.1 placed `0`, `Ĉ_{2a, q^a}(dynkinTwoEmbed a 2 ![q^{a-1} ζ₁]; c) =
q^{2 a (a - 1)} S(ζ₁, c ζ₁; q)` for every `ζ₁` coprime to `q`.
(b) On `GL_4` (`M = q ^ 2`), across all `(η₁, η₂, η₃) ∈ ℤ³` with `¬ ((q : ℤ) ∣ η₂)`,
`Ĉ_{4, q^2}((q η₁, q η₂, q η₃); c) = q^4 e_q(η₂⁻¹(η₁² + c η₃²)) S(Δ_η, c Δ_η; q)` where
`Δ_η = η₂ - η₂⁻¹ η₁ η₃`.
(c) Across all `a ≥ 2, b0 ≥ 3` (`N = a * b0`) at modulus `M = q ^ a` and nonzero modulo-`q`
tuple `ζ : Fin (b0 - 1) → ℤ`, `Ĉ_{a b₀, q^a}(dynkinTwoEmbed a b0 (q^{a-1} • ζ); c)` vanishes unless
every `ζ_s` is coprime to `q` and `(ζ_s)` forms a geometric progression modulo `q`, in which case
it equals `q^{(a b₀ - 1)(a - 1) + (b₀ - 1)(a - 1) + (b₀ - 2)} e_q(ζ₀² ζ₁⁻¹ + c ζ_{b₀-2}² ζ_{b₀-3}⁻¹)`. -/
def all_composite_dynkin_two_kloosterman_inversion : Prop :=
  (∀ (a q : ℕ) (_ha : 2 ≤ a) (hq : q.Prime),
    haveI : NeZero q := ⟨hq.ne_zero⟩
    haveI : NeZero (q ^ a) := ⟨pow_ne_zero _ hq.ne_zero⟩
    ∀ (c ζ₁ : ℤ), ¬ ((q : ℤ) ∣ c) → ¬ ((q : ℤ) ∣ ζ₁) →
      monogenicFourierCoeff (a * 2) (q ^ a) c
        (dynkinTwoEmbed a 2 ![((q : ℤ) ^ (a - 1)) * ζ₁]) =
        ((q : ℂ) ^ (2 * a * (a - 1))) * kloostermanSum q ζ₁ (c * ζ₁)) ∧
  (∀ (q : ℕ) (hq : q.Prime),
    haveI : NeZero q := ⟨hq.ne_zero⟩
    haveI : NeZero (q ^ 2) := ⟨pow_ne_zero _ hq.ne_zero⟩
    ∀ (c η₁ η₂ η₃ : ℤ), ¬ ((q : ℤ) ∣ c) → ¬ ((q : ℤ) ∣ η₂) →
      let inv₂ := modInvRep q η₂
      let Δ := η₂ - inv₂ * η₁ * η₃
      monogenicFourierCoeff 4 (q ^ 2) c ![(q : ℤ) * η₁, (q : ℤ) * η₂, (q : ℤ) * η₃] =
        ((q : ℂ) ^ 4) * addCharMod q (inv₂ * (η₁ ^ 2 + c * η₃ ^ 2)) *
          kloostermanSum q Δ (c * Δ)) ∧
  (∀ (a b0 q : ℕ) (_ha : 2 ≤ a) (hb0 : 3 ≤ b0) (hq : q.Prime),
    haveI : NeZero q := ⟨hq.ne_zero⟩
    haveI : NeZero (q ^ a) := ⟨pow_ne_zero _ hq.ne_zero⟩
    ∀ (c : ℤ) (ζ : Fin (b0 - 1) → ℤ),
      ¬ ((q : ℤ) ∣ c) → (∃ s : Fin (b0 - 1), ¬ ((q : ℤ) ∣ ζ s)) →
      monogenicFourierCoeff (a * b0) (q ^ a) c
        (dynkinTwoEmbed a b0 (fun s => ((q : ℤ) ^ (a - 1)) * ζ s)) =
        if (∀ s : Fin (b0 - 1), ¬ ((q : ℤ) ∣ ζ s)) ∧
            (∀ r : ℕ, (hr : r + 2 < b0 - 1) →
              (q : ℤ) ∣ (ζ ⟨r, by omega⟩ * ζ ⟨r + 2, hr⟩ - (ζ ⟨r + 1, by omega⟩) ^ 2))
        then
          ((q : ℂ) ^ ((a * b0 - 1) * (a - 1) + (b0 - 1) * (a - 1) + (b0 - 2))) *
            addCharMod q
              ((ζ ⟨0, by omega⟩) ^ 2 * modInvRep q (ζ ⟨1, by omega⟩) +
                c * (ζ ⟨b0 - 2, by omega⟩) ^ 2 * modInvRep q (ζ ⟨b0 - 3, by omega⟩))
        else 0)

/-- **Theorem 3 (Totally-Complex Regular Elliptic Isolation & Cohomological Speh Positivity on `GL_4`)**:
(a) `totallyComplexQuarticChamber` (`U_{0, 2} ⊂ ℝ³`) is non-empty and open, and satisfies
`quarticDiscReal y 1 > 0` for every `y ∈ U_{0, 2}`.
(b) For every compact subset `K ⊆ U_{0, 2}`, there exists `P₀` such that for every prime `p ≥ P₀`
and every `b : Fin 3 → ℤ` with `rescaledQuarticCoord p b ∈ K`, the quartic polynomial
`steinbergCharPoly 4 b p` is irreducible over `ℚ` with strictly positive discriminant.
(c) Across all even weights `κ ≥ 2`, `r > 0`, and `θ ∈ (0, π)`, the diagonal value
`spehNormalizedChar4 κ r θ r θ` equals `+8 sin²(θ) > 0` independently of `κ`. -/
def gl4_totally_complex_elliptic_irreducibility_and_speh_positivity : Prop :=
  (totallyComplexQuarticChamber.Nonempty ∧
    IsOpen totallyComplexQuarticChamber ∧
    ∀ y ∈ totallyComplexQuarticChamber, 0 < quarticDiscReal y 1) ∧
  (∀ K : Set (Fin 3 → ℝ), IsCompact K → K ⊆ totallyComplexQuarticChamber →
    ∃ P₀ : ℕ, ∀ (p : ℕ), p.Prime → P₀ ≤ p → ∀ b : Fin 3 → ℤ,
      rescaledQuarticCoord (p : ℝ) b ∈ K →
        0 < quarticDiscReal (fun i => (b i : ℝ)) (p : ℝ) ∧
          Irreducible (Polynomial.map (Int.castRingHom ℚ) (steinbergCharPoly 4 b (p : ℤ)))) ∧
  (∀ (κ : ℕ) (r θ : ℝ), 2 ≤ κ → Even κ → 0 < r → 0 < θ → θ < Real.pi →
    spehNormalizedChar4 κ r θ r θ = 8 * (Real.sin θ) ^ 2 ∧
      0 < spehNormalizedChar4 κ r θ r θ)

/-- **Theorem 4 (Anisotropic 3D Poisson Identity and Sub-Speh Decay on Arthur's Stratum)**:
For every `Ψ ∈ C_c^∞(U_{0, 2})`, every admissible Lavrik AFE cutoff `W`, and every `ε > 0`, there
exists `C > 0` such that for every prime `p`:
(a) Both primary (`M⁻¹`) and dual (`p^{-3/2}`) Gorenstein AFE sums converge absolutely over
`(M, ξ) ∈ ℕ+ × ℤ³` and equal the anisotropic 3D Poisson expansions (`Hypothesis 5.3` refuted).
(b) On Arthur's intermediate Speh stratum `Ξ⁰(1, 3, ℤ) = {(η₁, 0, η₁) : η₁ ≠ 0}`, both primary
and dual Poisson sums are bounded by `C · p^{3/8 + ε} = o(p^{1/2})`, strictly below the `≍ p^{1/2}`
`GL_2`-Speh discrete spectrum (`Question 5.2` answered negatively for `Construction 5.1`). -/
def gl4_arthur_stratum_sub_speh_decay : Prop :=
  ∀ (Ψ : (Fin 3 → ℝ) → ℂ),
    ContDiff ℝ ⊤ Ψ → HasCompactSupport Ψ → tsupport Ψ ⊆ totallyComplexQuarticChamber →
    ∀ (W : ℝ → ℂ), IsAdmissibleLavrikWeight W →
      ∀ ε : ℝ, 0 < ε →
        ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ), p.Prime →
          Summable (fun x : ℕ+ × (Fin 3 → ℤ) => afePoissonDualPrimary Ψ W p x.1 x.2) ∧
          Summable (fun x : ℕ+ × (Fin 3 → ℤ) => afePoissonDualSecondary Ψ W p x.1 x.2) ∧
          (∑' x : ℕ+ × (Fin 3 → ℤ), afeLatticeSummandPrimary Ψ W p x.1 x.2) =
            (∑' x : ℕ+ × (Fin 3 → ℤ), afePoissonDualPrimary Ψ W p x.1 x.2) ∧
          (∑' x : ℕ+ × (Fin 3 → ℤ), afeLatticeSummandDual Ψ W p x.1 x.2) =
            (∑' x : ℕ+ × (Fin 3 → ℤ), afePoissonDualSecondary Ψ W p x.1 x.2) ∧
          ‖∑' x : ℕ+ × {η₁ : ℤ // η₁ ≠ 0},
              afePoissonDualPrimary Ψ W p x.1 (arthurDualEmbed 2 2 ![x.2.1])‖ ≤
            C * Real.rpow (p : ℝ) ((3 : ℝ) / 8 + ε) ∧
          ‖∑' x : ℕ+ × {η₁ : ℤ // η₁ ≠ 0},
              afePoissonDualSecondary Ψ W p x.1 (arthurDualEmbed 2 2 ![x.2.1])‖ ≤
            C * Real.rpow (p : ℝ) ((3 : ℝ) / 8 + ε)

end Claim

end

end TruthMines.Results.ArthurStratificationInversion
