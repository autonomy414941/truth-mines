module

public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic.AdicTamagawaVolume
public import TruthMines.Core.NumberTheory.EllipticArithmetic.MordellWeil.Invariants
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer.Primary

/-!
# Birch and Swinnerton-Dyer Theorems Over Non-Abelian Mixed-Signature `S₃`-Cubic Number Fields

Self-contained definitions and headline claims for
`TruthMines.Results.NonAbelianCubicTwoPartBsd`, advancing the Birch and Swinnerton-Dyer (BSD)
Conjecture over **non-abelian mixed-signature (`r₁ = 1, r₂ = 1`, `discr F < 0`, Galois closure `S₃`)
cubic number fields** `F ⊂ ℂ` for the non-CM modular curve `X₀(24)` (`Cremona 24a1`,
`y² = x³ - x² - 4 x + 4 = (x + 2)(x - 1)(x - 2)`, `j = 35152 / 9 ∉ ℤ`):

1. **General Bidirectional Non-Abelian Mixed-Signature `2`-Descent & `Ш[2^∞]`-Triviality Dichotomy
   (`Claim.nonAbelianCubic_x024_twoDescent_unitCharacter_dichotomy`)**:
   Over every mixed-signature cubic number field `F ⊂ ℂ` (`[F : ℚ] = 3`, `¬ IsTotallyReal F`),
   `#X₀(24)(F)_tors = 8`, and unlike totally real abelian cyclic cubic fields `K_p ⊂ ℚ(ζ_p)^+`
   where `2 ∤ h(K_p)` alone characterizes `2`-Selmer triviality, simultaneous vanishing of
   `rk_ℤ X₀(24)(F) = 0` and `Ш(X₀(24)/F)[2^∞] = 0` is governed by an exact necessary-and-sufficient
   **class-number parity AND fundamental-unit local character dichotomy** (`2 ∤ h(F)` together with
   `ε ≡ 3 (mod p₂²)` in the dyadic `(1, 2)`-split / triadic-unsplit regime, or `ε ≡ 2 (mod p₃)` in
   the dyadic-inert / triadic `(1, 2)`-split regime), with explicit odd-class-number realizations
   of both branches in each regime.
2. **Dihedral `GL₂ × GL₂` Entire Continuation, Exact Central `L`-Value Formula, Root-Number `-1`
   Vanishing, and `2`-Part Strong BSD Over Prime-Discriminant `S₃`-Cubic Fields
   (`Claim.dihedralPrimeDiscriminantCubic_x024_entireL_centralValue_and_twoPartBSD`)**:
   For every prime `D > 3` with `D ≡ 3 (mod 4)` and every cubic field `F ⊂ ℂ` of discriminant `-D`,
   `(X₀(24)_F).LSeries` extends to an entire function `L : ℂ → ℂ` whose central value factors
   through the mixed-signature real-times-complex invariant-differential period
   `L(1) = (C_F / 8) · (Ω_ℝ(X₀(24)) · Ω_ℂ(X₀(24)) / √D)` for an explicit rational dihedral
   Rankin–Selberg trace coefficient `C_F ∈ ℚ` (going beyond Bertolini–Darmon–Rotger 2015 /
   Darmon–Rotger *J. Amer. Math. Soc.* **30** (2017), pp. 602 & 607, which yield neither `Ш`-bounds
   nor Strong BSD period identities), vanishes identically whenever `(24 / D) = +1`, implies both
   `WeakBSD` and `TwoPartStrongBSD` under the Claim 1 unit-character criterion and matching `2`-adic
   valuation of `C_F`, and establishes unconditional `WeakBSD`, `Ш[2^∞] = 0`, `TwoPartStrongBSD`,
   and exact `Ш`-free leading-term equality (`#Ш = 1` in the `2`-part) for every `D ∈ {31, 59, 107}`.
3. **Unconditional `WeakBSD`, `Ш[2^∞] = 0`, and Exact Leading-Term `2`-Part Strong BSD Over
   Shared-Bad-Prime Pure Cubic Fields `ℚ(∛p)` Outside Darmon–Rotger
   (`Claim.pureCubicSharedBadPrime_x024_weak_and_twoPartStrongBSD`)**:
   For every `p ∈ {2, 3, 5}`, every pure cubic subfield `F = ℚ(∛p) ⊂ ℂ` satisfies
   `gcd(24, |discr F|) > 1` (violating the coprime-conductor hypothesis `gcd(N_f, N_g N_h) = 1` of
   Darmon–Rotger 2017, p. 602, so even rank-`0` `WeakBSD` was open in the Euler-system literature)
   and unconditionally satisfies `rk_ℤ X₀(24)(F) = 0`, `Ш(X₀(24)/F)[2^∞] = 0`, `WeakBSD`,
   `TwoPartStrongBSD`, and exact leading-term equality `meromorphicTrailingCoeffAt L 1 =
   bsdLeadingTermNoSha (X₀(24)_F)` (including non-minimal dyadic differential scale `2` at `p = 2`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace TruthMines.Results.NonAbelianCubicTwoPartBsd

open NumberField WeierstrassCurve IsDedekindDomain
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic
open TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean
open TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
open scoped Classical BigOperators ArithmeticFunction.Moebius

/-- **Modular Curve `X₀(24)` (`Cremona 24a1`)**:
`y² = x³ - x² - 4 x + 4 = (x + 2)(x - 1)(x - 2)`, a global minimal non-CM rational elliptic curve
of conductor `24`, discriminant `Δ = 2304 = 2^8 · 3^2`, `j = 35152 / 9 ∉ ℤ`, and
`#X₀(24)(ℚ)_tors = 8`. -/
def x024Curve : WeierstrassCurve ℚ where
  a₁ := 0
  a₂ := -1
  a₃ := 0
  a₄ := -4
  a₆ := 4

instance instIsEllipticX024Curve : x024Curve.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  refine isUnit_iff_ne_zero.mpr ?_
  simp only [x024Curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

/-- `L : ℂ → ℂ` is a meromorphic continuation to `ℂ` of Mathlib's Hasse–Weil `L`-series
`W.LSeries` from the Hasse absolute-convergence half-plane `{s ∈ ℂ | 3 / 2 < s.re}`. -/
def HasMeromorphicHasseWeilL {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) (L : ℂ → ℂ) : Prop :=
  Meromorphic L ∧ ∀ s : ℂ, (3 : ℝ) / 2 < s.re → L s = W.LSeries s

/-- `L : ℂ → ℂ` is an entire (`Differentiable ℂ L`) analytic continuation of `W.LSeries` to all of
`ℂ` from the Hasse absolute-convergence half-plane `{s ∈ ℂ | 3 / 2 < s.re}`. -/
def HasEntireHasseWeilL {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) (L : ℂ → ℂ) : Prop :=
  Differentiable ℂ L ∧ ∀ s : ℂ, (3 : ℝ) / 2 < s.re → L s = W.LSeries s

/-- **Weak Birch–Swinnerton-Dyer predicate for `W / F`**:
`W.LSeries` admits a meromorphic continuation `L : ℂ → ℂ` whose order of vanishing at `s = 1`
equals the Mordell–Weil rank `Module.finrank ℤ W(F)`. -/
def WeakBSD (F : IntermediateField ℚ ℂ) [NumberField F]
    (W : WeierstrassCurve F) [W.IsElliptic] : Prop :=
  ∃ L : ℂ → ℂ,
    HasMeromorphicHasseWeilL W L ∧
    meromorphicOrderAt L 1 = ((Module.finrank ℤ W.toAffine.Point : ℤ) : WithTop ℤ)

/-- **Model-independent `Ш`-free arithmetic BSD leading factor for `W / K`**:
`(vol_Tam(W(𝔸_K)) · Reg(W/K)) / (#W(K)_tors)²`,
where `vol_Tam(W(𝔸_K)) = (adelicTamagawaMeasure W Set.univ).toReal` combines `|discr K|^{-1/2}`,
all real (`∫_{W(ℝ)} |ω|`) and complex (`∫_{W(ℂ)} |ω ∧ ω̄|`) archimedean periods, all nonarchimedean
Tamagawa numbers `c_v(W/K)`, and any local differential scaling relative to `v`-minimal models. -/
def bsdLeadingTermNoSha {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    (W : WeierstrassCurve K) [W.IsElliptic] : ℝ :=
  ((adelicTamagawaMeasure W Set.univ).toReal * mordellWeilRegulator W) /
    ((Nat.card (AddCommGroup.torsion W.toAffine.Point) : ℝ) ^ 2)

/-- **Prime-`ℓ` Part of the Strong Birch–Swinnerton-Dyer Formula for `W / F`**:
`Ш(W/F)[ℓ^∞]` (`pointPrimarySha F W ℓ`) is finite, `W.LSeries` admits a meromorphic continuation
`L : ℂ → ℂ` vanishing at `s = 1` to order `r = Module.finrank ℤ W(F)`, and the leading
Laurent/Taylor coefficient equals `(q : ℝ) * bsdLeadingTermNoSha W` for a positive rational number
`q ∈ ℚ` (`0 < q`) whose `ℓ`-adic valuation matches `#Ш(W/F)[ℓ^∞]`
(`padicValRat ℓ q = padicValRat ℓ (Nat.card (pointPrimarySha F W ℓ) : ℚ)`). -/
def PrimePartStrongBSD (F : IntermediateField ℚ ℂ) [NumberField F]
    (W : WeierstrassCurve F) [W.IsElliptic] (ℓ : ℕ) : Prop :=
  Finite (pointPrimarySha F W ℓ) ∧
  ∃ (L : ℂ → ℂ) (q : ℚ),
    0 < q ∧
    HasMeromorphicHasseWeilL W L ∧
    meromorphicOrderAt L 1 = ((Module.finrank ℤ W.toAffine.Point : ℤ) : WithTop ℤ) ∧
    meromorphicTrailingCoeffAt L 1 = (((q : ℝ) * bsdLeadingTermNoSha W : ℝ) : ℂ) ∧
    padicValRat ℓ q = padicValRat ℓ (Nat.card (pointPrimarySha F W ℓ) : ℚ)

/-- **`2`-Part of the Strong Birch–Swinnerton-Dyer Formula for `W / F`**. -/
abbrev TwoPartStrongBSD (F : IntermediateField ℚ ℂ) [NumberField F]
    (W : WeierstrassCurve F) [W.IsElliptic] : Prop :=
  PrimePartStrongBSD F W 2

/-- `K` is a **mixed-signature cubic number field** (`[K : ℚ] = 3` and `¬ NumberField.IsTotallyReal K`),
meaning `r₁(K) = 1, r₂(K) = 1`, `discr K < 0`, and `K / ℚ` is non-Galois with Galois closure
isomorphic to `S₃`. -/
def IsNonAbelianMixedCubic (K : Type*) [Field K] [NumberField K] : Prop :=
  Module.finrank ℚ K = 3 ∧ ¬ NumberField.IsTotallyReal K

/-- `ε ∈ (𝓞 K)ˣ` is positive at every real infinite place of `K`. Over any mixed-signature cubic
field (`r₁(K) = 1, r₂(K) = 1`), `K` has a unique real embedding `σ_ℝ : K →+* ℝ`, and
`IsRealPositiveUnit K ε` asserts `0 < σ_ℝ(ε)`. -/
def IsRealPositiveUnit (K : Type*) [Field K] [NumberField K] (ε : (𝓞 K)ˣ) : Prop :=
  ∀ (v : InfinitePlace K) (hv : v.IsReal),
    0 < InfinitePlace.embedding_of_isReal hv (algebraMap (𝓞 K) K ε)

/-- **Dyadic `(1, 2)`-split, triadic-unsplit** factorization regime for `K`:
`(2) · 𝓞 K = p₂ · q₂` factors into distinct prime ideals of absolute norms `2` and `4` (so
`K_{p₂} ≅ ℚ₂` and `[K_{q₂} : ℚ₂] = 2` unramified), and `𝓞 K` has a unique prime ideal above `3`
(either `(3)` is inert or `(3) = P₃³` is totally ramified, in both cases `[K_{P₃} : ℚ₃] = 3`). -/
def IsDyadicOneTwoSplitTriadicUnsplit (K : Type*) [Field K] [NumberField K]
    (p₂ q₂ : HeightOneSpectrum (𝓞 K)) : Prop :=
  p₂ ≠ q₂ ∧
  Ideal.span {(2 : 𝓞 K)} = p₂.asIdeal * q₂.asIdeal ∧
  Ideal.absNorm p₂.asIdeal = 2 ∧
  Ideal.absNorm q₂.asIdeal = 4 ∧
  ∃! P₃ : HeightOneSpectrum (𝓞 K), (3 : 𝓞 K) ∈ P₃.asIdeal

/-- **Dyadic-inert, triadic `(1, 2)`-split** factorization regime for `K`:
`(2) · 𝓞 K` is prime in `𝓞 K` (`[K_{P₂} : ℚ₂] = 3` unramified), and `(3) · 𝓞 K = p₃ · q₃` factors
into distinct prime ideals of absolute norms `3` and `9` (`K_{p₃} ≅ ℚ₃` and `[K_{q₃} : ℚ₃] = 2`
unramified). -/
def IsDyadicInertTriadicOneTwoSplit (K : Type*) [Field K] [NumberField K]
    (p₃ q₃ : HeightOneSpectrum (𝓞 K)) : Prop :=
  (Ideal.span {(2 : 𝓞 K)}).IsPrime ∧
  p₃ ≠ q₃ ∧
  Ideal.span {(3 : 𝓞 K)} = p₃.asIdeal * q₃.asIdeal ∧
  Ideal.absNorm p₃.asIdeal = 3 ∧
  Ideal.absNorm q₃.asIdeal = 9

/-- Real invariant-differential period `Ω_ℝ(X₀(24)) = ∫_{X₀(24)(ℝ)} |dx / (2y)|` of `X₀(24)`. -/
def x024RealPeriod : ℝ :=
  (realGaugeMeasure (x024Curve.baseChange ℝ) Set.univ).toReal

/-- Complex invariant-differential period `Ω_ℂ(X₀(24)) = ∫_{X₀(24)(ℂ)} |ω ∧ ω̄| = 2 covol(Λ_{X₀(24)})`
of `X₀(24)` in Tate's and Conrad's `|ω ∧ ω̄|` convention. -/
def x024ComplexPeriod : ℝ :=
  (complexGaugeMeasure (x024Curve.baseChange ℂ) Set.univ).toReal

/-- The `k`-th Dirichlet coefficient `b_K(k)` of the Dedekind zeta quotient `ζ_K(s) / ζ_ℚ(s)`
(equal for a mixed-signature `S₃`-cubic field `K` to the `k`-th Fourier coefficient of the
weight-`1` dihedral Hecke–Maass–Langlands cusp form `g_K`):
`b_K(k) = ∑_{d ∣ k} μ(d) · #{I ◁ 𝓞 K : N(I) = k / d}`. -/
def dihedralZetaQuotientCoeff (K : Type*) [Field K] [NumberField K] (k : ℕ) : ℤ :=
  ∑ d ∈ k.divisors,
    (μ d : ℤ) * (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = k / d} : ℤ)

/-- Dirichlet's finite character sum `h(-D) = -(1 / D) ∑_{a=1}^{D-1} a (a / D)` for prime `D > 3`
with `D ≡ 3 (mod 4)` (the class number of `ℚ(√(-D))`, fundamental discriminant `-D < -4`). -/
def imagQuadClassNumber (D : ℕ) : ℚ :=
  -(∑ a ∈ Finset.Icc 1 (D - 1), (a : ℚ) * (jacobiSym (a : ℤ) D : ℚ)) / (D : ℚ)

/-- The `m`-th Fourier coefficient `c_m(-D)` of the weight-`1` Hecke Eisenstein series
`E_{1, χ_{-D}}`: `c₀(-D) = h(-D) / 2` and `c_m(-D) = ∑_{l ∣ m} (l / D)` for `m ≥ 1`. -/
def dihedralEisensteinCoeff (D m : ℕ) : ℚ :=
  if m = 0 then imagQuadClassNumber D / 2
  else ∑ l ∈ m.divisors, (jacobiSym (l : ℤ) D : ℚ)

/-- Explicit rational dihedral Rankin–Selberg central factor `C_K ∈ ℚ` governing
`L(X₀(24) / K, 1) = (C_K / 8) · (Ω_ℝ(X₀(24)) · Ω_ℂ(X₀(24)) / √D)` for any cubic field `K` of prime
discriminant `discr K = -D` (`D > 3` prime, `D ≡ 3 (mod 4)`), obtained from the Petersson trace of
`g_K(τ) · E_{1, χ_{-D}}(24 τ)` onto `S₂(Γ₀(24)) = ℂ · f₂₄`:
`C_K = h(-D) / 2 - (24 / D) · ∑_{m = 0}^{⌊D / 24⌋} b_K(D - 24 m) · c_m(-D)`. -/
def dihedralCentralFactor (K : Type*) [Field K] [NumberField K] (D : ℕ) : ℚ :=
  imagQuadClassNumber D / 2 -
    (jacobiSym 24 D : ℚ) *
      ∑ m ∈ Finset.range (D / 24 + 1),
        (dihedralZetaQuotientCoeff K (D - 24 * m) : ℚ) * dihedralEisensteinCoeff D m

/-- **Headline Claim 1 — General Bidirectional Mixed-Signature Non-Abelian Cubic `2`-Descent &
`Ш[2^∞]`-Triviality Dichotomy**:
For every mixed-signature cubic number field `F ⊂ ℂ` (`[F : ℚ] = 3` and `¬ IsTotallyReal F`, hence
non-abelian with Galois closure `S₃`), `#X₀(24)(F)_tors = 8`, and simultaneous vanishing of the
Mordell–Weil rank `rk_ℤ X₀(24)(F) = 0` and the `2`-primary Tate–Shafarevich group
`Ш(X₀(24)/F)[2^∞] = 0` is equivalent to odd class number `2 ∤ h(F)` **together with** a nontrivial
local character condition on a real-positive unit `ε ∈ (𝓞 F)ˣ`:
* `ε ≡ 3 (mod p₂²)` in the dyadic `(1, 2)`-split / triadic-unsplit regime, and
* `ε ≡ 2 (mod p₃)` in the dyadic-inert / triadic `(1, 2)`-split regime.

Moreover, in each of the two regimes there exist odd-class-number mixed-signature cubic fields `F`
realizing **both** the positive (`rk = 0 ∧ Ш[2^∞] = 0`) and negative (`2 ∤ h(F) ∧ ¬ (rk = 0 ∧
Ш[2^∞] = 0)`) outcomes, demonstrating non-vacuity of all four quadrants and proving that odd class
number alone does not characterize `2`-Selmer triviality in the non-abelian mixed-signature setting. -/
def Claim.nonAbelianCubic_x024_twoDescent_unitCharacter_dichotomy : Prop :=
  (∀ (F : IntermediateField ℚ ℂ) [NumberField F],
    IsNonAbelianMixedCubic F →
      let W_F := x024Curve.baseChange F
      Nat.card (AddCommGroup.torsion W_F.toAffine.Point) = 8 ∧
      (∀ p₂ q₂ : HeightOneSpectrum (𝓞 F),
        IsDyadicOneTwoSplitTriadicUnsplit F p₂ q₂ →
          ((Module.finrank ℤ W_F.toAffine.Point = 0 ∧ Subsingleton (pointPrimarySha F W_F 2)) ↔
            (¬ (2 ∣ NumberField.classNumber F) ∧
              ∃ ε : (𝓞 F)ˣ, IsRealPositiveUnit F ε ∧ ((ε : 𝓞 F) - 3) ∈ p₂.asIdeal ^ 2))) ∧
      (∀ p₃ q₃ : HeightOneSpectrum (𝓞 F),
        IsDyadicInertTriadicOneTwoSplit F p₃ q₃ →
          ((Module.finrank ℤ W_F.toAffine.Point = 0 ∧ Subsingleton (pointPrimarySha F W_F 2)) ↔
            (¬ (2 ∣ NumberField.classNumber F) ∧
              ∃ ε : (𝓞 F)ˣ, IsRealPositiveUnit F ε ∧ ((ε : 𝓞 F) - 2) ∈ p₃.asIdeal)))) ∧
  (∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (p₂ q₂ : HeightOneSpectrum (𝓞 F)),
    IsNonAbelianMixedCubic F ∧ IsDyadicOneTwoSplitTriadicUnsplit F p₂ q₂ ∧
    Module.finrank ℤ (x024Curve.baseChange F).toAffine.Point = 0 ∧
    Subsingleton (pointPrimarySha F (x024Curve.baseChange F) 2)) ∧
  (∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (p₂ q₂ : HeightOneSpectrum (𝓞 F)),
    IsNonAbelianMixedCubic F ∧ IsDyadicOneTwoSplitTriadicUnsplit F p₂ q₂ ∧
    ¬ (2 ∣ NumberField.classNumber F) ∧
    ¬ (Module.finrank ℤ (x024Curve.baseChange F).toAffine.Point = 0 ∧
        Subsingleton (pointPrimarySha F (x024Curve.baseChange F) 2))) ∧
  (∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (p₃ q₃ : HeightOneSpectrum (𝓞 F)),
    IsNonAbelianMixedCubic F ∧ IsDyadicInertTriadicOneTwoSplit F p₃ q₃ ∧
    Module.finrank ℤ (x024Curve.baseChange F).toAffine.Point = 0 ∧
    Subsingleton (pointPrimarySha F (x024Curve.baseChange F) 2)) ∧
  (∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (p₃ q₃ : HeightOneSpectrum (𝓞 F)),
    IsNonAbelianMixedCubic F ∧ IsDyadicInertTriadicOneTwoSplit F p₃ q₃ ∧
    ¬ (2 ∣ NumberField.classNumber F) ∧
    ¬ (Module.finrank ℤ (x024Curve.baseChange F).toAffine.Point = 0 ∧
        Subsingleton (pointPrimarySha F (x024Curve.baseChange F) 2)))

/-- **Headline Claim 2 — General Prime-Discriminant Dihedral `S₃`-Cubic Entire Continuation, Exact
Rankin–Selberg Central-Value Formula, Root-Number Vanishing, and `2`-Part Strong BSD**:
For every prime `D > 3` with `D ≡ 3 (mod 4)` and every cubic number field `F ⊂ ℂ` of discriminant
`discr F = -D`:
1. `F` is a non-abelian mixed-signature cubic field, and `(X₀(24)_F).LSeries` extends to an entire
   function `L : ℂ → ℂ` satisfying the exact mixed-signature real-times-complex period formula
   `L(1) = (C_F / 8) · (Ω_ℝ(X₀(24)) · Ω_ℂ(X₀(24)) / √D)` with `C_F = dihedralCentralFactor F D`,
   vanishing at `s = 1` whenever `(24 / D) = 1` (forced analytic root number `-1`);
2. Whenever `F` satisfies the Claim 1 unit-character criterion with `C_F > 0` and matching `2`-adic
   valuation (`ord₂(C_F) = 2` in the dyadic `(1, 2)`-split / triadic-unsplit regime, or
   `ord₂(C_F) = 1` in the dyadic-inert / triadic `(1, 2)`-split regime), both `WeakBSD` and
   `TwoPartStrongBSD` hold for `X₀(24) / F`;
3. Explicit unconditional realizations exist both in the root-number `-1` vanishing regime
   (`D = 23`) and across `D ∈ {31, 59, 107}`, where `X₀(24) / F` unconditionally satisfies
   `rk_ℤ X₀(24)(F) = 0`, `Ш(X₀(24)/F)[2^∞] = 0`, `WeakBSD`, `TwoPartStrongBSD`, and exact `Ш`-free
   leading-term equality `meromorphicTrailingCoeffAt L 1 = bsdLeadingTermNoSha (X₀(24)_F)`. -/
def Claim.dihedralPrimeDiscriminantCubic_x024_entireL_centralValue_and_twoPartBSD : Prop :=
  (∀ (D : ℕ), D.Prime → 3 < D → D % 4 = 3 →
    ∀ (F : IntermediateField ℚ ℂ) [NumberField F],
      Module.finrank ℚ F = 3 → NumberField.discr F = -(D : ℤ) →
        let W_F := x024Curve.baseChange F
        IsNonAbelianMixedCubic F ∧
        (∃ L : ℂ → ℂ,
          HasEntireHasseWeilL W_F L ∧
          HasMeromorphicHasseWeilL W_F L ∧
          L 1 = ((((dihedralCentralFactor F D : ℝ) / 8) *
            (x024RealPeriod * x024ComplexPeriod / Real.sqrt (D : ℝ)) : ℝ) : ℂ) ∧
          (jacobiSym 24 D = 1 → L 1 = 0)) ∧
        (∀ p₂ q₂ : HeightOneSpectrum (𝓞 F),
          IsDyadicOneTwoSplitTriadicUnsplit F p₂ q₂ →
          ¬ (2 ∣ NumberField.classNumber F) →
          (∃ ε : (𝓞 F)ˣ, IsRealPositiveUnit F ε ∧ ((ε : 𝓞 F) - 3) ∈ p₂.asIdeal ^ 2) →
          0 < dihedralCentralFactor F D →
          padicValRat 2 (dihedralCentralFactor F D) = 2 →
            WeakBSD F W_F ∧ TwoPartStrongBSD F W_F) ∧
        (∀ p₃ q₃ : HeightOneSpectrum (𝓞 F),
          IsDyadicInertTriadicOneTwoSplit F p₃ q₃ →
          ¬ (2 ∣ NumberField.classNumber F) →
          (∃ ε : (𝓞 F)ˣ, IsRealPositiveUnit F ε ∧ ((ε : 𝓞 F) - 2) ∈ p₃.asIdeal) →
          0 < dihedralCentralFactor F D →
          padicValRat 2 (dihedralCentralFactor F D) = 1 →
            WeakBSD F W_F ∧ TwoPartStrongBSD F W_F)) ∧
  (∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (L : ℂ → ℂ),
    Module.finrank ℚ F = 3 ∧ NumberField.discr F = -23 ∧
    HasEntireHasseWeilL (x024Curve.baseChange F) L ∧ L 1 = 0) ∧
  (∀ D ∈ ({31, 59, 107} : Finset ℕ),
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F),
      Module.finrank ℚ F = 3 ∧
      NumberField.discr F = -(D : ℤ) ∧
      Module.finrank ℤ (x024Curve.baseChange F).toAffine.Point = 0 ∧
      Subsingleton (pointPrimarySha F (x024Curve.baseChange F) 2) ∧
      WeakBSD F (x024Curve.baseChange F) ∧
      TwoPartStrongBSD F (x024Curve.baseChange F) ∧
      ∃ L : ℂ → ℂ,
        HasEntireHasseWeilL (x024Curve.baseChange F) L ∧
        HasMeromorphicHasseWeilL (x024Curve.baseChange F) L ∧
        meromorphicOrderAt L 1 = (0 : WithTop ℤ) ∧
        meromorphicTrailingCoeffAt L 1 =
          ((bsdLeadingTermNoSha (x024Curve.baseChange F) : ℝ) : ℂ))

/-- **Headline Claim 3 — Unconditional `WeakBSD`, `Ш[2^∞] = 0`, and Exact Leading-Term `2`-Part
Strong BSD Over Shared-Bad-Prime Pure Cubic Fields `ℚ(∛p)` Outside Darmon–Rotger**:
For every prime `p ∈ {2, 3, 5}`, pure cubic subfields `F = ℚ(∛p) ⊂ ℂ` exist, and **every** pure
cubic subfield `F ⊂ ℂ` (`[F : ℚ] = 3`, `∃ α : F, α ^ 3 = p`) satisfies `1 < gcd(24, |discr F|)`
(lying outside the coprime-conductor regime `gcd(N_f, N_g N_h) = 1` of Bertolini–Darmon–Rotger 2015
and Darmon–Rotger 2017) together with unconditional `rk_ℤ X₀(24)(F) = 0`, `Ш(X₀(24)/F)[2^∞] = 0`,
`WeakBSD`, `TwoPartStrongBSD`, and exact `Ш`-free leading-term equality
`meromorphicTrailingCoeffAt L 1 = bsdLeadingTermNoSha (X₀(24)_F)`. -/
def Claim.pureCubicSharedBadPrime_x024_weak_and_twoPartStrongBSD : Prop :=
  ∀ p ∈ ({2, 3, 5} : Finset ℕ),
    (∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F),
      Module.finrank ℚ F = 3 ∧ ∃ α : F, α ^ 3 = (p : F)) ∧
    (∀ (F : IntermediateField ℚ ℂ) [NumberField F],
      Module.finrank ℚ F = 3 → (∃ α : F, α ^ 3 = (p : F)) →
        let W_F := x024Curve.baseChange F
        IsNonAbelianMixedCubic F ∧
        1 < Nat.gcd 24 (NumberField.discr F).natAbs ∧
        Module.finrank ℤ W_F.toAffine.Point = 0 ∧
        Subsingleton (pointPrimarySha F W_F 2) ∧
        WeakBSD F W_F ∧
        TwoPartStrongBSD F W_F ∧
        ∃ L : ℂ → ℂ,
          HasEntireHasseWeilL W_F L ∧
          HasMeromorphicHasseWeilL W_F L ∧
          meromorphicOrderAt L 1 = (0 : WithTop ℤ) ∧
          meromorphicTrailingCoeffAt L 1 = ((bsdLeadingTermNoSha W_F : ℝ) : ℂ))

end TruthMines.Results.NonAbelianCubicTwoPartBsd

end
