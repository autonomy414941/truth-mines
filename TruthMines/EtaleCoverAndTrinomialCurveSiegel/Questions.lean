/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TruthMines.Frontier
import TruthMines.EtaleCoverAndTrinomialCurveSiegel.NewtonTrinomialCurveSiegel

/-!
# Named Questions and Frontier for Étale-Cover Chevalley–Weil and Trinomial Curve Siegel Bounds

This module registers the settled Diophantine theorems and remaining open frontier conjectures of
`TruthMines.EtaleCoverAndTrinomialCurveSiegel`: class-number-free, regulator-free sub-exponential
height bounds in `siegelLogConductor S` for `S`-integral points across locally étale covers of
multipunctured `ℙ¹` (`IsLocallyEtaleOutside K L T₀`) and across both the one-pole-branch and
two-pole-branch Kummer–Belyi regimes of Newton-polygon trinomial algebraic curves
`a₁ x^n + a₂ x^r y^s + a₃ y^m = 0` over arbitrary algebraic number fields `K`.

## Settled Questions

* `ChevalleyWeilEtaleCoverMultipuncturedSiegelSubexponential`:
  Field-uniform, class-number-free, regulator-free sub-exponential bound in `siegelLogConductor S`
  across all `S : Finset (FinitePlace K)` and all variable locally étale extensions `L / K`
  (`[L : K] ≤ m`, `IsLocallyEtaleOutside K L T₀`) for `S_L`-integral elements `u ∈ L` whose
  evaluation at a separable polynomial `P_pun ∈ K[X]` (`3 ≤ P_pun.natDegree`) is an `S_L`-unit,
  lowering the `S`-dependence of Bilu (1995, 2002), Sha (*IMRN* 2014, Theorem 1.2), and Cai
  (`arXiv:1910.11663v2`, 2019, Theorem 1.4) from polynomial in the largest prime below `S` when
  `|S| ≥ 3` (or large single-prime `|S| = 1` covers splitting into `≥ 3` places) to sub-exponential
  growth in `siegelLogConductor S`.
* `KummerEtaleBelyiOnePoleSubexponential`:
  Class-number-free, regulator-free sub-exponential bound on `max (h_K(U)) (h_K(V))` on `U + V = 1`
  for `(S ∪ T₀)`-integral pairs `(U, V)` with `(q_U, q_V)`-divisible valuations outside `T₀`
  (`2 ≤ q_U`, `2 ≤ q_V`, `5 ≤ q_U + q_V`), proved via a 2-step point-dependent Kummer-étale tower
  and pole-canceling Möbius cross-ratio `S`-unit descent.
* `CorvajaLombardoZannierTrinomialOnePoleSiegelSubexponential`:
  True `S`-integral sub-exponential Siegel theorem on `a₁ x^n + a₂ x^r y^s + a₃ y^m = 0` in the
  one-pole Newton-polygon regime (`n ≤ r ∨ m ≤ s ∨ r m + s n < n m`, `2 ≤ q_U`, `2 ≤ q_V`,
  `5 ≤ q_U + q_V`), upgrading the qualitative decidability theorem of Corvaja, Lombardo, and Zannier
  (`arXiv:2411.17930v2`, Dec 2024, Theorem 1.14) and Grechuk, Grechuk, and Wilcox (*J. Number
  Theory* 253, 2023).
* `CorvajaLombardoZannierTrinomialTwoPolesSiegelSubexponential`:
  True `S`-integral sub-exponential Siegel theorem on `a₁ x^n + a₂ x^r y^s + a₃ y^m = 0` in the
  convex two-pole Newton-polygon regime (`1 ≤ r < n`, `1 ≤ s < m`, `n m < r m + s n`) whenever
  either symmetric pivot divisor satisfies `2 ≤ q_V` (even when `q_U = 1`).

## Open Next Questions in the Vein

* `GeneralOnePuncturedGenus2QuarticSiegelSubexponentialConjecture`:
  Effective sub-exponential `S`-integral height bounds for smooth one-punctured genus-2 quartic
  curves `y⁴ + a y² + x y + x³ + b x² = 0`, highlighted as open beyond trinomial specializations by
  Corvaja, Lombardo, and Zannier (`arXiv:2411.17930v2`, Dec 2024, eq. (1.1), p. 1) and obstructed
  for direct Baker–Bilu étale-cover descent by Landesman and Poonen (`arXiv:2306.11799v1`, Jun 2023,
  Question 1.1 & Conjecture 1.2).
* `FourTermTorusCurveSUnitSiegelSubexponentialConjecture`:
  Effective sub-exponential `S`-unit height bounds for non-degenerate four-monomial curves
  `a₁ x^{n₁} y^{m₁} + a₂ x^{n₂} y^{m₂} + a₃ x^{n₃} y^{m₃} + a₄ = 0` inside `𝔾_m²` avoiding
  vanishing proper subsums (contrasting with `trinomial_curve_sunit_torus_siegel_subexponential`),
  where finiteness holds unconditionally by Evertse (*Invent. Math.* 75, 1984) while effective
  bounds remain open (Corvaja, Lombardo, and Zannier, `arXiv:2411.17930v2`, Remark 1.5, p. 3).
-/

set_option autoImplicit false

namespace TruthMines.EtaleCoverAndTrinomialCurveSiegel

open scoped Classical Polynomial
open NumberField Polynomial
open TruthMines.NumberFieldSubexponentialAbc
open TruthMines.UniformAbcAndHyperbolicSiegelSubexponential

/-! ## Settled questions -/

/-- **Field-Uniform Chevalley–Weil Étale-Cover Sub-Exponential Siegel Theorem**:
For every algebraic number field `K`, degree bound `m ≥ 1`, finite bad-place set
`T₀ : Finset (FinitePlace K)`, and separable polynomial `P_pun : K[X]` with
`3 ≤ P_pun.natDegree`, there exist `C₀, C₁ > 0` (independent of `S`, `L`, `u`, class numbers, and
regulators) bounding `absoluteLogHeight u` sub-exponentially in `siegelLogConductor S` across all
locally étale extensions `L / K` (`[L : K] ≤ m`, `IsLocallyEtaleOutside K L T₀`) and all
`S_L`-integral `u ∈ L` with `(P_pun.map (algebraMap K L)).eval u ∈ 𝓞_{L, S_L}ˣ`. -/
@[open_question, search_keys "Chevalley Weil" "etale cover" "Bilu method" "Sha 2014" "Cai 2019" "Siegel theorem" "subexponential"]
def ChevalleyWeilEtaleCoverMultipuncturedSiegelSubexponential : Prop :=
  ∀ (K : Type) [Field K] [NumberField K]
    {m : ℕ}, 1 ≤ m →
    ∀ (T₀ : Finset (FinitePlace K)) (P_pun : K[X]),
      P_pun.Separable → 3 ≤ P_pun.natDegree →
      ∃ (C₀ C₁ : ℝ), 0 < C₀ ∧ 0 < C₁ ∧
        ∀ (S : Finset (FinitePlace K))
          (L : Type) [Field L] [NumberField L] [Algebra K L],
          Module.finrank K L ≤ m →
          IsLocallyEtaleOutside K L T₀ →
          ∀ u : L,
            IsSIntegral (liftFinitePlaceSet L S) u →
            IsSUnit (liftFinitePlaceSet L S) ((P_pun.map (algebraMap K L)).eval u) →
            let W₀ := max (siegelLogConductor S) 16
            absoluteLogHeight u ≤ C₀ * Real.exp (C₁ * subexpPsi W₀)

/-- Proof of `ChevalleyWeilEtaleCoverMultipuncturedSiegelSubexponential` from
`chevalley_weil_etale_cover_multipunctured_siegel_subexponential`. -/
theorem chevalleyWeilEtaleCoverMultipuncturedSiegelSubexponential_proved :
    ChevalleyWeilEtaleCoverMultipuncturedSiegelSubexponential :=
  fun _ _ _ {_} hm T₀ P_pun hsep hdeg3 =>
    chevalley_weil_etale_cover_multipunctured_siegel_subexponential hm T₀ P_pun hsep hdeg3

/-- **One-Pole-Branch Class-Number-Free Kummer-Étale Belyi Theorem**:
For every algebraic number field `K`, exponents `q_U ≥ 2`, `q_V ≥ 2` with `5 ≤ q_U + q_V`, and
finite bad-place set `T₀ : Finset (FinitePlace K)`, there exist class-number-free, regulator-free
constants `C₀, C₁ > 0` bounding `max (h_K(U)) (h_K(V))` sub-exponentially in `siegelLogConductor S`
for every `(S ∪ T₀)`-integral solution `(U, V)` to `U + V = 1` with `IsDivisibleOutside q_U T₀ U`
and `IsDivisibleOutside q_V T₀ V`. -/
@[open_question, search_keys "Belyi map" "Kummer etale descent" "fractional S-unit equation" "Darmon Granville" "subexponential"]
def KummerEtaleBelyiOnePoleSubexponential : Prop :=
  ∀ (K : Type) [Field K] [NumberField K]
    {q_U q_V : ℕ}, 2 ≤ q_U → 2 ≤ q_V → 5 ≤ q_U + q_V →
    ∀ (T₀ : Finset (FinitePlace K)),
      ∃ (C₀ C₁ : ℝ), 0 < C₀ ∧ 0 < C₁ ∧
        ∀ (S : Finset (FinitePlace K)) (U V : K),
          U + V = 1 →
          IsSIntegral (S ∪ T₀) U →
          IsSIntegral (S ∪ T₀) V →
          IsDivisibleOutside q_U T₀ U →
          IsDivisibleOutside q_V T₀ V →
          let W₀ := max (siegelLogConductor S) 16
          max (absoluteLogHeight U) (absoluteLogHeight V) ≤
            C₀ * Real.exp (C₁ * subexpPsi W₀)

/-- Proof of `KummerEtaleBelyiOnePoleSubexponential` from
`kummer_etale_belyi_one_pole_subexponential`. -/
theorem kummerEtaleBelyiOnePoleSubexponential_proved :
    KummerEtaleBelyiOnePoleSubexponential :=
  fun _ _ _ {_ _} hqU hqV hsum T₀ =>
    kummer_etale_belyi_one_pole_subexponential hqU hqV hsum T₀

/-- **One-Pole-Branch Corvaja–Lombardo–Zannier Trinomial Curve Sub-Exponential Siegel Theorem**:
For every algebraic number field `K`, exponents `n, r, s, m ≥ 1` with `n * m ≠ r * m + s * n` in
the one-pole Newton-polygon regime `n ≤ r ∨ m ≤ s ∨ r * m + s * n < n * m` satisfying
`2 ≤ q_U`, `2 ≤ q_V`, `5 ≤ q_U + q_V` for `(q_U, q_V) = newtonOnePolePivotDivisors n r s m`, and
nonzero `a₁, a₂, a₃ ∈ K \ {0}`, every `S`-integral point `(x, y) ∈ 𝓞_{K, S}²` on
`a₁ x^n + a₂ x^r y^s + a₃ y^m = 0` satisfies a class-number-free, regulator-free sub-exponential
height bound in `siegelLogConductor S`. -/
@[open_question, search_keys "trinomial algebraic curve" "Corvaja Lombardo Zannier 2024" "Grechuk Wilcox 2023" "Masser Zannier" "Siegel theorem" "subexponential"]
def CorvajaLombardoZannierTrinomialOnePoleSiegelSubexponential : Prop :=
  ∀ (K : Type) [Field K] [NumberField K]
    {n r s m : ℕ}, 1 ≤ n → 1 ≤ r → 1 ≤ s → 1 ≤ m →
    n * m ≠ r * m + s * n →
    (n ≤ r ∨ m ≤ s ∨ r * m + s * n < n * m) →
    2 ≤ (newtonOnePolePivotDivisors n r s m).1 →
    2 ≤ (newtonOnePolePivotDivisors n r s m).2 →
    5 ≤ (newtonOnePolePivotDivisors n r s m).1 + (newtonOnePolePivotDivisors n r s m).2 →
    ∀ {a₁ a₂ a₃ : K}, a₁ ≠ 0 → a₂ ≠ 0 → a₃ ≠ 0 →
      ∃ (C₀ C₁ : ℝ), 0 < C₀ ∧ 0 < C₁ ∧
        ∀ (S : Finset (FinitePlace K)) (x y : K),
          IsSIntegral S x →
          IsSIntegral S y →
          a₁ * x ^ n + a₂ * x ^ r * y ^ s + a₃ * y ^ m = 0 →
          let W₀ := max (siegelLogConductor S) 16
          max (absoluteLogHeight x) (absoluteLogHeight y) ≤
            C₀ * Real.exp (C₁ * subexpPsi W₀)

/-- Proof of `CorvajaLombardoZannierTrinomialOnePoleSiegelSubexponential` from
`corvaja_lombardo_zannier_trinomial_one_pole_siegel_subexponential`. -/
theorem corvajaLombardoZannierTrinomialOnePoleSiegelSubexponential_proved :
    CorvajaLombardoZannierTrinomialOnePoleSiegelSubexponential :=
  fun _ _ _ {_ _ _ _} hn hr hs hm hΔ hreg hqU hqV hsum {_ _ _} ha₁ ha₂ ha₃ =>
    corvaja_lombardo_zannier_trinomial_one_pole_siegel_subexponential
      hn hr hs hm hΔ hreg hqU hqV hsum ha₁ ha₂ ha₃

/-- **Two-Pole-Branch Corvaja–Lombardo–Zannier Trinomial Curve Sub-Exponential Siegel Theorem**:
For every algebraic number field `K`, exponents `1 ≤ r < n` and `1 ≤ s < m` in the convex two-pole
Newton-polygon regime `n * m < r * m + s * n` satisfying
`2 ≤ trinomialPivotDivisorV n 0 r s 0 m ∨ 2 ≤ trinomialPivotDivisorV 0 m r s n 0`, and nonzero
`a₁, a₂, a₃ ∈ K \ {0}`, every `S`-integral point `(x, y) ∈ 𝓞_{K, S}²` on
`a₁ x^n + a₂ x^r y^s + a₃ y^m = 0` satisfies a class-number-free, regulator-free sub-exponential
height bound in `siegelLogConductor S`. -/
@[open_question, search_keys "two-pole trinomial curve" "Corvaja Lombardo Zannier 2024" "Newton polygon" "Siegel theorem" "subexponential"]
def CorvajaLombardoZannierTrinomialTwoPolesSiegelSubexponential : Prop :=
  ∀ (K : Type) [Field K] [NumberField K]
    {n r s m : ℕ}, 1 ≤ r → r < n → 1 ≤ s → s < m →
    n * m < r * m + s * n →
    (2 ≤ trinomialPivotDivisorV n 0 r s 0 m ∨ 2 ≤ trinomialPivotDivisorV 0 m r s n 0) →
    ∀ {a₁ a₂ a₃ : K}, a₁ ≠ 0 → a₂ ≠ 0 → a₃ ≠ 0 →
      ∃ (C₀ C₁ : ℝ), 0 < C₀ ∧ 0 < C₁ ∧
        ∀ (S : Finset (FinitePlace K)) (x y : K),
          IsSIntegral S x →
          IsSIntegral S y →
          a₁ * x ^ n + a₂ * x ^ r * y ^ s + a₃ * y ^ m = 0 →
          let W₀ := max (siegelLogConductor S) 16
          max (absoluteLogHeight x) (absoluteLogHeight y) ≤
            C₀ * Real.exp (C₁ * subexpPsi W₀)

/-- Proof of `CorvajaLombardoZannierTrinomialTwoPolesSiegelSubexponential` from
`corvaja_lombardo_zannier_trinomial_two_poles_siegel_subexponential`. -/
theorem corvajaLombardoZannierTrinomialTwoPolesSiegelSubexponential_proved :
    CorvajaLombardoZannierTrinomialTwoPolesSiegelSubexponential :=
  fun _ _ _ {_ _ _ _} hr hrn hs hsm hconv hqV {_ _ _} ha₁ ha₂ ha₃ =>
    corvaja_lombardo_zannier_trinomial_two_poles_siegel_subexponential
      hr hrn hs hsm hconv hqV ha₁ ha₂ ha₃

/-! ## Open next questions -/

/-- **Effective Sub-Exponential Siegel Bound for General Smooth One-Punctured Genus-2 Quartics**:
Every affine curve `y⁴ + a y² + x y + x³ + b x² = 0` (`a, b ∈ K`) has a single unibranch place at
infinity (`w(x) = 4, w(y) = 3`), and when its affine Jacobian locus is smooth over
`AlgebraicClosure K` its projective normalization is a smooth curve of genus `2` punctured at one
point, so `S`-integral points `(x, y) ∈ 𝓞_{K, S}²` are finite by Siegel's theorem (1929). Beyond
specializations such as `masser_zannier_genus2_one_punctured_quartic_siegel_subexponential`
(`a = 0`) and CM-Jacobian families treated in Corvaja, Lombardo, and Zannier (`arXiv:2411.17930v2`,
Dec 2024, eq. (1.1)), Landesman and Poonen (`arXiv:2306.11799v1`, Jun 2023, Question 1.1 &
Conjecture 1.2) showed that a generic smooth curve of genus `g ≥ 2` with one puncture admits no
finite étale cover dominating a `(≥ 3)`-punctured curve or non-isotrivial elliptic surface,
leaving effective height bounds open. -/
@[open_question, search_keys "one-punctured genus 2 curve" "Corvaja Lombardo Zannier eq 1.1" "Landesman Poonen obstruction" "effective Siegel theorem"]
def GeneralOnePuncturedGenus2QuarticSiegelSubexponentialConjecture : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (a b : K),
    (∀ (x₀ y₀ : AlgebraicClosure K),
      y₀ ^ 4 + algebraMap K (AlgebraicClosure K) a * y₀ ^ 2 + x₀ * y₀ + x₀ ^ 3 +
          algebraMap K (AlgebraicClosure K) b * x₀ ^ 2 = 0 →
        y₀ + 3 * x₀ ^ 2 + 2 * algebraMap K (AlgebraicClosure K) b * x₀ ≠ 0 ∨
          4 * y₀ ^ 3 + 2 * algebraMap K (AlgebraicClosure K) a * y₀ + x₀ ≠ 0) →
    ∃ (C₀ C₁ : ℝ), 0 < C₀ ∧ 0 < C₁ ∧
      ∀ (S : Finset (FinitePlace K)) (x y : K),
        IsSIntegral S x →
        IsSIntegral S y →
        y ^ 4 + a * y ^ 2 + x * y + x ^ 3 + b * x ^ 2 = 0 →
        let W₀ := max (siegelLogConductor S) 16
        max (absoluteLogHeight x) (absoluteLogHeight y) ≤
          C₀ * Real.exp (C₁ * subexpPsi W₀)

/-- **Effective Sub-Exponential Bound for Non-Degenerate Four-Monomial Curves in `𝔾_m²`**:
While `trinomial_curve_sunit_torus_siegel_subexponential` establishes unconditional sub-exponential
bounds for `S`-unit points `(x, y) ∈ (𝓞_{K, S}ˣ)²` on all non-degenerate three-monomial curves in
`𝔾_m²`, adding a fourth monomial `a₁ x^{n₁} y^{m₁} + a₂ x^{n₂} y^{m₂} + a₃ x^{n₃} y^{m₃} + a₄ = 0`
(`n₁ m₂ ≠ n₂ m₁`, `a_i ≠ 0`) with no vanishing two-term subsum yields a locus whose finiteness holds
unconditionally by Evertse's `S`-unit Subspace Theorem (*Invent. Math.* 75, 1984), yet for which
no effective height bound of any form is currently known (Corvaja, Lombardo, and Zannier,
`arXiv:2411.17930v2`, Dec 2024, Remark 1.5, p. 3). -/
@[open_question, search_keys "four-term S-unit equation" "torus curve Gm2" "Corvaja Lombardo Zannier Remark 1.5" "effective Subspace Theorem"]
def FourTermTorusCurveSUnitSiegelSubexponentialConjecture : Prop :=
  ∀ (K : Type) [Field K] [NumberField K]
    {n₁ m₁ n₂ m₂ n₃ m₃ : ℕ},
    n₁ * m₂ ≠ n₂ * m₁ →
    ∀ {a₁ a₂ a₃ a₄ : K}, a₁ ≠ 0 → a₂ ≠ 0 → a₃ ≠ 0 → a₄ ≠ 0 →
      ∃ (C₀ C₁ : ℝ), 0 < C₀ ∧ 0 < C₁ ∧
        ∀ (S : Finset (FinitePlace K)) (x y : K),
          IsSUnit S x →
          IsSUnit S y →
          a₁ * x ^ n₁ * y ^ m₁ + a₂ * x ^ n₂ * y ^ m₂ + a₃ * x ^ n₃ * y ^ m₃ + a₄ = 0 →
          a₁ * x ^ n₁ * y ^ m₁ + a₂ * x ^ n₂ * y ^ m₂ ≠ 0 →
          a₁ * x ^ n₁ * y ^ m₁ + a₃ * x ^ n₃ * y ^ m₃ ≠ 0 →
          a₂ * x ^ n₂ * y ^ m₂ + a₃ * x ^ n₃ * y ^ m₃ ≠ 0 →
          let W₀ := max (siegelLogConductor S) 16
          max (absoluteLogHeight x) (absoluteLogHeight y) ≤
            C₀ * Real.exp (C₁ * subexpPsi W₀)

end TruthMines.EtaleCoverAndTrinomialCurveSiegel
