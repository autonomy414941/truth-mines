/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TruthMines.Frontier
import TruthMines.EtaleCoverAndTrinomialCurveSiegel.NewtonTrinomialCurveSiegel

/-!
# Named Questions and Frontier for Sub-Exponential Newton-Polygon Trinomial Curve Siegel Bounds

This module registers the two primary `S`-integral trinomial curve Siegel theorems of
`TruthMines.EtaleCoverAndTrinomialCurveSiegel` together with two open frontier conjectures:

## Settled Questions

* `CorvajaLombardoZannierTrinomialOnePoleSiegelSubexponential`:
  Sub-exponential effective Siegel bound in `siegelLogConductor S` for affine `S`-integral points
  `(x, y) ∈ 𝓞_{K, S}²` on `a₁ x^n + a₂ x^r y^s + a₃ y^m = 0` in the one-pole Newton-polygon regime
  (`n ≤ r ∨ m ≤ s ∨ r m + s n < n m`, `2 ≤ q_U`, `2 ≤ q_V`, `5 ≤ q_U + q_V`), upgrading the
  qualitative Baker-type decidability theorem of Corvaja, Lombardo, and Zannier
  (`arXiv:2411.17930v2`, Dec 2024, Theorem 1.14) and Grechuk, Grechuk, and Wilcox (*J. Number
  Theory* 253, 2023).
* `CorvajaLombardoZannierTrinomialTwoPolesSiegelSubexponential`:
  Sub-exponential effective Siegel bound in `siegelLogConductor S` for affine `S`-integral points
  `(x, y) ∈ 𝓞_{K, S}²` on `a₁ x^n + a₂ x^r y^s + a₃ y^m = 0` in the convex two-pole Newton-polygon
  regime (`1 ≤ r < n`, `1 ≤ s < m`, `n m < r m + s n`) whenever either symmetric pivot divisor
  satisfies `2 ≤ q_V` (even when `q_U = 1`).

## Open Next Questions in the Vein

* `GeneralOnePuncturedGenus2QuarticSiegelSubexponentialConjecture`:
  Effective sub-exponential `S`-integral height bounds for one-punctured geometric genus-2 quartic
  curves `y⁴ + a y² + x y + x³ + b x² = 0` having an ordinary double point at the origin
  (`4 a b ≠ 1`) and smooth elsewhere on the affine locus (`generalOnePuncturedGenus2Quartic_example_nonvacuous`
  certifies non-vacuity on the four-monomial specialization `y⁴ + y² + x y + x³ = 0` over `ℚ`),
  highlighted as open beyond trinomial and CM specializations by Corvaja, Lombardo, and Zannier
  (`arXiv:2411.17930v2`, Dec 2024, eq. (1.1), p. 1) and obstructed for direct Baker–Bilu
  étale-cover descent by Landesman and Poonen (`arXiv:2306.11799v1`, Jun 2023, Question 1.1 &
  Conjecture 1.2).
* `FourTermTorusCurveSUnitSiegelSubexponentialConjecture`:
  Sub-exponential `S`-unit height bounds in `siegelLogConductor S` for general-position
  four-monomial equations `a₁ x^{n₁} y^{m₁} + a₂ x^{n₂} y^{m₂} + a₃ x^{n₃} y^{m₃} + a₄ = 0` inside
  `𝔾_m²` avoiding vanishing proper subsums (Corvaja, Lombardo, and Zannier,
  `arXiv:2411.17930v2`, Dec 2024, pp. 3–4, Remark 1.5).
-/

set_option autoImplicit false

namespace TruthMines.EtaleCoverAndTrinomialCurveSiegel

open scoped Classical Polynomial
open NumberField Polynomial
open TruthMines.NumberFieldSubexponentialAbc
open TruthMines.UniformAbcAndHyperbolicSiegelSubexponential

/-! ## Settled questions -/

/-- **One-Pole-Branch Corvaja–Lombardo–Zannier Trinomial Curve Sub-Exponential Siegel Theorem**:
For every algebraic number field `K`, exponents `n, r, s, m ≥ 1` with `n * m ≠ r * m + s * n` in
the one-pole Newton-polygon regime `n ≤ r ∨ m ≤ s ∨ r * m + s * n < n * m` satisfying
`2 ≤ q_U`, `2 ≤ q_V`, `5 ≤ q_U + q_V` for `(q_U, q_V) = newtonOnePolePivotDivisors n r s m`, and
nonzero `a₁, a₂, a₃ ∈ K \ {0}`, there exist `C₀, C₁ > 0` (independent of `S`, `x`, and `y`) such
that every `S`-integral point `(x, y) ∈ 𝓞_{K, S}²` on `a₁ x^n + a₂ x^r y^s + a₃ y^m = 0` satisfies
`max (h_K(x)) (h_K(y)) ≤ C₀ * exp (C₁ * subexpPsi (max (siegelLogConductor S) 16))`. -/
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
`a₁, a₂, a₃ ∈ K \ {0}`, there exist `C₀, C₁ > 0` (independent of `S`, `x`, and `y`) such that
every `S`-integral point `(x, y) ∈ 𝓞_{K, S}²` on `a₁ x^n + a₂ x^r y^s + a₃ y^m = 0` satisfies
`max (h_K(x)) (h_K(y)) ≤ C₀ * exp (C₁ * subexpPsi (max (siegelLogConductor S) 16))`. -/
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

/-- **Effective Sub-Exponential Siegel Bound for General One-Punctured Genus-2 Quartics**:
Every affine plane quartic `y⁴ + a y² + x y + x³ + b x² = 0` (`a, b ∈ K`) has arithmetic genus `3`,
a unique smooth unibranch place `[1 : 0 : 0]` at infinity (`w(x) = 4, w(y) = 3`), and quadratic
tangent cone `b x² + x y + a y²` at `(0, 0)`. When `4 a b ≠ 1` (so `(0, 0)` is an ordinary double
point) and every other point `(x₀, y₀) ≠ (0, 0)` on the affine curve over `AlgebraicClosure K` is
smooth, its projective normalization is a smooth curve of geometric genus `3 - 1 = 2` punctured at
a single point at infinity, so `S`-integral points `(x, y) ∈ 𝓞_{K, S}²` are finite by Siegel's
theorem (1929). Beyond specializations such as
`masser_zannier_genus2_one_punctured_quartic_siegel_subexponential` (`a = 0, b = 0` rescaled) and
CM-Jacobian families treated in Corvaja, Lombardo, and Zannier (`arXiv:2411.17930v2`, Dec 2024,
eq. (1.1)), Landesman and Poonen (`arXiv:2306.11799v1`, Jun 2023, Question 1.1 & Conjecture 1.2)
showed that a generic smooth curve of genus `g ≥ 2` with one puncture admits no finite étale cover
dominating a `(≥ 3)`-punctured curve or non-isotrivial elliptic surface, leaving effective
sub-exponential height bounds open. -/
@[open_question, search_keys "one-punctured genus 2 curve" "Corvaja Lombardo Zannier eq 1.1" "Landesman Poonen obstruction" "effective Siegel theorem"]
def GeneralOnePuncturedGenus2QuarticSiegelSubexponentialConjecture : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (a b : K),
    4 * a * b ≠ 1 →
    (∀ (x₀ y₀ : AlgebraicClosure K),
      (x₀ ≠ 0 ∨ y₀ ≠ 0) →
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

/-- Non-vacuity witness for `GeneralOnePuncturedGenus2QuarticSiegelSubexponentialConjecture`:
over `K = ℚ`, the genuinely four-monomial (non-trinomial) quartic `y⁴ + y² + x y + x³ = 0`
(`a = 1`, `b = 0`) satisfies both the ordinary-double-point condition `4 * (1 : ℚ) * 0 ≠ 1` at
`(0, 0)` and smoothness at every `(x₀, y₀) ≠ (0, 0)` in `AlgebraicClosure ℚ`. -/
theorem generalOnePuncturedGenus2Quartic_example_nonvacuous :
    4 * (1 : ℚ) * (0 : ℚ) ≠ 1 ∧
      ∀ (x₀ y₀ : AlgebraicClosure ℚ),
        (x₀ ≠ 0 ∨ y₀ ≠ 0) →
        y₀ ^ 4 + algebraMap ℚ (AlgebraicClosure ℚ) (1 : ℚ) * y₀ ^ 2 + x₀ * y₀ + x₀ ^ 3 +
            algebraMap ℚ (AlgebraicClosure ℚ) (0 : ℚ) * x₀ ^ 2 = 0 →
          y₀ + 3 * x₀ ^ 2 + 2 * algebraMap ℚ (AlgebraicClosure ℚ) (0 : ℚ) * x₀ ≠ 0 ∨
            4 * y₀ ^ 3 + 2 * algebraMap ℚ (AlgebraicClosure ℚ) (1 : ℚ) * y₀ + x₀ ≠ 0 := by
  refine ⟨by norm_num, fun x₀ y₀ hne hF => ?_⟩
  simp only [map_one, map_zero, one_mul, zero_mul, add_zero] at hF ⊢
  by_contra hsing
  push Not at hsing
  rcases hsing with ⟨hFx, hFy⟩
  have hx₀ : x₀ = -(4 * y₀ ^ 3 + 2 * y₀) := by linear_combination hFy
  have hy₀_ne : y₀ ≠ 0 := by
    intro hy0
    rcases hne with hx_ne | hy_ne
    · apply hx_ne
      rw [hx₀, hy0]
      ring
    · exact hy_ne hy0
  have hP1 : -64 * y₀ ^ 7 - 96 * y₀ ^ 5 - 48 * y₀ ^ 3 - 3 * y₀ ^ 2 - 8 * y₀ - 1 = 0 := by
    have hmul :
        y₀ ^ 2 * (-64 * y₀ ^ 7 - 96 * y₀ ^ 5 - 48 * y₀ ^ 3 - 3 * y₀ ^ 2 - 8 * y₀ - 1) = 0 := by
      calc
        y₀ ^ 2 * (-64 * y₀ ^ 7 - 96 * y₀ ^ 5 - 48 * y₀ ^ 3 - 3 * y₀ ^ 2 - 8 * y₀ - 1)
          = y₀ ^ 4 + y₀ ^ 2 + (-(4 * y₀ ^ 3 + 2 * y₀)) * y₀ + (-(4 * y₀ ^ 3 + 2 * y₀)) ^ 3 := by
              ring
        _ = 0 := by rw [← hx₀]; linear_combination hF
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hy₀_ne)
  have hP2 : 48 * y₀ ^ 5 + 48 * y₀ ^ 3 + 12 * y₀ + 1 = 0 := by
    have hmul : y₀ * (48 * y₀ ^ 5 + 48 * y₀ ^ 3 + 12 * y₀ + 1) = 0 := by
      calc
        y₀ * (48 * y₀ ^ 5 + 48 * y₀ ^ 3 + 12 * y₀ + 1)
          = y₀ + 3 * (-(4 * y₀ ^ 3 + 2 * y₀)) ^ 2 := by ring
        _ = 0 := by rw [← hx₀]; linear_combination hFx
    exact (mul_eq_zero.mp hmul).resolve_left hy₀_ne
  have h14789 : (14789 : AlgebraicClosure ℚ) = 0 := by
    calc
      (14789 : AlgebraicClosure ℚ)
        = (-388800 * y₀ ^ 4 + 90000 * y₀ ^ 3 - 311040 * y₀ ^ 2 + 72000 * y₀ - 34992) *
            (-64 * y₀ ^ 7 - 96 * y₀ ^ 5 - 48 * y₀ ^ 3 - 3 * y₀ ^ 2 - 8 * y₀ - 1) +
          (-518400 * y₀ ^ 6 + 120000 * y₀ ^ 5 - 673920 * y₀ ^ 4 + 156000 * y₀ ^ 3 -
              254016 * y₀ ^ 2 + 34500 * y₀ - 20203) *
            (48 * y₀ ^ 5 + 48 * y₀ ^ 3 + 12 * y₀ + 1) := by ring
      _ = 0 := by rw [hP1, hP2]; ring
  exact (by norm_num : (14789 : AlgebraicClosure ℚ) ≠ 0) h14789

/-- **Sub-Exponential `S`-Unit Bound for General-Position Four-Monomial Curves in `𝔾_m²`**:
For four-monomial equations `a₁ x^{n₁} y^{m₁} + a₂ x^{n₂} y^{m₂} + a₃ x^{n₃} y^{m₃} + a₄ = 0`
inside `𝔾_m²` whose four exponent vectors `(n₁, m₁), (n₂, m₂), (n₃, m₃), (0, 0)` have no three
collinear (`n₁ m₂ ≠ n₂ m₁`, `n₁ m₃ ≠ n₃ m₁`, `n₂ m₃ ≠ n₃ m₂`, and
`(n₂ - n₁)(m₃ - m₁) ≠ (n₃ - n₁)(m₂ - m₁)`), solutions `(x, y) ∈ (𝓞_{K, S}ˣ)²` avoiding all
vanishing proper subsums are finite by Evertse's `S`-unit Subspace Theorem (*Invent. Math.* 75,
1984). When the four-monomial equation defines an irreducible curve in `𝔾_m²` meeting Bilu's
torus-curve hypotheses, effective Baker–Bilu height bounds hold (with exponential dependence on
`siegelLogConductor S` for general `S`; see Corvaja, Lombardo, and Zannier, `arXiv:2411.17930v2`,
Dec 2024, pp. 3–4 & Remark 1.5), whereas sub-exponential bounds in `siegelLogConductor S` across
all non-degenerate four-monomial loci remain open. -/
@[open_question, search_keys "four-term S-unit equation" "torus curve Gm2" "Corvaja Lombardo Zannier Remark 1.5" "subexponential S-unit bound"]
def FourTermTorusCurveSUnitSiegelSubexponentialConjecture : Prop :=
  ∀ (K : Type) [Field K] [NumberField K]
    {n₁ m₁ n₂ m₂ n₃ m₃ : ℕ},
    n₁ * m₂ ≠ n₂ * m₁ →
    n₁ * m₃ ≠ n₃ * m₁ →
    n₂ * m₃ ≠ n₃ * m₂ →
    ((n₂ : ℤ) - (n₁ : ℤ)) * ((m₃ : ℤ) - (m₁ : ℤ)) ≠
      ((n₃ : ℤ) - (n₁ : ℤ)) * ((m₂ : ℤ) - (m₁ : ℤ)) →
    ∀ {a₁ a₂ a₃ a₄ : K}, a₁ ≠ 0 → a₂ ≠ 0 → a₃ ≠ 0 → a₄ ≠ 0 →
      ∃ (C₀ C₁ : ℝ), 0 < C₀ ∧ 0 < C₁ ∧
        ∀ (S : Finset (FinitePlace K)) (x y : K),
          IsSUnit S x →
          IsSUnit S y →
          a₁ * x ^ n₁ * y ^ m₁ + a₂ * x ^ n₂ * y ^ m₂ + a₃ * x ^ n₃ * y ^ m₃ + a₄ = 0 →
          a₁ * x ^ n₁ * y ^ m₁ + a₂ * x ^ n₂ * y ^ m₂ ≠ 0 →
          a₁ * x ^ n₁ * y ^ m₁ + a₃ * x ^ n₃ * y ^ m₃ ≠ 0 →
          a₂ * x ^ n₂ * y ^ m₂ + a₃ * x ^ n₃ * y ^ m₃ ≠ 0 →
          a₁ * x ^ n₁ * y ^ m₁ + a₄ ≠ 0 →
          a₂ * x ^ n₂ * y ^ m₂ + a₄ ≠ 0 →
          a₃ * x ^ n₃ * y ^ m₃ + a₄ ≠ 0 →
          let W₀ := max (siegelLogConductor S) 16
          max (absoluteLogHeight x) (absoluteLogHeight y) ≤
            C₀ * Real.exp (C₁ * subexpPsi W₀)

end TruthMines.EtaleCoverAndTrinomialCurveSiegel
