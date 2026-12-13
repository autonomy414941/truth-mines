import TruthMines.Frontier
import TruthMines.SuperellipticAndMordellBounds.SuperellipticAndMordellUniformBounds

/-!
# Named Questions and Frontier for Curve- and Field-Uniform Superelliptic, Hyperelliptic, and Mordell Bounds

This module registers the settled unconditional curve- and field-uniform sub-exponential height
bounds of `TruthMines.SuperellipticAndMordellBounds` alongside the open uniform effective
polynomial-radical / `abc`-strength height question for general superelliptic curves over
bounded-degree number fields.

## Settled Questions

* `HyperellipticCurveFieldUniformSubexponential`:
  Curve- and field-uniform sub-exponential height bound for `S`-integral solutions to general
  hyperelliptic equations `f(x) = b y^2` (`3 ≤ f.natDegree`, `f.Separable`, `b ≠ 0`) across all
  number fields `[K : ℚ] ≤ d_max`.
* `SuperellipticCurveFieldUniformSubexponential`:
  Curve- and field-uniform sub-exponential height bound for `S`-integral solutions to general
  superelliptic equations `f(x) = b y^m` (`3 ≤ m`, `3 ≤ f.natDegree`, `f.Separable`, `b ≠ 0`)
  across all number fields `[K : ℚ] ≤ d_max`.
* `MordellEquationCurveFieldUniformSubexponential`:
  Curve- and field-uniform sub-exponential height bound for `S`-integral solutions to Mordell
  equations `y^2 = x^3 + k` (`k ∈ K \ {0}`, `[K : ℚ] ≤ d_max`) with universal exponents `24 + ε`
  on `|discr K|` and `23 + ε` on `paramRadicalNorm k`.

## Open Next Question in the Vein

* `SuperellipticEffectiveLogarithmicConductorConjecture`:
  Asks whether the polynomial-times-sub-exponential factor
  `|discr K|^{n_{m,r} + ε} * curveRadicalNorm(f, b)^{n_{m,r} - 1 + ε} * exp(C_1 * subexpPsi(max (siegelLogConductor S) 16))`
  bounding the **logarithmic** Weil height `h_K(x)` in `f(x) = b y^m` can be sharpened
  unconditionally to an `abc` / Vojta-strength **linear** bound in the normalized logarithmic
  conductor `(log |discr K| + log (curveRadicalNorm f b)) / [K : ℚ] + siegelLogConductor S`
  (equivalently, polynomial multiplicative Weil height `H_K(x) = exp(h_K(x))`) with exponent `A`
  depending only on `(m, r)` and independent of `d_max` and `|S|`.
-/

set_option autoImplicit false

namespace TruthMines.SuperellipticAndMordellBounds

open scoped Classical BigOperators NumberField Polynomial
open NumberField Polynomial
open TruthMines.NumberFieldSubexponentialAbc
open TruthMines.UniformAbcAndHyperbolicSiegelSubexponential

/-! ## Settled questions -/

/-- **Curve- and Field-Uniform Sub-Exponential Height Bound for General Hyperelliptic Equations**:
For every `d_max : ℕ`, `r ≥ 3`, and `ε > 0`, there exist `C_0, C_1 > 0` depending only on
`d_max, r, ε` such that for every number field `K` with `[K : ℚ] ≤ d_max`, every separable
polynomial `f : K[X]` of degree `r`, every `b ∈ K \ {0}`, every `S : Finset (FinitePlace K)`, and
every `S`-integral solution `(x, y) ∈ K × K` to `f(x) = b y^2`,
`h_K(x) ≤ C_0 ∑ h_K(f.coeff j) + C_0 |D_K|^{m_r + ε} rad_K(f, b)^{m_r - 1 + ε} exp(C_1 ψ(max(r_K(S), 16)))`
where `m_r = 4 r (r - 1) (r - 2)`. -/
@[open_question, search_keys "hyperelliptic equation" "effective Baker bound" "Berczes" "curve uniform" "S-integral points"]
def HyperellipticCurveFieldUniformSubexponential : Prop :=
  ∀ (d_max r : ℕ), 3 ≤ r → ∀ (ε : ℝ), 0 < ε →
    ∃ (C_0 C_1 : ℝ), 0 < C_0 ∧ 0 < C_1 ∧
      ∀ (K : Type) [Field K] [NumberField K],
        Module.finrank ℚ K ≤ d_max →
        ∀ (f : K[X]), f.Separable → f.natDegree = r →
        ∀ (b : K), b ≠ 0 →
        ∀ (S : Finset (FinitePlace K)) (x y : K),
          IsSIntegral S x →
          f.eval x = b * y ^ 2 →
          let m_r : ℕ := 4 * r * (r - 1) * (r - 2)
          absoluteLogHeight x ≤
            C_0 * (∑ j ∈ Finset.range (r + 1), absoluteLogHeight (f.coeff j)) +
              C_0 * |(NumberField.discr K : ℝ)| ^ ((m_r : ℝ) + ε) *
                (curveRadicalNorm f b) ^ (((m_r - 1 : ℕ) : ℝ) + ε) *
                Real.exp (C_1 * subexpPsi (max (siegelLogConductor S) 16))

theorem hyperellipticCurveFieldUniformSubexponential_proved :
    HyperellipticCurveFieldUniformSubexponential := fun d_max r hr _ hε =>
  hyperelliptic_equation_curve_field_uniform_subexponential.{0} d_max r hr hε

/-- **Curve- and Field-Uniform Sub-Exponential Height Bound for General Superelliptic Equations**:
For every `d_max : ℕ`, `m ≥ 3`, `r ≥ 3`, and `ε > 0`, there exist `C_0, C_1 > 0` depending only on
`d_max, m, r, ε` such that for every number field `K` with `[K : ℚ] ≤ d_max`, every separable
polynomial `f : K[X]` of degree `r`, every `b ∈ K \ {0}`, every `S : Finset (FinitePlace K)`, and
every `S`-integral solution `(x, y) ∈ K × K` to `f(x) = b y^m`,
`h_K(x) ≤ C_0 ∑ h_K(f.coeff j) + C_0 |D_K|^{n_{m,r} + ε} rad_K(f, b)^{n_{m,r} - 1 + ε} exp(C_1 ψ(max(r_K(S), 16)))`
where `n_{m,r} = m^2 (m - 1) r (r - 1) (r - 2)`. -/
@[open_question, search_keys "superelliptic equation" "effective Baker bound" "Berczes" "curve uniform" "S-integral points"]
def SuperellipticCurveFieldUniformSubexponential : Prop :=
  ∀ (d_max m r : ℕ), 3 ≤ m → 3 ≤ r → ∀ (ε : ℝ), 0 < ε →
    ∃ (C_0 C_1 : ℝ), 0 < C_0 ∧ 0 < C_1 ∧
      ∀ (K : Type) [Field K] [NumberField K],
        Module.finrank ℚ K ≤ d_max →
        ∀ (f : K[X]), f.Separable → f.natDegree = r →
        ∀ (b : K), b ≠ 0 →
        ∀ (S : Finset (FinitePlace K)) (x y : K),
          IsSIntegral S x →
          f.eval x = b * y ^ m →
          let n_mr : ℕ := m ^ 2 * (m - 1) * r * (r - 1) * (r - 2)
          absoluteLogHeight x ≤
            C_0 * (∑ j ∈ Finset.range (r + 1), absoluteLogHeight (f.coeff j)) +
              C_0 * |(NumberField.discr K : ℝ)| ^ ((n_mr : ℝ) + ε) *
                (curveRadicalNorm f b) ^ (((n_mr - 1 : ℕ) : ℝ) + ε) *
                Real.exp (C_1 * subexpPsi (max (siegelLogConductor S) 16))

theorem superellipticCurveFieldUniformSubexponential_proved :
    SuperellipticCurveFieldUniformSubexponential := fun d_max m r hm hr _ hε =>
  superelliptic_equation_curve_field_uniform_subexponential.{0} d_max m r hm hr hε

/-- **Curve- and Field-Uniform Sub-Exponential Height Bound for Mordell Equations**:
For every `d_max : ℕ` and `ε > 0`, there exist `C_0, C_1 > 0` depending only on `d_max, ε` such
that for every number field `K` with `[K : ℚ] ≤ d_max`, every `k ∈ K \ {0}`, every
`S : Finset (FinitePlace K)`, and every `S`-integral solution `(x, y) ∈ K × K` to `y^2 = x^3 + k`,
`h_K(x) ≤ C_0 h_K(k) + C_0 |D_K|^{24 + ε} rad_K(k)^{23 + ε} exp(C_1 ψ(max(r_K(S), 16)))`. -/
@[open_question, search_keys "Mordell equation" "von Kanel Matschke" "Berczes" "S-integral points" "number field"]
def MordellEquationCurveFieldUniformSubexponential : Prop :=
  ∀ (d_max : ℕ) (ε : ℝ), 0 < ε →
    ∃ (C_0 C_1 : ℝ), 0 < C_0 ∧ 0 < C_1 ∧
      ∀ (K : Type) [Field K] [NumberField K],
        Module.finrank ℚ K ≤ d_max →
        ∀ (k : K), k ≠ 0 →
        ∀ (S : Finset (FinitePlace K)) (x y : K),
          IsSIntegral S x →
          y ^ 2 = x ^ 3 + k →
          absoluteLogHeight x ≤
            C_0 * absoluteLogHeight k +
              C_0 * |(NumberField.discr K : ℝ)| ^ ((24 : ℝ) + ε) *
                (paramRadicalNorm k) ^ ((23 : ℝ) + ε) *
                Real.exp (C_1 * subexpPsi (max (siegelLogConductor S) 16))

theorem mordellEquationCurveFieldUniformSubexponential_proved :
    MordellEquationCurveFieldUniformSubexponential := fun d_max _ hε =>
  mordell_equation_curve_field_uniform_subexponential.{0} d_max hε

/-! ## Open next question -/

/-- **Unconditional `abc` / Vojta-Strength Logarithmic-Conductor Conjecture for Superelliptic Equations**:
Asks whether for every `m ≥ 3` and `r ≥ 3`, there exists a universal exponent `A > 0` depending
**only on `(m, r)`** (independent of `d_max` and `|S|`) such that for every degree bound
`d_max : ℕ`, there exists `C_0 > 0` with
`h_K(x) ≤ C_0 (1 + ∑ h_K(f.coeff j)) + A ((log |discr K| + log rad_K(f, b)) / [K : ℚ] + r_K(S))`
for all `[K : ℚ] ≤ d_max`, separable `f : K[X]` of degree `r`, `b ∈ K \ {0}`, and `S`-integral
`x ∈ K` solving `f(x) = b y^m` (equivalently, bounding the **multiplicative** Weil height
`exp(h_K(x))` polynomially in `(|discr K| * rad_K(f, b) * ∏_{v ∈ S} N(v))^{1 / [K : ℚ]}`). -/
@[open_question, search_keys "superelliptic equation" "effective abc" "Vojta conjecture" "logarithmic conductor" "Hall conjecture" "number field"]
def SuperellipticEffectiveLogarithmicConductorConjecture : Prop :=
  ∀ (m r : ℕ), 3 ≤ m → 3 ≤ r →
    ∃ (A : ℝ), 0 < A ∧
      ∀ (d_max : ℕ),
        ∃ (C_0 : ℝ), 0 < C_0 ∧
          ∀ (K : Type) [Field K] [NumberField K],
            Module.finrank ℚ K ≤ d_max →
            ∀ (f : K[X]), f.Separable → f.natDegree = r →
            ∀ (b : K), b ≠ 0 →
            ∀ (S : Finset (FinitePlace K)) (x y : K),
              IsSIntegral S x →
              f.eval x = b * y ^ m →
              absoluteLogHeight x ≤
                C_0 * (1 + ∑ j ∈ Finset.range (r + 1), absoluteLogHeight (f.coeff j)) +
                  A * ((Real.log |(NumberField.discr K : ℝ)| +
                      Real.log (curveRadicalNorm f b)) /
                    (Module.finrank ℚ K : ℝ) +
                    siegelLogConductor S)

end TruthMines.SuperellipticAndMordellBounds
