module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import TruthMines.Core.Analysis.SubexponentialGrowth
public import TruthMines.Core.NumberTheory.NumberFieldHeightsAndSUnits

set_option autoImplicit false

/-!
# Statements: Curve- and Field-Uniform Superelliptic, Hyperelliptic, and Mordell Bounds

Public definitions and claim statements for `TruthMines.Results.SuperellipticAndMordellBounds`.
-/

@[expose] public section

noncomputable section

open TruthMines.Core.Analysis.SubexponentialGrowth (subexpPsi)

namespace TruthMines.SuperellipticAndMordellBounds

open scoped Classical BigOperators Polynomial
open NumberField
open TruthMines.Core
open TruthMines.Core.NumberTheory

/-- Finite places `v` of `K` where at least one coefficient of `f : K[X]` is not `v`-integral
(`1 < v (f.coeff i)`). -/
def polyCoeffPoleSupport {K : Type*} [Field K] [NumberField K] (f : K[X]) :
    Finset (FinitePlace K) :=
  (Finset.range (f.natDegree + 1)).biUnion fun i =>
    if h : f.coeff i = 0 then ∅
    else (sUnitSupport (f.coeff i) h).filter fun v => 1 < v (f.coeff i)

/-- Intrinsic bad finite places of a polynomial-multiplier curve `(f, b)`: places where `f` has a
non-integral coefficient, or where `f.leadingCoeff`, `b`, or `f.discr` fails to be a local unit.
Crucially, `curveBadPlaces f b` is completely independent of the `S`-integral place set `S`. -/
def curveBadPlaces {K : Type*} [Field K] [NumberField K] (f : K[X]) (b : K) :
    Finset (FinitePlace K) :=
  polyCoeffPoleSupport f ∪
    (if ha : f.leadingCoeff = 0 then ∅ else sUnitSupport f.leadingCoeff ha) ∪
    (if hb : b = 0 then ∅ else sUnitSupport b hb) ∪
    (if hd : f.discr = 0 then ∅ else sUnitSupport f.discr hd)

/-- Squarefree product of prime-ideal norms over `curveBadPlaces f b`. -/
def curveRadicalNorm {K : Type*} [Field K] [NumberField K] (f : K[X]) (b : K) : ℝ :=
  ∏ v ∈ curveBadPlaces f b, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)

/-- Intrinsic non-unit finite-place support of a Mordell parameter `k : K`. -/
def paramBadPlaces {K : Type*} [Field K] [NumberField K] (k : K) :
    Finset (FinitePlace K) :=
  if hk : k = 0 then ∅ else sUnitSupport k hk

/-- Squarefree product of prime-ideal norms over `paramBadPlaces k`. -/
def paramRadicalNorm {K : Type*} [Field K] [NumberField K] (k : K) : ℝ :=
  ∏ v ∈ paramBadPlaces k, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)

end TruthMines.SuperellipticAndMordellBounds

namespace TruthMines.Results.SuperellipticAndMordellBounds.Claim

open scoped Polynomial
open NumberField
open TruthMines.Core
open TruthMines.Core.NumberTheory
open TruthMines.SuperellipticAndMordellBounds

/-- **Curve- and Field-Uniform Sub-Exponential Height Bound for General Hyperelliptic Equations**:
For every `d_max : ℕ`, `r ≥ 3`, and `ε > 0`, there exist `C_0, C_1 > 0` depending only on
`d_max, r, ε` such that for every number field `K` with `[K : ℚ] ≤ d_max`, every separable
polynomial `f : K[X]` of degree `r`, every `b ∈ K \ {0}`, every `S : Finset (FinitePlace K)`, and
every `S`-integral solution `(x, y) ∈ K × K` to `f(x) = b y^2`,
`h_K(x) ≤ C_0 ∑ h_K(f.coeff j) + C_0 |D_K|^{m_r + ε} rad_K(f, b)^{m_r - 1 + ε} exp(C_1 ψ(max(r_K(S), 16)))`
where `m_r = 4 r (r - 1) (r - 2)`. -/
def hyperellipticCurveFieldUniformSubexponential : Prop :=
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

/-- **Curve- and Field-Uniform Sub-Exponential Height Bound for General Superelliptic Equations**:
For every `d_max : ℕ`, `m ≥ 3`, `r ≥ 3`, and `ε > 0`, there exist `C_0, C_1 > 0` depending only on
`d_max, m, r, ε` such that for every number field `K` with `[K : ℚ] ≤ d_max`, every separable
polynomial `f : K[X]` of degree `r`, every `b ∈ K \ {0}`, every `S : Finset (FinitePlace K)`, and
every `S`-integral solution `(x, y) ∈ K × K` to `f(x) = b y^m`,
`h_K(x) ≤ C_0 ∑ h_K(f.coeff j) + C_0 |D_K|^{n_{m,r} + ε} rad_K(f, b)^{n_{m,r} - 1 + ε} exp(C_1 ψ(max(r_K(S), 16)))`
where `n_{m,r} = m^2 (m - 1) r (r - 1) (r - 2)`. -/
def superellipticCurveFieldUniformSubexponential : Prop :=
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

/-- **Curve- and Field-Uniform Sub-Exponential Height Bound for Mordell Equations**:
For every `d_max : ℕ` and `ε > 0`, there exist `C_0, C_1 > 0` depending only on `d_max, ε` such
that for every number field `K` with `[K : ℚ] ≤ d_max`, every `k ∈ K \ {0}`, every
`S : Finset (FinitePlace K)`, and every `S`-integral solution `(x, y) ∈ K × K` to `y^2 = x^3 + k`,
`h_K(x) ≤ C_0 h_K(k) + C_0 |D_K|^{24 + ε} rad_K(k)^{23 + ε} exp(C_1 ψ(max(r_K(S), 16)))`. -/
def mordellEquationCurveFieldUniformSubexponential : Prop :=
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

end TruthMines.Results.SuperellipticAndMordellBounds.Claim
