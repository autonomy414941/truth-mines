module

public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import TruthMines.Results.NumberFieldSubexponentialAbc.Statement

set_option autoImplicit false

/-!
# Statements: Field-Uniform Sub-Exponential `abc` and Hyperbolic Siegel Bounds

Public definitions and claim statements for `TruthMines.Results.UniformAbcAndHyperbolicSiegelSubexponential`.
-/

@[expose] public section

namespace TruthMines.UniformAbcAndHyperbolicSiegelSubexponential

open scoped BigOperators Polynomial

/-- Canonical sub-exponential growth exponent `Ψ(W) = W * log (log W) / log W`. -/
noncomputable def subexpPsi (W : ℝ) : ℝ :=
  W * Real.log (Real.log W) / Real.log W

/-- Binary homogenization `F_hom(x, y) = ∑_{i=0}^{deg F} c_i x^i y^{deg F - i}` of a univariate
polynomial `F`. -/
noncomputable def homogenizeEval {R : Type*} [CommSemiring R] (F : R[X]) (x y : R) : R :=
  ∑ i ∈ Finset.range (F.natDegree + 1), F.coeff i * x ^ i * y ^ (F.natDegree - i)

end TruthMines.UniformAbcAndHyperbolicSiegelSubexponential

namespace TruthMines.Results.UniformAbcAndHyperbolicSiegelSubexponential.Claim

open scoped Classical NumberField Polynomial
open Polynomial
open NumberField
open TruthMines.Core
open TruthMines.Core.NumberTheory
open TruthMines.NumberFieldSubexponentialAbc
open TruthMines.UniformAbcAndHyperbolicSiegelSubexponential

/-- **Field-Uniform, Discriminant-Polynomial Sub-Exponential `abc` Theorem**:
For every degree bound `d_max : ℕ`, there exists an explicit constant `C > 0` depending **only on
`d_max`** (with zero dependence on class number `h_K` or regulator `R_K`) such that for every
algebraic number field `K : Type` (`[Field K] [NumberField K]`) with `[K : ℚ] ≤ d_max` and every
`x ∈ K \ {0, 1}`, setting `W = max (logarithmicRadical x) 16`,
`absoluteLogHeight x ≤ |discr K| ^ (C / [K : ℚ]) * exp (C * (W * log (log W) / log W))`. -/
def fieldUniformNumberFieldAbcDiscriminantPolynomial : Prop :=
  ∀ d_max : ℕ,
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : Type) [Field K] [NumberField K],
        Module.finrank ℚ K ≤ d_max →
        ∀ x : K, x ≠ 0 → x ≠ 1 →
          let W := max (logarithmicRadical x) 16
          absoluteLogHeight x ≤
            |(NumberField.discr K : ℝ)| ^ (C / (Module.finrank ℚ K : ℝ)) *
              Real.exp (C * (W * Real.log (Real.log W) / Real.log W))

/-- **Unconditional Sub-Exponential Siegel Theorem on `ℙ¹ \ D` (`3 ≤ D.natDegree`)**:
For every algebraic number field `K : Type` (`[Field K] [NumberField K]`) and every separable
polynomial `D : K[X]` with `3 ≤ D.natDegree`, there exist `C₀, C₁ > 0` (independent of `S` and `x`)
such that every `S`-integral `x ∈ K` with `IsSUnit S (D.eval x)` satisfies
`absoluteLogHeight x ≤ C₀ * exp (C₁ * subexpPsi (max (siegelLogConductor S) 16))`. -/
def multipuncturedProjectiveLineSiegelSubexponential : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (D : K[X]),
    D.Separable → 3 ≤ D.natDegree →
    ∃ (C₀ C₁ : ℝ), 0 < C₀ ∧ 0 < C₁ ∧
      ∀ (S : Finset (FinitePlace K)) (x : K),
        IsSIntegral S x →
        IsSUnit S (D.eval x) →
        absoluteLogHeight x ≤
          C₀ * Real.exp (C₁ * subexpPsi (max (siegelLogConductor S) 16))

/-- **Unconditional Sub-Exponential Height Bound for General Thue–Mahler Equations**:
For every algebraic number field `K : Type` (`[Field K] [NumberField K]`) and every separable
polynomial `F : K[X]` with `3 ≤ F.natDegree`, there exist `C₀, C₁ > 0` (independent of `S`, `δ`,
`X`, and `Y`) such that every `S`-integral solution `(X, Y) ∈ K × K` to `homogenizeEval F X Y = δ`
(`δ ≠ 0`) satisfies
`max (absoluteLogHeight X) (absoluteLogHeight Y) ≤ C₀ * (1 + absoluteLogHeight δ) * exp (C₁ * subexpPsi (max (siegelLogConductor S + 2 * absoluteLogHeight δ) 16))`. -/
def thueMahlerSubexponentialHeightBound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (F : K[X]),
    F.Separable → 3 ≤ F.natDegree →
    ∃ (C₀ C₁ : ℝ), 0 < C₀ ∧ 0 < C₁ ∧
      ∀ (S : Finset (FinitePlace K)) {δ : K}, δ ≠ 0 → ∀ (X Y : K),
        IsSIntegral S X →
        IsSIntegral S Y →
        homogenizeEval F X Y = δ →
        max (absoluteLogHeight X) (absoluteLogHeight Y) ≤
          C₀ * (1 + absoluteLogHeight δ) *
            Real.exp (C₁ * subexpPsi (max (siegelLogConductor S + 2 * absoluteLogHeight δ) 16))

/-- **Field-Uniform Sub-Exponential Height Bound for Monic Polynomials of Prescribed Discriminant**:
Across all number fields `K` and splitting extensions `L` with `[L : ℚ] ≤ d_max`, every monic
separable `S`-integral polynomial `P : K[X]` (`3 ≤ P.natDegree`, `P.discr ≠ 0`) splitting over `L`
has all root differences and trace-centered shifted roots bounded sub-exponentially in
`siegelLogConductor S + 2 * absoluteLogHeight P.discr` and polynomially in `|discr L|`. -/
def monicPolynomialDiscriminantSubexponentialBound : Prop :=
  ∀ d_max : ℕ,
    ∃ C : ℝ, 0 < C ∧
      ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L],
        Module.finrank ℚ L ≤ d_max →
        ∀ (S : Finset (FinitePlace K)) (P : K[X]),
          P.Monic → P.Separable → 3 ≤ P.natDegree →
          (∀ i : ℕ, IsSIntegral S (P.coeff i)) →
          P.discr ≠ 0 →
          (P.map (algebraMap K L)).Splits →
          let R := (P.map (algebraMap K L)).roots.toFinset
          let W_L := max ((Module.finrank ℚ K : ℝ) *
            (siegelLogConductor S + 2 * absoluteLogHeight P.discr)) 16
          let B_diff :=
            2 * (Module.finrank ℚ K : ℝ) * absoluteLogHeight P.discr +
              2 * |(NumberField.discr L : ℝ)| ^ (C / (Module.finrank ℚ L : ℝ)) *
                Real.exp (C * subexpPsi W_L)
          (∀ α ∈ R, ∀ β ∈ R, absoluteLogHeight (α - β) ≤ B_diff) ∧
          (∀ α ∈ R,
            absoluteLogHeight (α - (1 / (P.natDegree : L)) * (∑ β ∈ R, β)) ≤
              2 * Real.log (P.natDegree : ℝ) + (P.natDegree : ℝ) * B_diff)

/-- **Unconditional Sub-Exponential Siegel Theorem on General Weierstrass Hyperelliptic Curves**:
For every algebraic number field `K : Type` (`[Field K] [NumberField K]`) and all polynomials
`P, Q : K[X]` such that `P ^ 2 + C 4 * Q` is separable of degree `≥ 3` (all genera `g ≥ 1`, both
odd and even Weierstrass degree), there exist `C₀, C₁ > 0` (independent of `S`, `x`, and `y`) such
that every `S`-integral solution `(x, y)` to `y ^ 2 + P.eval x * y = Q.eval x` satisfies
`max (absoluteLogHeight x) (absoluteLogHeight y) ≤ C₀ * exp (C₁ * subexpPsi (max (siegelLogConductor S) 16))`. -/
def weierstrassHyperellipticSiegelSubexponential : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (P Q : K[X]),
    (P ^ 2 + C (4 : K) * Q).Separable →
    3 ≤ (P ^ 2 + C (4 : K) * Q).natDegree →
    ∃ (C₀ C₁ : ℝ), 0 < C₀ ∧ 0 < C₁ ∧
      ∀ (S : Finset (FinitePlace K)) (x y : K),
        IsSIntegral S x →
        y ^ 2 + P.eval x * y = Q.eval x →
        max (absoluteLogHeight x) (absoluteLogHeight y) ≤
          C₀ * Real.exp (C₁ * subexpPsi (max (siegelLogConductor S) 16))

/-- **Unconditional Sub-Exponential Siegel Theorem on Superelliptic Curves (`y^N = f(x)`, `N ≥ 3`)**:
For every algebraic number field `K : Type` (`[Field K] [NumberField K]`), every `N ≥ 3`, and every
separable polynomial `f : K[X]` with `2 ≤ f.natDegree`, there exist `C₀, C₁ > 0` (independent of
`S`, `x`, and `y`) such that every solution `(x, y)` with `IsSIntegral S x` and `y ^ N = f.eval x`
satisfies
`max (absoluteLogHeight x) (absoluteLogHeight y) ≤ C₀ * exp (C₁ * subexpPsi (max (siegelLogConductor S) 16))`. -/
def superellipticSiegelSubexponential : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N : ℕ),
    3 ≤ N →
    ∀ f : K[X], f.Separable → 2 ≤ f.natDegree →
      ∃ (C₀ C₁ : ℝ), 0 < C₀ ∧ 0 < C₁ ∧
        ∀ (S : Finset (FinitePlace K)) (x y : K),
          IsSIntegral S x →
          y ^ N = f.eval x →
          max (absoluteLogHeight x) (absoluteLogHeight y) ≤
            C₀ * Real.exp (C₁ * subexpPsi (max (siegelLogConductor S) 16))

end TruthMines.Results.UniformAbcAndHyperbolicSiegelSubexponential.Claim
