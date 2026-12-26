module

public import TruthMines.Results.HybridDensity.Statement.Character
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import Mathlib.NumberTheory.LSeries.Basic

/-!
# A hybrid density estimate for entire admissible Euler products over the rationals

The degree-d analytic setting below uses the inverse polynomial description
of Euler degree, the square moment in its Dirichlet convergence form, and
real Gamma factors in unitary normalization. The fixed-function case is
obtained by taking only the character of conductor one. In the hybrid
case only the conductor, the root number and the Gamma shifts vary besides
the explicit character twist.

For individual degree-two comparisons see Pintz, arXiv:2611.34587,
and C. Cossaboom, arXiv:2609.27715,
§4, especially Theorem 4.2. Here we work with entire completions,
archimedean shifts of real part greater than -1/2, and no fourth moment
assumption. For the simultaneous estimate compare Pascadi and Thorner,
arXiv:2508.14888v3, Theorem 1.3.

The pair correlations use GRH for finite-order Dirichlet characters via
`poleFreeLFunction_ne_zero` in `Analytic.PrimeProgressions.ZeroFree`,
a consequence of the theorem in
`TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Main`.
No zero-location hypothesis on the target family is needed.
-/

@[expose] public section

namespace TruthMines.Results.HybridDensity

open Complex
open scoped ComplexConjugate

/-- Data of a family of twists with a common sequence of finite coefficients.
The set of twists may be restricted, for instance to levels prime to a fixed
integer. The coefficient b is the Dirichlet inverse of a. -/
structure Family (d : ℕ) where
  a : ArithmeticFunction ℂ
  b : ArithmeticFunction ℂ
  twists : Set Twist
  conductor : Twist → ℝ
  shift : Twist → Fin d → ℂ
  root : Twist → ℂ
  Λ : Twist → ℂ → ℂ

/-- Recover the ordinary L-function from its entire completion. The reciprocal
Gamma factors supply the trivial zeros, including at poles of Gamma. -/
noncomputable def Family.L {d : ℕ} (F : Family d) (x : Twist) (s : ℂ) : ℂ :=
  F.Λ x s * (F.conductor x : ℂ) ^ (-s / 2) *
    ∏ j : Fin d, (Gammaℝ (s + F.shift x j))⁻¹

/-- Entire Euler products of bounded local degree. The reciprocal coefficient
condition says precisely that the inverse Euler factors have degree at most d.
Finite order is individual and imposes no uniform bound on the growth constants. -/
structure Family.Admissible {d : ℕ} (F : Family d) : Prop where
  mult : F.a.IsMultiplicative
  invMult : F.b.IsMultiplicative
  inverse : F.a * F.b = 1
  localDegree : ∀ p : ℕ, p.Prime → ∀ k : ℕ, d < k → F.b (p ^ k) = 0
  second : ∀ δ : ℝ, 0 < δ →
    Summable (fun n : ℕ => ‖F.a n‖ ^ 2 / (n : ℝ) ^ (1 + δ))
  level : ∃ A : ℝ, 1 ≤ A ∧ ∀ x ∈ F.twists,
    0 < F.conductor x ∧ F.conductor x ≤ A * (x.q : ℝ) ^ d
  arch : ∃ S : Finset ℂ, ∀ x ∈ F.twists, ∀ j : Fin d,
    F.shift x j ∈ S ∧ -1 / 2 < (F.shift x j).re
  entire : ∀ x ∈ F.twists, Differentiable ℂ (F.Λ x)
  finiteOrder : ∀ x ∈ F.twists, ∃ (b : ℝ) (m : ℕ), 0 < b ∧
    ∀ s : ℂ, ‖F.L x s‖ ≤ Real.exp (b * (1 + ‖s‖) ^ m)
  series : ∀ x ∈ F.twists, ∀ s : ℂ, 1 < s.re →
    LSeriesHasSum (fun n => F.a n * x.χ n) s (F.L x s)
  unit : ∀ x ∈ F.twists, ‖F.root x‖ = 1
  reflection : ∀ x ∈ F.twists, ∀ s : ℂ,
    F.Λ x s = F.root x * conj (F.Λ x (1 - conj s))

/-- The density hypothesis exponent in degree two for σ bounded strictly
above 3/4, and its degree-d analogue, summed over all character levels
and heights in a common budget. A bound on all finite subcollections
counts every zero with its analytic multiplicity. -/
def Claim.hybridDensity : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (F : Family d), F.Admissible →
    ∀ σ₀ ε : ℝ, 3 / 4 < σ₀ → 0 < ε →
      ∃ K : ℝ, 0 < K ∧ ∀ T σ : ℝ, 2 ≤ T → σ₀ ≤ σ → σ ≤ 1 →
        ∀ Z : Finset (Twist × ℂ), (∀ p ∈ Z, p.1 ∈ F.twists ∧
          (p.1.q : ℝ) * (1 + |p.2.im|) ≤ T ∧ σ ≤ p.2.re ∧ p.2.re ≤ 1) →
          (∑ p ∈ Z, (analyticOrderNatAt (F.Λ p.1) p.2 : ℝ)) ≤
            K * T ^ ((d : ℝ) * (1 - σ) + ε)

end TruthMines.Results.HybridDensity
