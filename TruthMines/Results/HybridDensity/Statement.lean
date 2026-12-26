module

public import TruthMines.Results.HybridDensity.Statement.Character
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import Mathlib.NumberTheory.LSeries.Basic

/-!
# Log-free hybrid zero density for entire Euler products over the rationals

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
arXiv:2508.14888v3, Theorems 1.3 and 1.5, and Lemke Oliver and Thorner,
arXiv:1505.03122, Corollary 1.4. Here the base data are fixed and
the conductor and height of the twist share one budget.

We require a second moment of both the Euler coefficients and their
Dirichlet inverses on prime powers with logarithmic weights.
Its cutoff is the logarithm of the norm.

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

/-- The normalized contribution of a positive prime power to the
second moment, before the logarithmic weight. -/
noncomputable def mass {d : ℕ} (F : Family d) (p k : ℕ) : ℝ :=
  (‖F.a (p ^ k)‖ ^ 2 + ‖F.b (p ^ k)‖ ^ 2) / (p : ℝ) ^ k

/-- An upper bound linear in log x for the sum over prime powers up to x.
Finite subsums give the same condition since all terms are nonnegative. -/
def PrimeBound {d : ℕ} (F : Family d) (A : ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ S : Finset (ℕ × ℕ),
    (∀ i ∈ S, i.1.Prime ∧ 1 ≤ i.2 ∧ Real.log ((i.1 : ℝ) ^ i.2) ≤ R) →
    (∑ i ∈ S, mass F i.1 i.2 * Real.log ((i.1 : ℝ) ^ i.2)) ≤ A * R

/-- The loss in the exponent is proportional to 1 - σ uniformly up
to the edge. In particular the count at distance H / log T from
the edge is bounded independently of T for each fixed H. -/
def Claim.logFreeDensity : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (F : Family d), F.Admissible →
    (∃ A : ℝ, 1 ≤ A ∧ PrimeBound F A) →
    ∀ σ₀ ε : ℝ, 3 / 4 < σ₀ → 0 < ε →
      ∃ K : ℝ, 0 < K ∧ ∀ T σ : ℝ, 2 ≤ T → σ₀ ≤ σ → σ ≤ 1 →
        ∀ Z : Finset (Twist × ℂ), (∀ p ∈ Z, p.1 ∈ F.twists ∧
          (p.1.q : ℝ) * (1 + |p.2.im|) ≤ T ∧ σ ≤ p.2.re ∧ p.2.re ≤ 1) →
          (∑ p ∈ Z, (analyticOrderNatAt (F.Λ p.1) p.2 : ℝ)) ≤
            K * T ^ (((d : ℝ) + ε) * (1 - σ))

end TruthMines.Results.HybridDensity
