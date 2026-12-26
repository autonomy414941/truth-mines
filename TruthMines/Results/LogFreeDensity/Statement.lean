module

public import TruthMines.Results.HybridDensity.Statement

/-!
# Log-free hybrid zero density

The degree, analytic normalization, and indexing of twists agree with
HybridDensity. The additional assumption is a second moment of the
Euler coefficients and their Dirichlet inverses on prime powers with
logarithmic weights. Its cutoff is the logarithm of the norm.

The reference hybrid estimate is Lemke Oliver and Thorner,
arXiv:1505.03122, Corollary 1.4. Here the base data are fixed and
the conductor and height of the twist share one budget. See also
Pascadi and Thorner, arXiv:2508.14888v3, Theorem 1.5.

The pair correlations use GRH for finite-order Dirichlet characters via
`poleFreeLFunction_ne_zero` in `Analytic.PrimeProgressions.ZeroFree`,
a consequence of the theorem in
`TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Main`.
No zero-location hypothesis on the target family is needed.
-/

@[expose] public section

namespace TruthMines.Results.LogFreeDensity

open HybridDensity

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

end TruthMines.Results.LogFreeDensity
