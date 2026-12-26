module

public import TruthMines.Results.HybridDensity.Statement

/-!
# Exponential tails for zeros in short intervals of twists

All orders here are those of the completed functions. The center may move
on a power scale in the conductor bound. In particular the estimate at
σ = 1/2 includes the central orders themselves.
-/

@[expose] public section

namespace TruthMines.Results.TwistClusters

open HybridDensity

/-- At least k zeros, with multiplicity, to the right of σ in an interval
of radius h about t. Endpoints of both inequalities are included. -/
def Cluster (f : ℂ → ℂ) (σ t h : ℝ) (k : ℕ) : Prop :=
  ∃ Z : Finset ℂ, (∀ z ∈ Z, f z = 0 ∧ σ ≤ z.re ∧ z.re ≤ 1 ∧ |z.im - t| ≤ h) ∧
    k ≤ ∑ z ∈ Z, analyticOrderNatAt f z

/-- Simultaneous decay in the number of zeros and in their distance from
the critical line, measured in units of 1/log Q. There is no exponent
loss independent of that distance. The range is nonempty for degrees
two and three. -/
def Claim.exponentialTail : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ F : Family d, F.Admissible →
    (∃ A : ℝ, 1 ≤ A ∧ PrimeBound F A) →
    ∀ τ κ : ℝ, 0 ≤ τ → 0 < κ → κ < 2 - (d : ℝ) * (1 + τ) / 2 →
    ∃ c C Q₀ : ℝ, 0 < c ∧ 0 < C ∧ 2 ≤ Q₀ ∧
      ∀ Q : ℝ, Q₀ ≤ Q → ∀ t σ : ℝ, |t| ≤ Q ^ τ → 1 / 2 ≤ σ → σ ≤ 1 →
        ∀ k : ℕ, 1 ≤ k → ∀ S : Finset Twist,
          (∀ x ∈ S, x ∈ F.twists ∧ (x.q : ℝ) ≤ Q ∧
            Cluster (F.Λ x) σ t (min 1 (c * k / Real.log Q)) k) →
          (S.card : ℝ) ≤ C * Q ^ 2 *
            Real.exp (-2 * κ * (σ - 1 / 2) * Real.log Q - c * k)

end TruthMines.Results.TwistClusters
