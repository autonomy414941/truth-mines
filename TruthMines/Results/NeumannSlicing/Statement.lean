module

public import TruthMines.Results.NeumannCount.Statement
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# Statements for Universal Neumann Counting Bounds by Slicing

Defines `ManyBelow`, `slicingFraction`, `overlapRatio`, and `momentFraction`, and states
the slicing and second-moment variational Neumann counting lower bounds together with
dimension evaluations and comparisons against Kröger's bound.
-/

@[expose] public noncomputable section

open MeasureTheory Metric
open scoped Real ContDiff

namespace TruthMines.Results.NeumannSlicing

open NeumannCount

/-- There are `k+1` smooth functions on `Ω` such that every nonzero combination has
positive mass and Dirichlet energy strictly below `Λ` times its mass. For an open set with
discrete Neumann spectrum this says that at least `k+1` eigenvalues, with multiplicity,
lie strictly below `Λ`. -/
def ManyBelow {d : ℕ} (Ω : Set (Space d)) (Λ : ℝ) (k : ℕ) : Prop :=
  ∃ f : Fin (k+1) → Space d → ℂ, (∀ i, ContDiff ℝ ∞ (f i)) ∧
    ∀ c : Fin (k+1) → ℂ, c ≠ 0 →
      let u := fun x => ∑ i, c i * f i x
      IntegrableOn (fun x => ‖u x‖^2) Ω ∧
      (∀ j : Fin d, IntegrableOn
        (fun x => ‖fderiv ℝ u x (EuclideanSpace.single j 1)‖^2) Ω) ∧
      0 < (∫ x in Ω, ‖u x‖^2) ∧
      (∫ x in Ω, ∑ j : Fin d, ‖fderiv ℝ u x (EuclideanSpace.single j 1)‖^2) <
        Λ * ∫ x in Ω, ‖u x‖^2

/-- Fraction of the Weyl term in dimension `d`: `4 ω_{d-1} / ((d+1) ω_d)`. -/
def slicingFraction (d : ℕ) : ℝ := 4 * ballMass (d-1) 1 / ((d+1) * ballMass d 1)

/-- Bound for the ratio between a shifted overlap and the ball. -/
def overlapRatio : ℝ := 1293 / 1000

/-- Fraction of the Weyl term in dimension `d`:
`2π ω_{d-1} √(d+3) / ((d+1) √(12 C) ω_d)` with `C = overlapRatio`. -/
def momentFraction (d : ℕ) : ℝ :=
  2 * π * ballMass (d-1) 1 * √((d:ℝ) + 3) / ((d + 1) * √(12 * overlapRatio) * ballMass d 1)

/-! ## Claims -/

/-- **Neumann counting bound by slicing.** Let `Ω` be a bounded measurable set in
dimension `d ≥ 2` and `Λ > 0`. Every integer `k` strictly below `slicingFraction d` times
the Weyl term admits `k+1` smooth functions on `Ω` spanning a space of energy below `Λ`. -/
def Claim.neumann_slicing : Prop :=
  ∀ {d k : ℕ}, 2 ≤ d → ∀ {Ω : Set (Space d)}, MeasurableSet Ω →
    Bornology.IsBounded Ω → ∀ {Λ : ℝ}, 0 < Λ →
    (k : ℝ) < slicingFraction d *
      (volume.real Ω * volume.real (Metric.ball (0 : Space d) 1) * (√Λ / (2*π))^d) →
    ManyBelow Ω Λ k

def Claim.slicingFraction_two : Prop :=
  slicingFraction 2 = 8 / (3 * π)

def Claim.slicingFraction_three : Prop :=
  slicingFraction 3 = 3 / 4

/-- The slicing fraction exceeds Kröger's fraction in every dimension. -/
def Claim.kroger_lt_slicingFraction : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → 2 / ((d:ℝ) + 2) < slicingFraction d

/-- Planar form. By min-max, the eigenvalues `0 = μ₀ ≤ μ₁ ≤ …` of a bounded open set with
discrete Neumann spectrum satisfy `μ_k |Ω| ≤ (3π²/2) k`. Kröger's bound is `8πk`, and `4πk` is conjectured. -/
def Claim.neumann_planar : Prop :=
  ∀ {k : ℕ} {Ω : Set (Space 2)}, MeasurableSet Ω →
    Bornology.IsBounded Ω → ∀ {Λ : ℝ}, 0 < Λ →
    (3 * π^2 / 2) * k < Λ * volume.real Ω → ManyBelow Ω Λ k

/-- **Neumann counting bound from the second moment.** Let `Ω` be a bounded measurable set in
dimension `d ≥ 2` and `Λ > 0`. Every integer `k` strictly below `momentFraction d` times the
Weyl term admits `k+1` smooth functions on `Ω` spanning a space of energy below `Λ`. -/
def Claim.neumann_moment : Prop :=
  ∀ {d k : ℕ}, 2 ≤ d → ∀ {Ω : Set (Space d)}, MeasurableSet Ω →
    Bornology.IsBounded Ω → ∀ {Λ : ℝ}, 0 < Λ →
    (k : ℝ) < momentFraction d *
      (volume.real Ω * volume.real (Metric.ball (0 : Space d) 1) * (√Λ / (2*π))^d) →
    ManyBelow Ω Λ k

/-- The fraction is bounded below uniformly in the dimension. -/
def Claim.uniform_le_momentFraction : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → 159/250 ≤ momentFraction d

/-- From dimension four on the new fraction exceeds that of `neumann_slicing`. -/
def Claim.slicing_lt_moment : Prop :=
  ∀ {d : ℕ}, 4 ≤ d → slicingFraction d < momentFraction d

/-- **Neumann counting bound, uniform in the dimension.** Let `Ω` be a bounded measurable
set in dimension `d ≥ 2` and `Λ > 0`. Every integer `k` strictly below `159/250` of the Weyl
term admits `k+1` smooth functions on `Ω` spanning a space of energy below `Λ`. -/
def Claim.neumann_uniform : Prop :=
  ∀ {d k : ℕ}, 2 ≤ d → ∀ {Ω : Set (Space d)}, MeasurableSet Ω →
    Bornology.IsBounded Ω → ∀ {Λ : ℝ}, 0 < Λ →
    (k : ℝ) < 159/250 *
      (volume.real Ω * volume.real (Metric.ball (0 : Space d) 1) * (√Λ / (2*π))^d) →
    ManyBelow Ω Λ k

end TruthMines.Results.NeumannSlicing
