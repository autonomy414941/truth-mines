module

public import TruthMines.Results.RingSpinMoments.Statement.Kelvin

/-! A parallel projective line at a stationary end. -/
@[expose] public noncomputable section
open Filter Matrix
open scoped ContDiff Topology
namespace TruthMines.Results.RingSpinMoments


namespace Kelvin


def radiusSq (p : Point) : ℝ := ∑ i, p i ^ 2

/-- Push-forward of the physical coordinate field by inversion. -/
def frame (i : Axis) (p : Point) : Point :=
  radiusSq p • basis i - (2 * p i) • p

/-- A local representative of a parallel projective spinor. The one-form
α absorbs arbitrary scalar terms in the connection, as well as the
freedom to rescale the section. Only continuity of the chosen
representative at the inversion point is imposed. -/
def ParallelLine (A : Axis → MatFn) : Prop :=
  ∃ (ψ : Point → Vec) (α : Axis → Point → ℂ), ψ 0 ≠ 0 ∧ ContinuousAt ψ 0 ∧
    ∀ᶠ p in 𝓝[≠] (0 : Point), ψ p ≠ 0 ∧ ContDiffAt ℝ 2 ψ p ∧
      ∀ i, DifferentiableAt ℝ (α i) p ∧
        fderiv ℝ ψ p (frame i p) +
          ((value p t) • (value p).mapMatrix (A i)) *ᵥ ψ p = α i p • ψ p

end Kelvin

end TruthMines.Results.RingSpinMoments
