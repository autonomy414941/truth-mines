module

public import TruthMines.Results.SphericalSlicing.Statement

/-!
# Statement: Uniform coupling from oriented spherical slices

Specification for `endpoint`.
-/

@[expose] public section

open Metric MeasureTheory

noncomputable section

namespace TruthMines.Results.SphericalCoupling

open TruthMines.SphericalSlicing

def Claim.endpoint.{u} : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {d : ℕ}, 2 ≤ d → Module.finrank ℝ X = d+1 →
    ∀ (μ ν : Measure (sphere (0:X) 1)), IsProbabilityMeasure μ → IsProbabilityMeasure ν →
    ∃ γ : Measure ((sphere (0:X) 1) × (sphere (0:X) 1)),
      IsProbabilityMeasure γ ∧ γ.fst = μ ∧ γ.snd = ν ∧
      (∀ t : ℝ, 0 < t → t^d * γ.real {z | t ≤ dist z.1 z.2} ≤
        C^d * SphericalSlicing.sliced μ ν) ∧
      (Odd d → (∫ z, dist z.1 z.2 ^ d ∂γ) ≤ C^d * SphericalSlicing.sliced μ ν)

end TruthMines.Results.SphericalCoupling
