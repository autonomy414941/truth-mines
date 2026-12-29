module

public import TruthMines.Results.BorsukLowDimension.Statement

/-!
# Open Frontier Questions for Four-Dimensional Borsuk Bounds

Settled bounds and proofs live in `Statement.lean` and `Solution.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.BorsukLowDimension

open ThreeContactAdaptiveFrames (Admissible FrameSplits)

/-- **Continuous Three-Contact Adaptive-Frame Conjecture on `H₃(1/3)`**:
Does every compact convex diameter-one body `K ⊆ ℝ⁴` enclosed in `B(0, 1/√3)` and containing the
equilateral boundary contact triangle (`Admissible K`) admit a contact index `k ∈ Fin 3` and a
continuous second-plane angle `θ ∈ ℝ` such that the stronger origin-centered contact-frame property
`FrameSplits K k θ` holds? -/
def EquilateralThreeContactAdaptiveFramesConjecture : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin 4)), Admissible K → ∃ k : Fin 3, ∃ θ : ℝ, FrameSplits K k θ

/-- **Four-Dimensional Borsuk Five-Part Conjecture (`b(4) = 5`, Borsuk 1933; Chalmers 2026)**:
Can every bounded subset `S ⊆ ℝ⁴` of Euclidean diameter at most `1` be covered by `5` subsets of
uniform Euclidean diameter strictly less than `1`? -/
def FourDimensionalBorsukFivePartConjecture : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 4)),
    Bornology.IsBounded S →
    (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1) →
    ∃ (parts : Fin 5 → Set (EuclideanSpace ℝ (Fin 4))) (d : ℝ),
      d < 1 ∧ (S ⊆ ⋃ i, parts i) ∧
      ∀ i, ∀ x ∈ parts i, ∀ y ∈ parts i, dist x y ≤ d

end TruthMines.BorsukLowDimension
