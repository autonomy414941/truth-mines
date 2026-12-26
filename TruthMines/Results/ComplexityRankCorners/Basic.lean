module

public import TruthMines.Results.ComplexityRankCorners.Statement

/-!
# Complexity rank at most one

The definition of Jaime and Willett (*Complexity rank for C⋆-algebras*, Definitions 2.1–2.3) of a
unital C⋆-algebra of complexity rank at most one, and the form of it with unital finite-dimensional
subalgebras (Definition 1.1 there, and Definition 1.1 of Willett and Yu, *The UCT for C⋆-algebras
with finite complexity*).
-/

@[expose] public section

namespace TruthMines.Results.ComplexityRankCorners

variable {A : Type*} [CStarAlgebra A]

/-- The form of the definition with finite-dimensional C⋆-subalgebras `C`, `D`, `E` of `A` containing
the unit of `A`, and with `h ∈ E`. This is equivalent to `ComplexityRankLEOne`, see
`complexityRankLEOne_iff`. A `StarSubalgebra` contains the unit, and a finite-dimensional one is
closed. -/
def DecomposesOverFD (A : Type*) [CStarAlgebra A] : Prop :=
  ∀ (X : Finset A) (ε : ℝ), 0 < ε →
    ∃ (C D E : StarSubalgebra ℂ A) (h : A),
      FiniteDimensional ℂ C ∧ FiniteDimensional ℂ D ∧ FiniteDimensional ℂ E ∧
      h ∈ E ∧ (∃ k : A, h = star k * k) ∧ ‖h‖ ≤ 1 ∧
      (∀ x ∈ X, ‖h * x - x * h‖ < ε ∧ (∃ c ∈ C, ‖h * x - c‖ < ε) ∧
        (∃ d ∈ D, ‖(1 - h) * x - d‖ < ε) ∧ ∃ e ∈ E, ‖h * (1 - h) * x - e‖ < ε) ∧
      ∀ e ∈ E, ‖e‖ ≤ 1 → (∃ c ∈ C, ‖e - c‖ < ε) ∧ ∃ d ∈ D, ‖e - d‖ < ε

end TruthMines.Results.ComplexityRankCorners
