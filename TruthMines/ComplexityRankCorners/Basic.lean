module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Complexity rank at most one

The definition of Willett and Yu (*The UCT for C⋆-algebras with finite complexity*, Definition 1.1)
of a unital C⋆-algebra that decomposes over the class of finite-dimensional C⋆-algebras, that is, of
complexity rank at most one (Jaime and Willett, *Complexity rank for C⋆-algebras*).
-/

@[expose] public section

namespace TruthMines.ComplexityRankCorners

/-- A unital C⋆-algebra `A` has *complexity rank at most one* if for every finite `X ⊆ A` and every
`ε > 0` there are finite-dimensional C⋆-subalgebras `C`, `D`, `E` of `A` containing the unit and a
positive contraction `h ∈ E` such that

* `‖[h, x]‖ < ε` for all `x ∈ X`;
* `h x ∈_ε C`, `(1 - h) x ∈_ε D` and `h (1 - h) x ∈_ε E` for all `x ∈ X`;
* `e ∈_ε C` and `e ∈_ε D` for all `e` in the unit ball of `E`.

Positive elements are those of the form `k⋆ k`; a `StarSubalgebra` contains the unit, and a
finite-dimensional one is closed. -/
def ComplexityRankLEOne (A : Type*) [CStarAlgebra A] : Prop :=
  ∀ (X : Finset A) (ε : ℝ), 0 < ε →
    ∃ (C D E : StarSubalgebra ℂ A) (h : A),
      FiniteDimensional ℂ C ∧ FiniteDimensional ℂ D ∧ FiniteDimensional ℂ E ∧
      h ∈ E ∧ (∃ k : A, h = star k * k) ∧ ‖h‖ ≤ 1 ∧
      (∀ x ∈ X, ‖h * x - x * h‖ < ε ∧ (∃ c ∈ C, ‖h * x - c‖ < ε) ∧
        (∃ d ∈ D, ‖(1 - h) * x - d‖ < ε) ∧ ∃ e ∈ E, ‖h * (1 - h) * x - e‖ < ε) ∧
      ∀ e ∈ E, ‖e‖ ≤ 1 → (∃ c ∈ C, ‖e - c‖ < ε) ∧ ∃ d ∈ D, ‖e - d‖ < ε

end TruthMines.ComplexityRankCorners
