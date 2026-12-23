module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Weak complexity rank at most one and real rank zero

The definitions of Jaime and Willett (*Complexity rank for C⋆-algebras*, Definition 1.3) and of Brown
and Pedersen, for unital C⋆-algebras.
-/

@[expose] public section

namespace TruthMines.WeakComplexityRankRealRank

/-- A unital C⋆-algebra `A` has *weak complexity rank at most one* if for every finite `X ⊆ A` and
every `ε > 0` there are finite-dimensional C⋆-subalgebras `C` and `D` of `A` containing the unit
and a positive contraction `h ∈ A` such that `‖[h, x]‖ < ε`, `h x ∈_ε C` and `(1 - h) x ∈_ε D` for
all `x ∈ X`. Positive elements are those of the form `k⋆ k`; a `StarSubalgebra` contains the unit,
and a finite-dimensional one is closed. -/
def WeakComplexityRankLEOne (A : Type*) [CStarAlgebra A] : Prop :=
  ∀ (X : Finset A) (ε : ℝ), 0 < ε →
    ∃ (C D : StarSubalgebra ℂ A) (h : A),
      FiniteDimensional ℂ C ∧ FiniteDimensional ℂ D ∧ (∃ k : A, h = star k * k) ∧ ‖h‖ ≤ 1 ∧
        ∀ x ∈ X, ‖h * x - x * h‖ < ε ∧ (∃ c ∈ C, ‖h * x - c‖ < ε) ∧
          ∃ d ∈ D, ‖(1 - h) * x - d‖ < ε

/-- A unital C⋆-algebra has *real rank zero* if every self-adjoint element is a norm limit of
self-adjoint elements with finite spectrum. -/
def RealRankZero (A : Type*) [CStarAlgebra A] : Prop :=
  ∀ a : A, IsSelfAdjoint a → ∀ ε : ℝ, 0 < ε →
    ∃ b : A, IsSelfAdjoint b ∧ (spectrum ℂ b).Finite ∧ ‖a - b‖ < ε

end TruthMines.WeakComplexityRankRealRank
