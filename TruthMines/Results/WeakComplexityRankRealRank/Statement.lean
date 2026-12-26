module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Statements for Weak Complexity Rank at Most One vs Real Rank Zero

Declares `WeakComplexityRankLEOne` (Jaime–Willett, Definition 1.3),
`RealRankZero` (Brown–Pedersen), and `Claim.exists_weakComplexityRankLEOne_not_realRankZero`.
-/

@[expose] public section

namespace TruthMines.Results.WeakComplexityRankRealRank

/-- A unital C⋆-algebra `A` has *weak complexity rank at most one* if for every finite `X ⊆ A` and
every `ε > 0` there are finite-dimensional C⋆-subalgebras `C` and `D` of `A` containing the unit
and a positive contraction `h ∈ A` such that `‖[h, x]‖ < ε`, `h x ∈_ε C` and `(1 - h) x ∈_ε D` for
all `x ∈ X`. -/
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

/-- Weak complexity rank at most one does not imply real rank zero, not even for separable
unital C⋆-algebras. -/
def Claim.exists_weakComplexityRankLEOne_not_realRankZero : Prop :=
  ∃ (A : Type) (_ : CStarAlgebra A), TopologicalSpace.SeparableSpace A ∧
    WeakComplexityRankLEOne A ∧ ¬ RealRankZero A

end TruthMines.Results.WeakComplexityRankRealRank
