module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Statement for Isometry Groups of Hereditarily Indecomposable Spaces

States Conjecture 8.1 of Ferenczi and Rosendal: the surjective linear isometry
group of every hereditarily indecomposable complex Banach space acts nearly
trivially.
-/

@[expose] public section

namespace TruthMines.Results.HereditarilyIndecomposableIsometries

/-- A complex Banach space is hereditarily indecomposable if it is infinite-dimensional and no
closed subspace is the topological direct sum of two infinite-dimensional closed subspaces. In a
Banach space the sum of two closed subspaces `Y`, `Z` with `Y ⊓ Z = ⊥` is topologically direct
exactly when `Y ⊔ Z` is closed. -/
structure IsHereditarilyIndecomposable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    Prop where
  infinite : ¬ FiniteDimensional ℂ X
  indecomposable : ∀ Y Z : Submodule ℂ X, IsClosed (Y : Set X) → IsClosed (Z : Set X) →
    Disjoint Y Z → IsClosed ((Y ⊔ Z : Submodule ℂ X) : Set X) →
    FiniteDimensional ℂ Y ∨ FiniteDimensional ℂ Z

/-! ## Claims -/

/-- **Main theorem** (the conjecture of Ferenczi and Rosendal). The isometry group of a hereditarily
indecomposable complex Banach space `X` acts nearly trivially on `X`: there is a decomposition
`X = F ⊕ H`, invariant under all surjective linear isometries, with `F` finite-dimensional and `H`
closed, such that every surjective linear isometry of `X` acts on `H` as a unimodular scalar. -/
def Claim.isometryGroup_acts_nearly_trivially.{u_1} : Prop :=
  ∀ {X : Type u_1} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X],
    IsHereditarilyIndecomposable X →
    ∃ F H : Submodule ℂ X, FiniteDimensional ℂ F ∧ IsClosed (H : Set X) ∧ IsCompl F H ∧
      ∀ T : X ≃ₗᵢ[ℂ] X, (∀ x ∈ F, T x ∈ F) ∧ ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x ∈ H, T x = c • x

end TruthMines.Results.HereditarilyIndecomposableIsometries
