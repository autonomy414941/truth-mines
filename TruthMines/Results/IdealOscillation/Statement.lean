module

public import TruthMines.Core.Combinatorics.StanleyDecomposition

/-!
# Statement: An ideal whose own Stanley depths fail to stabilize

Specification for `ideal_oscillation`.
-/

@[expose] public section

namespace TruthMines.Results.IdealOscillation

open Core.Combinatorics

/-- On one fixed variable set, a nonzero proper monomial ideal has
finite decompositions at every power. For all sufficiently large k,
its k-th power admits a decomposition with at least d free variables
in each space if and only if k is odd. -/
def Claim.ideal_oscillation : Prop :=
  ∃ (X : Type) (_ : Fintype X) (I : Set (X → ℕ)) (d K : ℕ),
    I.Nonempty ∧ 0 ∉ I ∧ Upper I ∧
    (∀ k : ℕ, ∃ P, Decomposes (ordinary I k) P) ∧
    ∀ k : ℕ, K ≤ k →
      ((∃ P, Decomposes (ordinary I k) P ∧ ∀ p ∈ P, d ≤ p.free.card) ↔
        k%2 = 1)

end TruthMines.Results.IdealOscillation
