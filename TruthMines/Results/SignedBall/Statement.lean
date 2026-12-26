module

public import TruthMines.Core.Combinatorics.SimplicialComplex
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Interval

/-!
# Statement: A signed measure on a triangulated ball

Specification for `signed_ball`, answering Adiprasito's question on interval sums.
-/

@[expose] public section

namespace TruthMines.Results.SignedBall

open Finset Core.Combinatorics
open scoped Classical

/-- A finite constructible simplicial complex satisfying the ball
criterion, with a real weight on each face including the empty one.
Every interval ending at a facet has nonnegative weight but the whole
complex has strictly negative weight. -/
def Claim.signed_ball : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (K : Set (Finset V)) (d : ℕ)
    (ω : Finset V → ℝ),
    Complex K ∧ (∀ f, Facet K f → f.card = d + 1) ∧ Constructible (d + 1) K ∧
    BoundaryIncidence d K ∧
    (∀ f, Facet K f → ∀ g ⊆ f, 0 ≤ ∑ u ∈ Icc g f, ω u) ∧
    (∑ u with u ∈ K, ω u) < 0

end TruthMines.Results.SignedBall
