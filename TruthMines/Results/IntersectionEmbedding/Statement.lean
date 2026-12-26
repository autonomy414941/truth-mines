module

public import Mathlib.Combinatorics.SetFamily.Shatter

/-!
# Statement: No dimension bound for intersection-closed extremal extensions

Specification for `exists_unbounded_extension_cost`, contradicting Theorem 4.4
of Rubinstein and Rubinstein (NeurIPS 2022).
-/

@[expose] public section

namespace TruthMines.Results.IntersectionEmbedding

open Finset

def IntersectionClosed {X : Type} [DecidableEq X] (D : Finset (Finset X)) : Prop :=
  ∀ a ∈ D, ∀ b ∈ D, a ∩ b ∈ D

/-- Every non-full row can be enlarged by one coordinate within the class. -/
def CanGrow {X : Type} [DecidableEq X] [Fintype X] (D : Finset (Finset X)) : Prop :=
  ∀ s ∈ D, s ≠ univ → ∃ x ∉ s, insert x s ∈ D

/-- For every target k, some finite intersection-closed class of VC dimension
at most three has no intersection-closed extension below k that is extremal
or even just admits a single-coordinate step from each proper row toward
the full row. This remains true with arbitrary coordinate flips F in the
intersection condition on the extension. Take F empty for ordinary intersections. -/
def Claim.exists_unbounded_extension_cost : Prop :=
  ∀ k : ℕ,
    ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (C : Finset (Finset Y)),
      IntersectionClosed C ∧ univ ∈ C ∧ C.vcDim ≤ 3 ∧
        ∀ D, C ⊆ D → (CanGrow D ∨ D.card = D.shatterer.card) →
          ∀ F : Finset Y, IntersectionClosed (D.image (symmDiff F)) → k ≤ D.vcDim

end TruthMines.Results.IntersectionEmbedding
