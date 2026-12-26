module

public import Mathlib.Combinatorics.SetFamily.Shatter

/-!
# Statement: A square-root lower bound for covers by extremal classes

Specification for `extremal_cover_lower_bound`.
-/

@[expose] public section

namespace TruthMines.Results.ExtremalCover

open Finset

/-- For every fixed VC budget k, there are maximal VC-three classes
on B p² coordinates for arbitrarily large p. They have p² distinguished
rows of which any extremal class of VC dimension at most k contains
fewer than A p. In particular any cover requires at least p/A pieces.
Neither disjointness nor containment in the target is required. -/
def Claim.extremal_cover_lower_bound : Prop :=
  ∀ k : ℕ,
    ∃ A B : ℕ, 0 < A ∧ 0 < B ∧ ∀ n : ℕ, ∃ p : ℕ, n ≤ p ∧
      ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (C H : Finset (Finset Y)),
        Fintype.card Y = B * (p * p) ∧ C.vcDim = 3 ∧
        (∀ D, C ⊂ D → 3 < D.vcDim) ∧ H ⊆ C ∧ H.card = p * p ∧
        (∀ D : Finset (Finset Y), D.card = D.shatterer.card → D.vcDim ≤ k →
          (H ∩ D).card < A * p) ∧
        (∀ F : Finset (Finset (Finset Y)), C ⊆ F.biUnion id →
          (∀ D ∈ F, D.card = D.shatterer.card ∧ D.vcDim ≤ k) → p ≤ F.card * A)

end TruthMines.Results.ExtremalCover
