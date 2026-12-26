module

public import TruthMines.Results.StanleyIdeal.Statement

/-!
# Statement: The Stanley depth of a quotient can exceed that of its ideal by any amount

Specification for `herzog_counterexample`.
-/

@[expose] public section

namespace TruthMines.Results.HerzogComparison

open StanleyIdeal Core.Combinatorics

/-- For every k, some squarefree monomial ideal I satisfies
sdepth(I) + k < sdepth(S/I) in the fine multigrading. -/
def Claim.herzog_counterexample : Prop :=
  ∀ k : ℕ,
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (D : Set (Finset W)) (r : ℕ),
      D.Nonempty ∧ ∅ ∉ D ∧ (∀ s ∈ D, ∀ t, s ⊆ t → t ∈ D) ∧ r ≤ Fintype.card W ∧
      (∃ P, Decomposes D P) ∧
      (∀ P, Decomposes D P → ∃ p ∈ P, p.free.card + k < r) ∧
      ∃ Q, Decomposes Dᶜ Q ∧ ∀ q ∈ Q, r ≤ q.free.card

end TruthMines.Results.HerzogComparison
