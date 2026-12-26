module

public import TruthMines.Results.TransitiveReset.Statement
public import TruthMines.Core.Automata.Basic

/-!
# Statement for Subcubic Synchronization with a Transitive Permutation Group

States the uniform subcubic reset threshold bound `rt(A) = o(n^3)` for every
synchronizing complete deterministic automaton whose permutation letters act
transitively, advancing Araújo, Cameron, and Steinberg, Problem 12.37.
-/

@[expose] public section

open TruthMines.Core.Automata TruthMines.Results.TransitiveReset

namespace TruthMines.Results.SubcubicSynchronization

/-! ## Claims -/

/-- Uniform little-o of `n³` over all synchronizing automata whose
permutation letters generate a transitive group. -/
def Claim.transitive_subcubic.{u, v} : Prop :=
  ∀ (m : ℕ), 0 < m →
    ∃ N : ℕ, ∀ {Q : Type u} {α : Type v} [Fintype Q] [DecidableEq Q] [Nonempty Q]
      (A : Automaton Q α), N ≤ Fintype.card Q → Transitive A → A.IsSynchronizing →
        m * A.resetThreshold ≤ Fintype.card Q ^ 3

end TruthMines.Results.SubcubicSynchronization
