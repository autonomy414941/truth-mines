module

public import TruthMines.Core.Automata.Basic

/-!
# A distinguished letter and its directed cycles

Closed sets are nonempty forward-invariant sets. Directed cycles
are their minimal elements. Repeated application of a letter is
the original word evaluation on its repeated copies. These
definitions are shared by the two-cycle and bounded-cycle results.
-/

@[expose] public section

open Finset TruthMines.Core.Automata

namespace TruthMines.Core.Automata.LetterCycles

/-- A nonempty set closed under a particular letter. -/
structure Closed {Q α : Type*} (A : Automaton Q α) (c : α) (X : Finset Q) : Prop where
  nonempty : X.Nonempty
  step : ∀ x ∈ X, A.step x c ∈ X

variable {Q α : Type*}

/-- A directed cycle, specified by its vertex set. -/
structure Cycle (A : Automaton Q α) (c : α) (X : Finset Q) : Prop extends Closed A c X where
  minimal : ∀ Y ⊆ X, Closed A c Y → Y = X

def turn (A : Automaton Q α) (c : α) (x : Q) (t : ℕ) :=
  A.eval x (List.replicate t c)

end TruthMines.Core.Automata.LetterCycles
