module

public import TruthMines.Core.Automata.Basic

/-!
# Slow subsets under word compression

A slow subset has a quadratic cost per lost state. This definition
does not require a probability distribution or an optimal design.
-/

@[expose] public section

open Finset TruthMines.Core.Automata

namespace TruthMines.Core.Automata.MassBalance

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

/-- Losing `h` states costs at least `h*n²/k` letters. -/
def Slow (A : Automaton Q α) (k : ℕ) (S : Finset Q) : Prop :=
  ∀ u : List α, Fintype.card Q ^ 2 * (#S - #(A.image S u)) ≤ k * u.length

end TruthMines.Core.Automata.MassBalance
