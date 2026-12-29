module

public import TruthMines.Core.Automata.Basic

/-!
# Permutation letters of a finite automaton

The actual injective-letter subalphabet, forward automaton, and transitivity
condition. These definitions are
shared by the transitive and bounded-orbit synchronization results.
-/

@[expose] public section

open TruthMines.Core.Automata

namespace TruthMines.Core.Automata.PermutationWords

/-- Letters acting injectively on states; these are permutations for a finite state set. -/
abbrev Letter {Q α : Type*} (A : Automaton Q α) :=
  {a : α // Function.Injective (fun x => A.step x a)}

/-- The automaton restricted to the injective-letter subalphabet. -/
def forward {Q α : Type*} (A : Automaton Q α) : Automaton Q (Letter A) :=
  ⟨fun x a => A.step x a.val⟩

/-- Strong connectivity by finite words over the injective-letter subalphabet. -/
def Transitive {Q α : Type*} (A : Automaton Q α) :=
  (forward A).IsStronglyConnected

end TruthMines.Core.Automata.PermutationWords
