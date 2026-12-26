module

public import TruthMines.Results.TransitiveReset.Statement
public import TruthMines.Core.Automata.Basic

/-!
# Statement for Subcubic Synchronization with Boundedly Many Permutation Orbits

States the uniform subcubic reset threshold bound `rt(A) = o(n^3)` for every
synchronizing complete deterministic automaton with at most `r` permutation
orbits and fiber size at most `d`.
-/

@[expose] public section

open Finset TruthMines.Core.Automata TruthMines.Results.TransitiveReset

namespace TruthMines.Results.OrbitReset

def Classifies {Q α : Type*} {r : ℕ} (P : Automaton Q α) (o : Q → Fin r) : Prop :=
  ∀ x y, o x = o y ↔ ∃ w, P.eval x w = y

def FewOrbits {Q α : Type*} (A : Automaton Q α) (r : ℕ) : Prop :=
  ∃ o : Q → Fin r, Classifies (forward A) o

def BoundedFibers {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : Automaton Q α) (d : ℕ) : Prop :=
  ∀ (a : α) (y : Q), #(A.preimage {y} [a]) ≤ d

/-! ## Claims -/

/-- For every fixed orbit count and fiber bound, the reset threshold
is `o(n³)`, uniformly over all synchronizing complete deterministic
automata satisfying those bounds, with no alphabet size restriction. -/
def Claim.orbit_subcubic.{u, v} : Prop :=
  ∀ (r d m : ℕ), 0 < m →
    ∃ N : ℕ, ∀ {Q : Type u} {α : Type v} [Fintype Q] [DecidableEq Q] [Nonempty Q]
      (A : Automaton Q α), N ≤ Fintype.card Q → FewOrbits A r → BoundedFibers A d →
        A.IsSynchronizing → m * A.resetThreshold ≤ Fintype.card Q ^ 3

end TruthMines.Results.OrbitReset
