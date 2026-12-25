module

public import TruthMines.Core.Automata.Basic

/-!
# Statements for Reset Words of Weakly Monotonic Automata

Declares the exact upper bound `2n - 3` for arbitrary weakly monotonic synchronizing automata
(`Claim.weakly_monotonic_reset_bound`) and binary attainment for every `n ≥ 2`
(`Claim.binary_attainment`).
-/

@[expose] public section

open TruthMines.Core.Automata

namespace TruthMines.Results.WeaklyMonotonic

/-- The order on the state space witnesses weak monotonicity. The alphabet can be arbitrary. -/
def Claim.weakly_monotonic_reset_bound.{u, v} : Prop :=
  ∀ {Q : Type u} {α : Type v} [Fintype Q] [LinearOrder Q] (A : Automaton Q α),
    (∀ a, Monotone (fun x => A.step x a) ∨ Antitone (fun x => A.step x a)) →
    A.IsSynchronizing → A.resetThreshold ≤ 2 * Fintype.card Q - 3

/-- Two letters suffice to attain the upper bound `2n - 3` at every order `n ≥ 2`. -/
def Claim.binary_attainment : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∃ A : Automaton (Fin n) Bool,
      (∀ a, Monotone (fun x => A.step x a) ∨ Antitone (fun x => A.step x a)) ∧
      A.IsSynchronizing ∧ A.resetThreshold = 2 * n - 3

end TruthMines.Results.WeaklyMonotonic
