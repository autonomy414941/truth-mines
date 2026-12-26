module

public import Mathlib.Data.Nat.Log
public import TruthMines.Core.Automata.Compression

/-!
# Statements for k-set rendezvous bounds
-/

@[expose] public section

open TruthMines.Core.Automata Finset

namespace TruthMines.Results.SetRendezvous


/-- **Improved k-set rendezvous slope.** For every synchronizing automaton
on `n` states and every `3 ≤ k ≤ n`, some k states merge within
`49 k n² / 300 + k n (k+71) / 6` steps plus the subquadratic triple cost.
In particular the slope for `k = o(n)` is at most `49/300`. -/
def Claim.set_rendezvous_below_one_sixth.{u, v} : Prop :=
  ∀ {Q : Type u} {α : Type v} [Fintype Q] [DecidableEq Q]
    {A : Automaton Q α}, A.IsSynchronizing → ∀ {k : ℕ},
    3 ≤ k → k ≤ Fintype.card Q →
    ∃ (w : List α) (y : Q) (b : ℕ), k ≤ #{q | A.eval q w = y} ∧
      300*w.length ≤ k * Fintype.card Q * (49*Fintype.card Q + 50*k + 3550) + 300*b ∧
      b^2 ≤ 74^2 * Fintype.card Q ^ 3 * (Nat.log 2 (Fintype.card Q) + 1)

/-- Every synchronizing automaton on `n` states has a word of length at most
`k n (n + k + 5) / 6` sending at least `k` distinct states to the same state. -/
def Claim.set_rendezvous.{u, v} : Prop :=
  ∀ {Q : Type u} {α : Type v} [Fintype Q] [DecidableEq Q]
    {A : Automaton Q α}, A.IsSynchronizing → ∀ {k : ℕ},
    3 ≤ k → k ≤ Fintype.card Q →
    ∃ (w : List α) (x : Q), 6*w.length ≤ k * Fintype.card Q * (Fintype.card Q + k + 5) ∧
      k ≤ #{q | A.eval q w = x}

end TruthMines.Results.SetRendezvous
