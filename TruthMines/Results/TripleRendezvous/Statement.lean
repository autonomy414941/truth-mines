module

public import Mathlib.Data.Nat.Log
public import Mathlib.Basic.Real.Basic
public import TruthMines.Core.Automata.Compression

/-!
# Statements for subquadratic triple rendezvous
-/

@[expose] public section

open TruthMines.Core.Automata Finset

namespace TruthMines.Results.TripleRendezvous


/-- **Subquadratic triple rendezvous.** In any synchronizing automaton with
`n ≥ 3` states there is a word of length at most `74 n √(n (1 + ⌊log₂ n⌋))`
that sends three distinct states to the same state. -/
def Claim.triple_rendezvous_subquadratic.{u, v} : Prop :=
  ∀ {Q : Type u} {α : Type v} [Fintype Q] [DecidableEq Q] (A : Automaton Q α),
    A.IsSynchronizing → 3 ≤ Fintype.card Q →
    ∃ (w : List α) (y : Q), 3 ≤ #{x | A.eval x w = y} ∧
      w.length ^ 2 ≤ 74^2 * Fintype.card Q ^ 3 * (Nat.log 2 (Fintype.card Q) + 1)

/-- A version valid for all state counts `n ≥ 3`, with a uniform linear error
constant depending only on the chosen precision. -/
def Claim.triple_rendezvous_finite.{u, v} : Prop :=
  ∀ (k : ℕ), 0 < k →
    ∃ C : ℕ, ∀ {Q : Type u} {α : Type v} [Fintype Q] [DecidableEq Q] (A : Automaton Q α),
      A.IsSynchronizing → 3 ≤ Fintype.card Q →
      ∃ (w : List α) (y : Q), 3 ≤ #{x | A.eval x w = y} ∧
        12*k*w.length ≤ (k+1)*Fintype.card Q^2 + C*Fintype.card Q

/-- **Triple rendezvous bound.** For every positive `ε`, all sufficiently large
synchronizing automata admit a word of length at most `(1/12 + ε)n²` sending at
least three distinct states to one state. No connectivity or alphabet restriction
is required. -/
def Claim.triple_rendezvous.{u, v} : Prop :=
  ∀ (ε : ℝ), 0 < ε →
    ∃ N : ℕ, ∀ {Q : Type u} {α : Type v} [Fintype Q] [DecidableEq Q] (A : Automaton Q α),
      A.IsSynchronizing → N ≤ Fintype.card Q →
      ∃ (w : List α) (y : Q), 3 ≤ #{x | A.eval x w = y} ∧
        (w.length : ℝ) ≤ (1/12 + ε) * (Fintype.card Q : ℝ)^2

end TruthMines.Results.TripleRendezvous
