module

public import Mathlib.Basic.Real.Basic
public import TruthMines.Core.Automata.Compression

/-!
# Statements for subquadratic four-state rendezvous
-/

@[expose] public section

open Finset TruthMines.Core.Automata

namespace TruthMines.Results.FourRendezvous


/-- Finite form with an auxiliary integer scale. -/
def Claim.four_rendezvous_at_scale.{u, v} : Prop :=
  ∀ {Q : Type u} {α : Type v} [Fintype Q] [DecidableEq Q]
    (A : Automaton Q α), A.IsSynchronizing → 4 ≤ Fintype.card Q →
    ∀ {N : ℕ}, 2^60 ≤ N → Fintype.card Q ≤ N^32 →
    ∃ (w : List α) (y : Q), 4 ≤ #{x | A.eval x w = y} ∧ w.length ≤ 2048*N^63

/-- The four-state rendezvous time is `O(n^(63/32))` uniformly over
complete deterministic synchronizing automata. -/
def Claim.four_rendezvous_subquadratic.{u, v} : Prop :=
  ∃ C : ℕ, ∀ {Q : Type u} {α : Type v} [Fintype Q] [DecidableEq Q] (A : Automaton Q α),
    A.IsSynchronizing → 4 ≤ Fintype.card Q →
    ∃ (w : List α) (y : Q), 4 ≤ #{x | A.eval x w = y} ∧
      w.length^32 ≤ C * Fintype.card Q^63

/-- For every positive integer precision parameter the additional cost
is bounded by a constant times the state count. -/
def Claim.four_rendezvous_finite.{u, v} : Prop :=
  ∀ (k : ℕ), 0 < k →
    ∃ C : ℕ, ∀ {Q : Type u} {α : Type v} [Fintype Q] [DecidableEq Q] (A : Automaton Q α),
      A.IsSynchronizing → 4 ≤ Fintype.card Q →
      ∃ (w : List α) (y : Q), 4 ≤ #{x | A.eval x w = y} ∧
        18*k*w.length ≤ (4*k+5)*Fintype.card Q^2 + C*Fintype.card Q

/-- **Four-state rendezvous bound.** For every positive `ε`, all sufficiently
large synchronizing automata admit a word of length at most `(2/9 + ε)n²`
sending some four distinct states to the same state. There is no connectivity
or alphabet restriction. -/
def Claim.four_rendezvous.{u, v} : Prop :=
  ∀ (ε : ℝ), 0 < ε →
    ∃ N : ℕ, ∀ {Q : Type u} {α : Type v} [Fintype Q] [DecidableEq Q] (A : Automaton Q α),
      A.IsSynchronizing → N ≤ Fintype.card Q →
      ∃ (w : List α) (y : Q), 4 ≤ #{x | A.eval x w = y} ∧
        (w.length : ℝ) ≤ (2/9+ε)*(Fintype.card Q : ℝ)^2

end TruthMines.Results.FourRendezvous
