module

public import TruthMines.Core.Automata.Basic
public import Mathlib.Data.Nat.Log

/-!
# Statement for Two-Cycle Reset Threshold Bound

States the subcubic reset threshold bound `rt(A)^4 ≤ 1031^4 * 6400 * n^11 * (log₂ n + 1)`
for every synchronizing complete deterministic automaton having a letter with at most
two directed cycles.
-/

@[expose] public section

open Finset TruthMines.Core.Automata

namespace TruthMines.Results.TwoCycleReset

/-- A nonempty set closed under a particular letter. -/
structure Closed {Q α : Type*} (A : Automaton Q α) (c : α) (X : Finset Q) : Prop where
  nonempty : X.Nonempty
  step : ∀ x ∈ X, A.step x c ∈ X

/-- Every nonempty forward-invariant set contains a cycle, so three
disjoint such sets are precisely the obstruction to this condition. -/
def AtMostTwoCycles {Q α : Type*} (A : Automaton Q α) (c : α) : Prop :=
  ∀ X Y Z : Finset Q, Closed A c X → Closed A c Y → Closed A c Z →
    Disjoint X Y → Disjoint X Z → Disjoint Y Z → False

/-! ## Claims -/

/-- Subcubic reset threshold with at most two cycles of one letter.
Both cycles may have size proportional to the state count. -/
def Claim.two_cycle_reset_bound.{u_1, u_2} : Prop :=
  ∀ {Q : Type u_1} {α : Type u_2} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : Automaton Q α) (c : α),
    AtMostTwoCycles A c → A.IsSynchronizing →
    A.resetThreshold ^ 4 ≤
      1031^4 * 6400 * Fintype.card Q ^ 11 * (Nat.log 2 (Fintype.card Q) + 1)

end TruthMines.Results.TwoCycleReset
