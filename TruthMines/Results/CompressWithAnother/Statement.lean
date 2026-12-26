module

public import Mathlib.Analysis.Real.Sqrt
public import TruthMines.Core.Automata.Compression

/-!
# Statements for the compress-with-another threshold
-/

@[expose] public section

open TruthMines.Core.Automata

namespace TruthMines.Results.CompressWithAnother


/-- An explicit bound valid for every size, without unspecified constants. -/
def Claim.compress_with_another_finite.{u, v} : Prop :=
  ∀ {Q : Type u} {α : Type v} [Fintype Q] [DecidableEq Q] {A : Automaton Q α},
    A.IsSynchronizing → A.IsStronglyConnected → 2 ≤ Fintype.card Q →
    ∀ q : Q, ∃ (p : Q) (w : List α), p ≠ q ∧ A.eval p w = A.eval q w ∧
      3*w.length ≤ Fintype.card Q * (Fintype.card Q + 1)

/-- **Compressing a prescribed state with another.** For every positive
`ε`, in all sufficiently large strongly connected synchronizing automata, each
state admits a collision with a different state in at most
`((√1577 - 19)²/2048 + ε)n²` steps. The threshold is uniform over the alphabet. -/
def Claim.compress_with_another_priced.{u, v} : Prop :=
  ∀ (ε : ℝ), 0 < ε →
    ∃ N : ℕ, ∀ {Q : Type u} {α : Type v} [Fintype Q] [DecidableEq Q] (A : Automaton Q α),
      A.IsSynchronizing → A.IsStronglyConnected → N ≤ Fintype.card Q →
      ∀ q : Q, ∃ (p : Q) (w : List α), p ≠ q ∧ A.eval p w = A.eval q w ∧
        (w.length : ℝ) ≤ ((Real.sqrt 1577 - 19)^2/2048 + ε) * (Fintype.card Q : ℝ)^2

/-- **Compressing a prescribed state with another.** In every sufficiently large
strongly connected synchronizing DFA, any specified state can be merged with
a different input state in at most `(0.2051+ε)n²` letters. The choice of
sufficient size is uniform over the automaton and its alphabet. -/
def Claim.compress_with_another_quarter_priced.{u, v} : Prop :=
  ∀ (ε : ℝ), 0 < ε →
    ∃ N : ℕ, ∀ {Q : Type u} {α : Type v} [Fintype Q] [DecidableEq Q] (A : Automaton Q α),
      A.IsSynchronizing → A.IsStronglyConnected → N ≤ Fintype.card Q →
      ∀ q : Q, ∃ (p : Q) (w : List α), p ≠ q ∧ A.eval p w = A.eval q w ∧
        (w.length : ℝ) ≤ (2051/10000 + ε) * (Fintype.card Q : ℝ)^2

/-- The earlier coefficient follows from the improved bound. -/
def Claim.compress_with_another.{u, v} : Prop :=
  ∀ (ε : ℝ), 0 < ε →
    ∃ N : ℕ, ∀ {Q : Type u} {α : Type v} [Fintype Q] [DecidableEq Q] (A : Automaton Q α),
      A.IsSynchronizing → A.IsStronglyConnected → N ≤ Fintype.card Q →
      ∀ q : Q, ∃ (p : Q) (w : List α), p ≠ q ∧ A.eval p w = A.eval q w ∧
        (w.length : ℝ) ≤ (2 - Real.sqrt 3 + ε) * (Fintype.card Q : ℝ)^2

end TruthMines.Results.CompressWithAnother
