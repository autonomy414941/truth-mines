module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TruthMines.Core.Automata.Basic

/-!
# Statements for Avoiding Thresholds of Complete Deterministic Automata

Declares the five headline upper bounds on the one-state avoiding threshold of a complete
deterministic finite automaton on `n = Fintype.card Q` states:
- `Claim.avoiding_strongly_connected`: `n²/2 + n` for strongly connected automata.
- `Claim.avoiding_word_half`: `n²/2 + n` for any avoidable state of any automaton.
- `Claim.avoiding_threshold_half`: `n²/2 + n` for every state of a strongly connected
  synchronizing automaton on at least two states.
- `Claim.avoiding_word`: `2(1 - log 2)n² + 3n + 2` for any avoidable state.
- `Claim.avoiding_threshold`: `2(1 - log 2)n² + 3n + 2` for strongly connected synchronizing
  automata on at least two states.
-/

@[expose] public section

open Finset TruthMines.Core.Automata Real

namespace TruthMines.Results.AvoidingThreshold

/-- An avoidable state of a strongly connected complete deterministic automaton can be avoided
in at most `n²/2 + n` letters. -/
def Claim.avoiding_strongly_connected.{u, v} : Prop :=
  ∀ {Q : Type u} {α : Type v} [Fintype Q] [DecidableEq Q]
    (A : Automaton Q α), A.IsStronglyConnected → ∀ (q : Q),
    (∃ w, q ∉ A.image univ w) →
    ∃ w : List α, q ∉ A.image univ w ∧
      2 * w.length ≤ Fintype.card Q ^ 2 + 2 * Fintype.card Q

/-- In a complete deterministic automaton, any state avoidable from the whole state set is
avoidable in at most `n²/2 + n` letters. -/
def Claim.avoiding_word_half.{u, v} : Prop :=
  ∀ {Q : Type u} {α : Type v} [Fintype Q] [DecidableEq Q]
    (A : Automaton Q α) (q : Q),
    (∃ w, q ∉ A.image univ w) →
    ∃ w : List α, q ∉ A.image univ w ∧
      2 * w.length ≤ Fintype.card Q ^ 2 + 2 * Fintype.card Q

/-- Every state of a strongly connected synchronizing automaton on at least two states has an
avoiding word of length at most `n²/2 + n`. -/
def Claim.avoiding_threshold_half.{u, v} : Prop :=
  ∀ {Q : Type u} {α : Type v} [Fintype Q] [DecidableEq Q]
    (A : Automaton Q α), A.IsSynchronizing → A.IsStronglyConnected →
    2 ≤ Fintype.card Q → ∀ (q : Q),
    ∃ w : List α, q ∉ A.image univ w ∧
      2 * w.length ≤ Fintype.card Q ^ 2 + 2 * Fintype.card Q

/-- Every avoidable state of a complete deterministic automaton on `n` states can be avoided in
at most `2(1 - log 2)n² + 3n + 2` letters. -/
def Claim.avoiding_word.{u, v} : Prop :=
  ∀ {Q : Type u} {α : Type v} [Fintype Q] [DecidableEq Q]
    (A : Automaton Q α) (q : Q),
    (∃ w, q ∉ A.image univ w) →
    ∃ w : List α, q ∉ A.image univ w ∧
      (w.length : ℝ) ≤ 2 * (1 - log 2) * (Fintype.card Q : ℝ) ^ 2 + 3 * Fintype.card Q + 2

/-- In a strongly connected synchronizing automaton with at least two states, the
`2(1 - log 2)n² + 3n + 2` bound holds for every target. -/
def Claim.avoiding_threshold.{u, v} : Prop :=
  ∀ {Q : Type u} {α : Type v} [Fintype Q] [DecidableEq Q]
    (A : Automaton Q α), A.IsSynchronizing → A.IsStronglyConnected →
    2 ≤ Fintype.card Q → ∀ (q : Q),
    ∃ w : List α, q ∉ A.image univ w ∧
      (w.length : ℝ) ≤ 2 * (1 - log 2) * (Fintype.card Q : ℝ) ^ 2 + 3 * Fintype.card Q + 2

end TruthMines.Results.AvoidingThreshold
