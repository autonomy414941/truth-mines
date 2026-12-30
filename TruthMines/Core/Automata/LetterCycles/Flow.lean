module

public import TruthMines.Core.Automata.LetterCycles.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Common flow and density of a distinguished letter

Apply an arbitrary word, then repeat the distinguished letter
enough times to enter its cycles. Count the flow between subsets
and compute uniform averages of test indicators around a cycle.
-/

@[expose] public section

open Finset TruthMines.Core.Automata

namespace TruthMines.Core.Automata.LetterCycles

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
    {c : α} {X Y : Finset Q}

def land (A : Automaton Q α) (c : α) (u : List α) (x : Q) :=
  turn A c (A.eval x u) (Fintype.card Q)

/-- Count inputs from X whose image is on Y after the initial part. -/
def flow (A : Automaton Q α) (c : α) (X Y : Finset Q) (u : List α) :=
  #(X.filter fun x => land A c u x ∈ Y)

def density (X F : Finset Q) : ℚ := (#(X ∩ F) : ℚ) / #X

omit [Fintype Q] in
lemma card_meet (X F : Finset Q) :
    (#(X ∩ F) : ℚ) = ∑ x ∈ X, if x ∈ F then (1:ℚ) else 0 := by
  rw [← sum_filter,filter_mem_eq_inter]
  simp

omit [Fintype Q] in
lemma Cycle.indicator (H : Cycle A c X) {x : Q} (hx : x ∈ X) (F : Finset Q) (j : ℕ) :
    (∑ i ∈ range #X, if turn A c x (i+j) ∈ F then (1:ℚ) else 0) =
      #X * density X F := by
  have hp := card_pos.mpr H.nonempty
  simp_rw [Nat.add_comm _ j,turn_add]
  rw [H.sum_turn (H.turn_mem hx j) (fun y => if y ∈ F then (1:ℚ) else 0),← card_meet]
  unfold density
  field_simp

end TruthMines.Core.Automata.LetterCycles
