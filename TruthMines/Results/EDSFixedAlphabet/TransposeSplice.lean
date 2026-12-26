module

public import TruthMines.Results.EDSFixedAlphabet.Questions

/-!
# Splicing a transposed prefix to a forward suffix

This module verifies the literal-word conclusion of the two half-layer
estimates. It does not assert those estimates.
-/

@[expose] public section

namespace TruthMines.Results.EDSFixedAlphabet

variable {Q α : Type*}

private theorem run_append (F : α → Q → Option Q) (u v : List α) (x : Option Q) :
    runPartial F (u ++ v) x = runPartial F v (runPartial F u x) :=
  List.foldl_append

private theorem run_none (F : α → Q → Option Q) (w : List α) :
    runPartial F w none = none := by
  induction w with
  | nil => rfl
  | cons a w ih => exact ih

private theorem run_cons_exists (F : α → Q → Option Q) (a : α) (w : List α)
    (x y : Q) :
    runPartial F (a :: w) (some x) = some y ↔
      ∃ z : Q, F a x = some z ∧ runPartial F w (some z) = some y := by
  change runPartial F w (F a x) = some y ↔ _
  cases F a x with
  | none => simp [run_none]
  | some z => simp

private theorem run_snoc_exists (F : α → Q → Option Q) (a : α) (w : List α)
    (x y : Q) :
    runPartial F (w ++ [a]) (some x) = some y ↔
      ∃ z : Q, runPartial F w (some x) = some z ∧ F a z = some y := by
  rw [run_append]
  change (runPartial F w (some x)).bind (F a) = some y ↔ _
  cases runPartial F w (some x) <;> simp

/-- Reversing a word transposes its relation of surviving trajectories. -/
theorem run_reverse_of_transpose (F T : α → Q → Option Q)
    (transpose : ∀ (a : α) (x y : Q), F a x = some y ↔ T a y = some x)
    (w : List α) (x y : Q) :
    runPartial F w (some x) = some y ↔ runPartial T w.reverse (some y) = some x := by
  induction w generalizing x y with
  | nil =>
    change (some x : Option Q) = some y ↔ some y = some x
    exact eq_comm
  | cons a w ih =>
    rw [run_cons_exists, List.reverse_cons, run_snoc_exists]
    constructor
    · rintro ⟨z,hz,hw⟩
      exact ⟨z,(ih z y).mp hw,(transpose a x z).mp hz⟩
    · rintro ⟨z,hw,hz⟩
      exact ⟨z,(transpose a x z).mpr hz,(ih z y).mpr hw⟩

/-- The reverse of a word killing the complement in the transpose
can be followed by a true word killing the chosen set. -/
theorem reverse_splice (F T : α → Q → Option Q)
    (transpose : ∀ (a : α) (x y : Q), F a x = some y ↔ T a y = some x)
    (S : Set Q) (u v : List α)
    (hu : ∀ y : Q, y ∉ S → runPartial T u (some y) = none)
    (hv : ∀ y : Q, y ∈ S → runPartial F v (some y) = none)
    (x : Q) :
    runPartial F (u.reverse ++ v) (some x) = none := by
  rw [run_append]
  cases h : runPartial F u.reverse (some x) with
  | none => exact run_none F v
  | some y =>
    apply hv
    by_contra hn
    have ht := (run_reverse_of_transpose F T transpose u.reverse x y).mp h
    rw [List.reverse_reverse, hu y hn] at ht
    cases ht

end TruthMines.Results.EDSFixedAlphabet
