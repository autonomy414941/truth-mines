import TruthMines.BinarySinkReset.Tail
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.Rev

/-!
# Eight control states and a corridor

A exchanges the entrance with 0, swaps 2 and 6, and cycles through 4,
7 and all the corridor positions in order. B acts by (0 3 2 1)(4 5 7 6)
on the control states and reverses the corridor.
-/

open Function TruthMines.CernyCubicResetBound

namespace TruthMines.BinarySinkReset

abbrev Place (m : ℕ) := Fin 8 ⊕ Fin (m+1)
abbrev Slot (m : ℕ) := Option (Place m)

variable {m : ℕ}

def core (i : Fin 8) : Slot m := some (.inl i)
def track (i : Fin (m+1)) : Slot m := some (.inr i)

def shift : Slot m → Slot m
  | none => core 0
  | some (.inl i) => match i.val with
    | 0 => none
    | 2 => core 6
    | 4 => core 7
    | 6 => core 2
    | 7 => track 0
    | _ => core i
  | some (.inr i) => if h : i.val < m then track ⟨i.val+1,by omega⟩ else core 4

def back : Slot m → Slot m
  | none => core 0
  | some (.inl i) => match i.val with
    | 0 => none
    | 2 => core 6
    | 4 => track (Fin.last m)
    | 6 => core 2
    | 7 => core 4
    | _ => core i
  | some (.inr i) => if i.val = 0 then core 7 else track ⟨i.val-1,by omega⟩

lemma back_shift (x : Slot m) : back (shift x) = x := by
  rcases x with _|i|i
  · rfl
  · fin_cases i <;> rfl
  rw [shift]
  split
  · simp [back,track]
  · have hi : Fin.last m = i := Fin.ext (by simp; omega)
    exact congrArg track hi

def turn : Slot m → Slot m
  | none => none
  | some (.inl i) => match i.val with
    | 0 => core 3
    | 1 => core 0
    | 2 => core 1
    | 3 => core 2
    | 4 => core 5
    | 5 => core 7
    | 6 => core 4
    | _ => core 6
  | some (.inr i) => track i.rev

lemma turn_four (x : Slot m) : turn (turn (turn (turn x))) = x := by
  rcases x with _|i|i
  · rfl
  · fin_cases i <;> rfl
  simp [turn,track]

lemma turn_inj : Injective (turn (m := m)) :=
  LeftInverse.injective (f := turn) (g := fun x => turn (turn (turn x))) turn_four

def engine (m : ℕ) : Body (Place m) where
  step x b := if b then turn x else shift x
  inj b := by
    cases b
    · exact LeftInverse.injective (f := shift) (g := back) back_shift
    exact turn_inj
  fixed := rfl
  fourth := turn_four

lemma track_shift (i : Fin (m+1)) (h : i.val < m) :
    (engine m).step (track i) false = track ⟨i.val+1,by omega⟩ := by
  simp [engine,shift,track,h]

lemma track_turn (i : Fin (m+1)) : (engine m).step (track i) true = track i.rev := rfl

end TruthMines.BinarySinkReset
