module

public import TruthMines.Results.SwapUpper.Pending

/-!
# Three consequences of the thresholds

Above n marks a fresh data change cannot be planned. Raising
the mark count together with its pending increases needs either
more than 2n marks already or evidence for the worker's own input.
Above 4n marks no new clear is planned.
-/

@[expose] public section

namespace TruthMines.Results.SwapUpper

open Finset Function
open CodedConsensus
  (Bits gap errors gap_self gap_comm gap_triangle gap_change gap_correct mem_errors)

variable {n q l : ℕ} {i j : Fin n} {v d : Fin q}

noncomputable section

variable {B : Book n q l} {a : Input n q} {c c' : Config n q l}
  {u w : Bank n l} {x y : Addr n l} {s : Phase n q l}

def level (c : Config n q l) := count (logical c)

def radius (B : Book n q l) (v : Fin q) (c : Config n q l) :=
  gap (data (logical c)) (B.word v) + pending c .edit

theorem Effect.protect (h : Effect B d c c') (high : n < level c) (v : Fin q) :
    radius B v c' ≤ radius B v c := by
  unfold radius
  cases h with
  | same mem bal => rw [mem,bal]
  | @check u s mem bal close plan =>
    rw [mem,bal]
    have low := close_count (u := logical c) (w := u) (by rwa [gap_comm])
    unfold level at high
    cases plan with
    | more | endRun | less => simp [Phase.cost,kind]
    | change => omega
  | @spend x b mem bal =>
    have eq := bal .edit
    cases x with
    | inl x =>
      simp [kind] at eq
      rcases mem with e|e
      · rw [e]; omega
      rw [e,data_bit]
      have := gap_change (data (logical c)) (B.word v) x b
      omega
    | inr y =>
      have : pending c' .edit = pending c .edit := by cases b <;> simpa [kind] using eq
      rcases mem with e|e <;> simp [e,this]

theorem Effect.authority (h : Effect B d c c') :
    level c' + pending c' .add ≤ level c + pending c .add ∨
    2*n < level c ∨ radius B d c' ≤ 2*n := by
  unfold level
  cases h with
  | same mem bal => left; rw [mem,bal]
  | @check u s mem bal close plan =>
    rw [mem,bal]
    cases plan with
    | endRun | less | change => left; simp [Phase.cost,kind]
    | more promote =>
      right
      rcases promote with high|own
      · left
        have := close_count close
        omega
      right
      unfold radius
      rw [mem]
      have := close_data close
      rw [own,gap_comm] at this
      have := pending_le c' .edit
      omega
  | @spend x b mem bal =>
    left
    have eq := bal .add
    cases x with
    | inl x =>
      rcases mem with e|e <;> simp [e] <;> omega
    | inr y =>
      rcases mem with e|e
      · rw [e]; omega
      rw [e]
      cases b
      · have := count_drop (logical c) y
        omega
      have := count_raise (logical c) y
      simp [kind] at eq
      omega

theorem Effect.no_clear (h : Effect B d c c') (high : 4*n < level c) :
    level c + pending c' .clear ≤ level c' + pending c .clear := by
  unfold level at *
  cases h with
  | same mem bal => rw [mem,bal]
  | @check u s mem bal close plan =>
    have low := close_count (u := logical c) (w := u) (by rwa [gap_comm])
    rw [mem,bal]
    cases plan with
    | endRun | more | change => simp [Phase.cost,kind]
    | less no => exact (no (.inl (by omega))).elim
  | @spend x b mem bal =>
    have eq := bal .clear
    cases x with
    | inl x =>
      rcases mem with e|e <;> simp [e] <;> omega
    | inr y =>
      rcases mem with e|e
      · rw [e]; omega
      rw [e]
      cases b
      · have := count_drop (logical c) y
        simp [kind] at eq
        omega
      have := count_raise (logical c) y
      omega

end

end TruthMines.Results.SwapUpper
