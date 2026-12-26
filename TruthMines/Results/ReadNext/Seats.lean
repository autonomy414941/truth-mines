module

public import TruthMines.Results.ReadNext.Cycle
public import Mathlib.Data.Fintype.Prod

/-!
# A partition into full cycles and individual processes
-/

@[expose] public noncomputable section

namespace TruthMines.Results.ReadNext

open scoped Classical
open Finset Function

abbrev Seat (g d : ℕ) := Fin g × Fin d
abbrev Assignment (P : Type) (g d : ℕ) := Seat g d ↪ P

variable {P : Type} {g d : ℕ} {a b : Seat g d} {i : P}

def after (a : Seat g d) : Seat g d := (a.1,advance a.2)

theorem after_ne (hd : 2 ≤ d) (a : Seat g d) : after a ≠ a :=
  fun eq => advance_ne hd a.2 (congrArg Prod.snd eq)

theorem before (a : Seat g d) : ∃ b, after b = a := by
  obtain ⟨j,h⟩ := predecessor a.2
  exact ⟨(a.1,j),Prod.ext rfl h⟩

def seat (F : Assignment P g d) (i : P) : Option (Seat g d) :=
  if h : ∃ a, F a = i then some h.choose else none

variable {F : Assignment P g d}

theorem seat_spec : seat F i = some a ↔ F a = i := by
  unfold seat
  split
  next h =>
    rw [Option.some.injEq]
    exact ⟨fun he => he ▸ h.choose_spec,fun e => F.injective (h.choose_spec.trans e.symm)⟩
  next h => exact iff_of_false (by simp) fun e => h ⟨a,e⟩

theorem single (hi : seat F i = none) (a : Seat g d) : F a ≠ i := by
  intro eq
  have := seat_spec.mpr eq
  rw [hi] at this
  contradiction

theorem arrange (P : Type) [Fintype P] (d : ℕ) :
    Nonempty (Assignment P (Fintype.card P / d) d) := by
  apply Embedding.nonempty_of_card_le
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  exact Nat.div_mul_le_self _ _

end TruthMines.Results.ReadNext
