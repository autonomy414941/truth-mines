module

public import TruthMines.Results.ReadNext.Seats

/-!
# The first signal forces a repeated source in every full group
-/

@[expose] public noncomputable section

namespace TruthMines.Results.ReadNext

open scoped Classical
open Finset Function

abbrev Bell (P : Type) (g d : ℕ) := Seat g d → Option P

variable {P : Type} {g d : ℕ} {a b : Seat g d} {i j : P}
  {F : Assignment P g d} {y : Bell P g d}

def choice (F : Assignment P g d) (y : Bell P g d) (a : Seat g d) : P :=
  if y (after a) = none then F a else F (after a)

def sound (F : Assignment P g d) (y : Bell P g d) (a : Seat g d) : Bell P g d :=
  update y a (some (choice F y a))

def Leader (F : Assignment P g d) (y : Bell P g d) (u : Fin g) : Prop :=
  (∀ a : Seat g d, a.1 = u → y a = none) ∨ ∃ b : Seat g d, b.1 = u ∧
    y (after b) = some (F (after b)) ∧ (y b = none ∨ y b = some (F (after b)))

theorem keep (F : Assignment P g d) (e : y a = none) (h : y b = some i) :
    sound F y a b = some i := by
  have ne : b ≠ a := by rintro rfl; rw [e] at h; contradiction
  rw [sound,update_of_ne ne,h]

theorem leader {u : Fin g} (hd : 2 ≤ d) (e : y a = none) (h : Leader F y u) :
    Leader F (sound F y a) u := by
  rcases h with empty|⟨b,hb,hf,hp⟩
  · by_cases eq : a.1 = u
    · obtain ⟨b,rfl⟩ := before a
      right
      refine ⟨b,eq,?_,.inl ?_⟩
      · simp [sound,choice,empty (after (after b)) eq]
      rw [sound,update_of_ne (after_ne hd b).symm,empty b eq]
    left
    intro b hb
    have ne : b ≠ a := fun g => eq (g ▸ hb)
    rw [sound,update_of_ne ne,empty b hb]
  right
  refine ⟨b,hb,keep F e hf,?_⟩
  by_cases eq : b = a
  · subst a
    right
    simp [sound,choice,hf]
  rw [sound,update_of_ne eq]
  exact hp

/-- The selected source of an unassigned process is itself. -/
def Selected (F : Assignment P g d) (y : Bell P g d) (i j : P) :=
  (seat F i = none ∧ i = j) ∨ ∃ a, F a = i ∧ y a = some j

theorem Selected.later (h : Selected F y i j) (e : y a = none) :
    Selected F (sound F y a) i j := by
  rcases h with h|⟨b,rfl,t⟩
  · exact .inl h
  exact .inr ⟨b,rfl,keep F e t⟩

theorem Selected.unique {k : P} (h : Selected F y i j) (q : Selected F y i k) : j = k := by
  rcases h with ⟨h,rfl⟩|⟨a,rfl,h⟩ <;> rcases q with ⟨q,rfl⟩|⟨b,r,q⟩
  · rfl
  · exact (single h b r).elim
  · exact (single q a rfl).elim
  cases F.injective r
  exact Option.some.inj (h.symm.trans q)

theorem Selected.at (h : Selected F y (F a) j) : y a = some j := by
  rcases h with ⟨h,_⟩|⟨b,hb,h⟩
  · exact (single h a rfl).elim
  rwa [← F.injective hb]

end TruthMines.Results.ReadNext
