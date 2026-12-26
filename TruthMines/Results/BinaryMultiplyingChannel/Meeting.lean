module

public import TruthMines.Results.BinaryMultiplyingChannel.Cycle
public import TruthMines.Results.BinaryMultiplyingChannel.RightCount

/-!
# One heavy symbol at each terminal

The two marked positions must differ. The remaining position is a gap.
The order of the two nonheavy symbols at either terminal is kept relative
to that terminal's own marked position. The direction to the other mark
is hidden.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC

open Finset
open scoped Classical

abbrev Frame (U D : Type) := Cycle D × U × U
abbrev Meeting (U T D : Type) := Frame U D × Gap U T
abbrev Sight (U T D : Type) := (Fin 3 × D) × (T ⊕ U) × (T ⊕ U)

variable {U T D : Type}

def mx (w : Meeting U T D) : Sight U T D :=
  (cx w.1.1, order w.1.1.1.2 (.inr w.1.2.1, gx w.2))

def my (w : Meeting U T D) : Sight U T D :=
  (cy w.1.1, order w.1.1.1.2 (gy w.2, .inr w.1.2.2))

private def arrange (w : Meeting U T D) : Triple U T D :=
  (w.1.1.1.1, (w.1.1.2.1, w.1.2.2),
    order w.1.1.1.2 (.inl (w.1.2.1, w.1.1.2.2), .inr w.2))

private theorem injective_arrange : Function.Injective (arrange : Meeting U T D → _) := by
  rintro ⟨⟨⟨⟨i, a⟩, d, e⟩, u, v⟩, g⟩ ⟨⟨⟨⟨j, b⟩, p, q⟩, s, t⟩, h⟩ he
  cases a <;> cases b <;> simp [arrange, order] at he ⊢ <;> grind

private theorem covers_one (z : Triple U T D) (h : number z = 1) : ∃ w, arrange w = z := by
  rcases z with ⟨i, ⟨d, v⟩, ⟨u, e⟩ | g, ⟨s, f⟩ | l⟩ <;> simp [number] at h
  · exact ⟨((((i, true), d, e), u, v), l), rfl⟩
  · exact ⟨((((i, false), d, f), s, v), g), rfl⟩

private def meetingEquiv : Meeting U T D ≃ {z : Triple U T D // number z = 1} :=
  branchEquiv arrange injective_arrange (by
    rintro ⟨⟨⟨⟨i, a⟩, d, e⟩, u, v⟩, g⟩
    cases a <;> rfl) covers_one

private theorem same_left : Same meetingEquiv (mx : Meeting U T D → _) (piece number 1 ax) := by
  intro w v
  have he (z : Meeting U T D) : ax (arrange z) = ((mx z).1.1, (mx z).1.2, (mx z).2) := by
    rcases z with ⟨⟨⟨⟨i, a⟩, d, e⟩, u, v⟩, g⟩
    cases a <;> rfl
  change _ ↔ ax (arrange w) = ax (arrange v)
  rw [he, he]
  exact ⟨fun h ↦ by rw [h], fun h ↦ congrArg (fun z ↦ ((z.1, z.2.1), z.2.2)) h⟩

private theorem view_right (z : Meeting U T D) :
    ay (arrange z) = weave (my z).1.1 (.inl (my z).1.2) (.inr (my z).2.1) (.inr (my z).2.2) := by
  rcases z with ⟨⟨⟨p, d, e⟩, u, v⟩, g⟩
  have he := weave_turn p (Sum.inr (Sum.inr v) : Letter U T D) (.inl e) (.inr (gy g))
  rcases p with ⟨i, a⟩
  cases a <;> exact he

private theorem same_right : Same meetingEquiv (my : Meeting U T D → _) (piece number 1 ay) := by
  intro w v
  change _ ↔ ay (arrange w) = ay (arrange v)
  rw [view_right, view_right, weave_letter_eq]
  exact ⟨fun h ↦ by rw [h], fun h ↦ congrArg (fun z ↦ ((z.1, z.2.1), z.2.2)) h⟩

theorem joint_meeting : Joint (mx : Meeting U T D → _) my := by
  intro u v he
  apply meetingEquiv.injective
  apply joint_triple.on_piece number 1
  exact Prod.ext ((same_left u v).mp (congrArg Prod.fst he))
    ((same_right u v).mp (congrArg Prod.snd he))

theorem meeting_total [Fintype U] [Fintype T] [Fintype D] :
    total (mx : Meeting U T D → _) my =
      total (piece number 1 (ax : Triple U T D → _)) (piece number 1 ay) :=
  total_congr _ same_left same_right

end TruthMines.BMC
