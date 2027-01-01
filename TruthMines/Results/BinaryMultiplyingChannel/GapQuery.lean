module

public import TruthMines.Results.BinaryMultiplyingChannel.Meeting

/-!
# Querying the gap without locating it

Both terminals send one iff neither of their two nonheavy symbols is thin.
Only the gap can contain a thin symbol. Thus this query earns at least the
ordinary gap credit. When both send one, the hidden positions still form a
six-cycle, accompanied by independent central symbols.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC

open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel Finset
open scoped Classical

variable {U T D : Type}

namespace GapQuery

private def test (w : Meeting U T D) := w.2.isLeft

private def send (s : Sight U T D) := s.2.1.isRight && s.2.2.isRight

private theorem answers (w : Meeting U T D) : (send (mx w) && send (my w)) = test w := by
  rcases w with ⟨⟨⟨⟨i, a⟩, d, e⟩, u, v⟩, g | h | l⟩ <;> cases a <;> rfl

private abbrev Clean (U D : Type) := Cycle D × (U × U) × U × U

private def restored (T : Type) (z : Clean U D) : Meeting U T D :=
  let a := order z.1.1.2 z.2.1
  let b := order z.1.1.2 z.2.2
  ((z.1, a.1, b.2), .inl (a.2, b.1))

private def withCentral (z : (Fin 3 × D) × U × U) : Sight U T D :=
  (z.1, .inr z.2.1, .inr z.2.2)

private theorem withCentral_inj :
    Function.Injective (withCentral : (Fin 3 × D) × U × U → Sight U T D) := by
  rintro ⟨a, b, c⟩ ⟨d, e, f⟩ he
  simpa [withCentral] using he

private theorem restore_left (z : Clean U D) :
    mx (restored T z) = withCentral (Prod.map cx Prod.fst z) := by
  rcases z with ⟨⟨⟨i, t⟩, d, e⟩, a, b⟩
  cases t <;> rfl

private theorem restore_right (z : Clean U D) :
    my (restored T z) = withCentral (Prod.map cy Prod.snd z) := by
  rcases z with ⟨⟨⟨i, t⟩, d, e⟩, a, b⟩
  cases t <;> rfl

private def cleanEquiv : Clean U D ≃ {w : Meeting U T D // test w = true} :=
  branchEquiv (restored T) (by
    intro w v hw
    apply joint_cycle.product (joint_rectangle (U × U) (U × U))
    apply Prod.ext
    · apply withCentral_inj (T := T)
      dsimp only [both]
      rw [← restore_left, ← restore_left, hw]
    · apply withCentral_inj (T := T)
      dsimp only [both]
      rw [← restore_right, ← restore_right, hw]) (fun _ ↦ rfl) (by
      rintro ⟨⟨p, x, y⟩, ⟨u, v⟩ | b⟩ h
      · exact ⟨(p, order p.1.2 (x, u), order p.1.2 (v, y)), by simp [restored]⟩
      · contradiction)

variable [Fintype U] [Fintype T] [Fintype D] [Nonempty U] [Nonempty T] [Nonempty D]

omit [Nonempty T] in
private theorem clean_bound :
    mass U ^ 4 * total (cx : Cycle D → _) cy ≤
      total (piece test true (mx : Meeting U T D → _)) (piece test true my) := by
  have he : total (Prod.map (cx : Cycle D → _) (Prod.fst : (U × U) × U × U → _))
      (Prod.map cy Prod.snd) =
      total (piece test true (mx : Meeting U T D → _)) (piece test true my) := by
    apply total_congr cleanEquiv
    · intro w v
      change _ ↔ mx (restored T w) = mx (restored T v)
      rw [restore_left, restore_left, withCentral_inj.eq_iff]
    · intro w v
      change _ ↔ my (restored T w) = my (restored T v)
      rw [restore_right, restore_right, withCentral_inj.eq_iff]
  have hc := (joint_cycle (D := D)).product_credit (joint_rectangle (U × U) (U × U))
  rw [rectangle_credit, add_zero] at hc
  rw [← he, total, total]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (mass_pos _).le)
  simp only [mass_prod]
  exact le_of_eq (by ring)

omit [Nonempty D] in
private theorem info_left : mass (Frame U D × U) * ent (mass U) (mass T) ≤
    info (test : Meeting U T D → _) mx := by
  apply info_learn test mx (fun z ↦ (z.1.1, .inl (z.1.2, z.2)))
    (fun z ↦ (z.1.1, .inr (.inr (z.1.2, z.2))))
    (fun z ↦ (cx z.1.1, order z.1.1.1.2 (.inr z.1.2.1, .inr z.2)))
  · rintro ⟨⟨p, u⟩, v⟩ ⟨⟨q, s⟩, t⟩ he; simp at he ⊢; tauto
  · rintro ⟨⟨p, u⟩, v⟩ ⟨⟨q, s⟩, t⟩ he; simp at he ⊢; tauto
  all_goals intro z; rfl

omit [Nonempty D] in
private theorem info_right : mass (Frame U D × U) * ent (mass U) (mass T) ≤
    info (test : Meeting U T D → _) my := by
  apply info_learn test my (fun z ↦ (z.1.1, .inl (z.2, z.1.2)))
    (fun z ↦ (z.1.1, .inr (.inl (z.2, z.1.2))))
    (fun z ↦ (cy z.1.1, order z.1.1.1.2 (.inr z.2, .inr z.1.2.2)))
  · rintro ⟨⟨p, u⟩, v⟩ ⟨⟨q, s⟩, t⟩ he; simp at he ⊢; tauto
  · rintro ⟨⟨p, u⟩, v⟩ ⟨⟨q, s⟩, t⟩ he; simp at he ⊢; tauto
  all_goals intro z; rfl

theorem bound :
    6 * (mass D * mass U) ^ 2 * baseGain (mass U) (mass T) +
      mass U ^ 4 * total (cx : Cycle D → _) cy ≤ total (mx : Meeting U T D → _) my := by
  refine le_trans ?_ (joint_meeting.paid_keep test send send answers true info_left info_right)
  have hc := clean_bound (U := U) (T := T) (D := D)
  rw [baseGain, mass_prod (Frame U D) U, mass_prod (Frame U D) (Gap U T), mass_gap]
  have he : mass (Frame U D) = 6 * (mass D * mass U) ^ 2 := by
    rw [mass_prod, mass_prod, mass_turn, mass_prod, mass_prod]
    ring
  rw [he]
  linarith

end GapQuery
end TruthMines.BMC
