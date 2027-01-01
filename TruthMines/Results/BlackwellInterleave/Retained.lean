module

public import TruthMines.Results.BlackwellInterleave.Clean

/-!
# A second use after a successful gap

Discard exactly the combinations with a rare orientation and the
right heavy in the pair. Among the retained 60 of 70 cases, use the
channel to ask for both the ordinary orientation and a heavy in the
singleton. The two uncertain fibres have ratios 3 to 2 and 9 to 5.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner.Interleave

open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel Finset Filter Real
open scoped Classical

def extraGain := 9 * ent 3 2 + 3 * ent 9 5 - 60*toll

namespace Retained

abbrev Live := Extras × ((Fin 3 × Big) ⊕ Fin 2 × Fin 9)

private def insert : Live → Clean
  | (z,.inl (t,d)) => (z,.inl t,d)
  | (z,.inr (t,d)) => (z,.inr t,.inr d)

private theorem insert_inj : Function.Injective insert := by
  rintro ⟨z,⟨t,d⟩|⟨t,d⟩⟩ ⟨v,⟨s,e⟩|⟨s,e⟩⟩ h <;> simp [insert] at h ⊢ <;> exact h

private def included : Live ≃ {w // keep w = true} :=
  branchEquiv insert insert_inj (by rintro ⟨z,⟨t,d⟩|⟨t,d⟩⟩ <;> rfl) (by
    rintro ⟨z,t|t,d⟩ h
    · exact ⟨(z,.inl (t,d)),rfl⟩
    · cases d with
      | inl _ => contradiction
      | inr j => exact ⟨(z,.inr (t,j)),rfl⟩)

private def obsL := leftClean ∘ insert
private def obsR := rightClean ∘ insert

private def aim (w : Live) := (insert w).2.2.isRight && (insert w).2.1.isLeft

private theorem fromLeft :
    (mass Extras * 9) * ent 3 2 ≤ info aim obsL := by
  have hh : mass (Extras × Fin 9) * ent (mass (Fin 3)) (mass (Fin 2)) ≤ info aim obsL := by
    apply info_learn aim obsL (fun z ↦ (z.1.1,.inl (z.2,.inr z.1.2)))
      (fun z ↦ (z.1.1,.inr (z.2,z.1.2))) (fun z ↦ (.inr z.2,z.1.1))
    · rintro ⟨⟨a,b⟩,c⟩ ⟨⟨d,e⟩,f⟩ h; simp at h ⊢; tauto
    · rintro ⟨⟨a,b⟩,c⟩ ⟨⟨d,e⟩,f⟩ h; simp at h ⊢; tauto
    all_goals intro z; rfl
  norm_num [mass] at hh ⊢
  exact hh

private theorem fromRight :
    (mass Extras * 3) * ent 9 5 ≤ info aim obsR := by
  have hh : mass (Extras × Fin 3) * ent (mass (Fin 9)) (mass (Fin 5)) ≤ info aim obsR := by
    apply info_learn aim obsR (fun z ↦ (z.1.1,.inl (z.1.2,.inr z.2)))
      (fun z ↦ (z.1.1,.inl (z.1.2,.inl z.2))) (fun z ↦ (.inl z.2,false,z.1.2))
    · rintro ⟨⟨a,b⟩,c⟩ ⟨⟨d,e⟩,f⟩ h; simp at h ⊢; tauto
    · rintro ⟨⟨a,b⟩,c⟩ ⟨⟨d,e⟩,f⟩ h; simp at h ⊢; tauto
    all_goals intro z; rfl
  norm_num [mass] at hh ⊢
  exact hh

private theorem live_size : mass Live = mass Extras * 60 := by
  rw [mass_prod]
  congr 1

private theorem live_stake : Stake obsL obsR (mass Extras * extraGain) := by
  have h : Joint obsL obsR := joint_clean.comp insert_inj
  apply (Stake.ask h aim (fun z ↦ z.1.isRight) (fun z ↦ z.1.isLeft)
    (fun _ ↦ rfl) fromLeft fromRight).mono
  rw [live_size,extraGain]
  exact le_of_eq (by ring)

theorem second_use : Stake leftClean rightClean (mass Extras * extraGain) := by
  apply Stake.disclose joint_clean keep local_keep
  have hl : Same included obsL (piece keep true leftClean) := fun _ _ ↦ Iff.rfl
  have hr : Same included obsR (piece keep true rightClean) := fun _ _ ↦ Iff.rfl
  exact live_stake.relabel hl.symm hr.symm

end Retained

end TruthMines.BMC.Corner.Interleave
