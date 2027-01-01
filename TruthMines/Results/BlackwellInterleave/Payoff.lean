module

public import TruthMines.Results.BlackwellInterleave.Retained

/-!
# Score of a combination

The gap query retains the same two entropy contributions when
interleaved with the two heavy symbols. Clean combinations have
probability 3/7. In that branch the second use gives the additional
score divided by 70.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner.Interleave

open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel Finset Filter Real
open scoped Classical
open TruthMines.Core.InformationTheory.UniformAverage

def gapGain := 2 * ent 9 6 / 21 - toll

def trioGain := gapGain + 3 * extraGain / 490

theorem ordinary_gap : Profit (gx : Hole → _) gy gapGain := by
  let f : Hole → Bool := Sum.isLeft
  have hx : mass Hub * ent (mass Hub) (mass Thin) ≤ info f gx :=
    info_learn f gx Sum.inl (fun z ↦ .inr (.inr z)) Sum.inr
      Sum.inl_injective (Sum.inr_injective.comp Sum.inr_injective)
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hy : mass Hub * ent (mass Hub) (mass Thin) ≤ info f gy :=
    info_learn f gy (fun z ↦ .inl z.swap) (fun z ↦ .inr (.inl z.swap)) Sum.inr
      (Sum.inl_injective.comp Prod.swap_injective)
      (Sum.inr_injective.comp (Sum.inl_injective.comp Prod.swap_injective))
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
  apply (Profit.ask joint_gap f Sum.isRight Sum.isRight (by rintro (a|a|a) <;> rfl)).mono
  unfold info at hx hy
  rw [← Fintype.card_mul_expect,show (Fintype.card Hole : ℝ) = 189 from hole_size,hub_size,thin_size] at hx hy
  unfold gapGain
  linarith

private abbrev Support := Tag × Arms × Hub

private theorem learns_left :
    mass Support * ent (mass Hub) (mass Thin) ≤ info test tx := by
  apply info_learn test tx (fun z ↦ (z.1.1,z.1.2.1,.inl (z.1.2.2,z.2)))
    (fun z ↦ (z.1.1,z.1.2.1,.inr (.inr (z.1.2.2,z.2))))
    (fun z ↦ tx (z.1,z.2.1,.inl (z.2.2,0)))
  · rintro ⟨⟨a,b,c⟩,d⟩ ⟨⟨e,f,g⟩,h⟩ he; simp at he ⊢; tauto
  · rintro ⟨⟨a,b,c⟩,d⟩ ⟨⟨e,f,g⟩,h⟩ he; simp at he ⊢; tauto
  · intro z; rfl
  · intro z; rfl
  all_goals rintro ⟨⟨a|a,b,c⟩,d⟩ <;> rfl

private theorem learns_right :
    mass Support * ent (mass Hub) (mass Thin) ≤ info test ty := by
  apply info_learn test ty (fun z ↦ (z.1.1,z.1.2.1,.inl (z.2,z.1.2.2)))
    (fun z ↦ (z.1.1,z.1.2.1,.inr (.inl (z.2,z.1.2.2))))
    (fun z ↦ ty (z.1,z.2.1,.inl (0,z.2.2)))
  · rintro ⟨⟨a,b,c⟩,d⟩ ⟨⟨e,f,g⟩,h⟩ he; simp at he ⊢; tauto
  · rintro ⟨⟨a,b,c⟩,d⟩ ⟨⟨e,f,g⟩,h⟩ he; simp at he ⊢; tauto
  · intro z; rfl
  · intro z; rfl
  all_goals rintro ⟨⟨a|a,b,c⟩,d⟩ <;> rfl

theorem trio_plan : ∃ c, Plan tx ty c ∧ trioGain ≤ avg c := by
  obtain ⟨c,hc,hd⟩ := Stake.query joint_trio test maySend canSend first_answer
    learns_left learns_right (clean_stake Retained.second_use)
  refine ⟨c,hc,?_⟩
  apply le_of_mul_le_mul_left _ (mass_pos Trio)
  rw [Fintype.card_mul_expect,trioGain,gapGain]
  refine le_trans ?_ hd
  norm_num [mass,Trio,Support,Extras,Tag,Arms,Data,Hole,Gap,Big,Hub,Thin]
  exact le_of_eq (by ring)

end TruthMines.BMC.Corner.Interleave
