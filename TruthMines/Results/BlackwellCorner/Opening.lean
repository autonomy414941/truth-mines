module

public import TruthMines.Results.BlackwellCorner.Pattern
public import TruthMines.Results.BlackwellCorner.Rectangle

/-!
# Openings with a rare silence on the left

One of the two left input symbols has many more possible values
than the other. The right input is a fair bit. For every four
silences on average the grouping yields one more channel use.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner

open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel Finset Filter Real
open scoped Classical
open TruthMines.Core.InformationTheory.UniformAverage

namespace Pairs

variable {A U M : Type} [Fintype A] [Fintype U] [Fintype M]
  [Nonempty A] [Nonempty U] [Nonempty M]

theorem ahead_pos {m : ℝ} (hm : 0 < m) : 0 < ahead m := by
  unfold ahead ent
  rw [log_one,sub_zero]
  have h₁ := log_pos (show 1 < m+1 by linarith)
  have h₂ : 0 < log (m+1) - log m := sub_pos.mpr (log_lt_log hm (by linarith))
  positivity

theorem back_pos {m : ℝ} (hm : 0 < m) : 0 < back m :=
  mul_pos (div_pos (by positivity) (by positivity)) ln2_pos

theorem mark_fraction :
    portion (marked (A := A) (U := U)) = (2 * mass A) / (2 * mass A + mass U) := by
  let e : A × Bool ≃ {w : Residual A U // marked w} :=
    branchEquiv Sum.inl Sum.inl_injective (fun _ ↦ rfl)
      (by rintro (z|u) h; exact ⟨z,rfl⟩; cases h)
  apply mul_left_cancel₀ (mass_pos (Residual A U)).ne'
  rw [portion_equiv _ e]
  have h₁ := mass_pos A
  have h₂ := mass_pos U
  rw [show mass (Residual A U) = 2 * mass A + mass U by simp [mass,Residual,mul_comm],
    mul_div_cancel₀ _ (by positivity)]
  simp [mass,mul_comm]

theorem earned [DecidableEq M] (P : Point)
    (h : (mass M + 2) * (2 * mass A / (2 * mass A + mass U)) < 1) :
    let ratio := 2 * mass A / (2 * mass A + mass U)
    Gain P (first (A := A) (U := U)) second (ratio / 2 * (1/2))
      (ratio / 2 * (ahead (mass M)/2)) (ratio / 2 * (back (mass M)/2)) := by
  have hm : Nonempty (Subtype (marked (A := A) (U := U))) :=
    ⟨⟨.inl (Classical.arbitrary A,false),rfl⟩⟩
  have hu : Nonempty (Subtype (unmarked (marked (A := A) (U := U)))) :=
    ⟨⟨.inr (Classical.arbitrary U),Bool.false_ne_true⟩⟩
  have hn := Nonempty.map (packEquiv (A := A) (U := U) (M := M)) inferInstance
  have hd : Joint (id : Data A U M → _) (fun _ ↦ ()) := fun _ _ he ↦ congrArg Prod.fst he
  have hg := (both_bits (M := M) P).product (finish_direct P hd)
  simp only [add_zero] at hg
  have hj := hg.relabel same_left.symm same_right.symm
  have hs : (Fintype.card (Slot M) : ℝ) * portion (marked (A := A) (U := U)) < 1 := by
    rw [mark_fraction,show (Fintype.card (Slot M) : ℝ) = mass M + 2 by simp [Slot,mass,add_comm]]
    exact h
  have hh := Groups.pair_rate residual_joint local_mark allowed_weight hs
    (by norm_num) (half_pos (ahead_pos (mass_pos M))).le
    (half_pos (back_pos (mass_pos M))).le hj
  rw [mark_fraction] at hh
  exact hh

abbrev Root (A U : Type) := (A ⊕ U) × Bool

def opening (w : Root A U) := w.1.isRight && w.2

omit [Fintype A] [Fintype U] [Nonempty A] [Nonempty U] in
theorem zeroEquiv : ∃ e : Residual A U ≃ {w : Root A U // opening w = false},
    Same e first (piece opening false Prod.fst) ∧ Same e second (piece opening false Prod.snd) := by
  let put (w : Residual A U) := (first w,second w)
  let e : Residual A U ≃ {w : Root A U // opening w = false} :=
    branchEquiv put residual_joint (by rintro (_|_) <;> rfl) (by
      rintro ⟨(a|u),b⟩ hb
      · exact ⟨.inl (a,b),rfl⟩
      · cases b with
        | false => exact ⟨.inr u,rfl⟩
        | true => cases hb)
  exact ⟨e,fun _ _ ↦ Iff.rfl,fun _ _ ↦ Iff.rfl⟩

omit [Nonempty A] [Nonempty U] in
theorem root_mass : mass (Root A U) = 2 * (mass A + mass U) := by
  simp [Root,mass,mul_comm]

theorem zero_fraction :
    portion (fun w : Root A U ↦ opening w = false) =
      (2 * mass A + mass U) / (2 * (mass A + mass U)) := by
  obtain ⟨e,_⟩ := zeroEquiv (A := A) (U := U)
  apply mul_left_cancel₀ (mass_pos (Root A U)).ne'
  have ha := mass_pos A
  have hu := mass_pos U
  rw [portion_equiv _ e,root_mass,mul_div_cancel₀ _ (by positivity)]
  simp [mass,Residual,mul_comm]

theorem opening_forward :
    ent (mass A) (mass U) / (2*(mass A+mass U)) ≤
      avg (surprise (opening (A := A) (U := U)) Prod.snd) := by
  let a (z : Unit × U) : Root A U := (.inr z.2,true)
  let b (z : Unit × A) : Root A U := (.inl z.2,true)
  have he := info_learn opening Prod.snd a b (fun _ ↦ true)
    (by rintro ⟨_,u⟩ ⟨_,v⟩ h; simp_all [a])
    (by rintro ⟨_,u⟩ ⟨_,v⟩ h; simp_all [b])
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
  apply le_of_mul_le_mul_left _ (mass_pos (Root A U))
  have ha := mass_pos A
  have hu := mass_pos U
  rw [Fintype.card_mul_expect,root_mass,mul_div_cancel₀ _ (by positivity)]
  rw [show mass Unit = 1 by simp [mass],one_mul,show ent (mass U) (mass A) =
      ent (mass A) (mass U) by unfold ent; rw [add_comm (mass U),add_comm]] at he
  exact he

omit [Nonempty A] in
theorem opening_reverse :
    mass U * log 2 / (mass A+mass U) ≤
      avg (surprise (opening (A := A) (U := U)) Prod.fst) := by
  let a (z : U × Unit) : Root A U := (.inr z.1,true)
  let b (z : U × Unit) : Root A U := (.inr z.1,false)
  have he := info_learn opening Prod.fst a b Sum.inr
    (by rintro ⟨u,_⟩ ⟨v,_⟩ h; simp_all [a])
    (by rintro ⟨u,_⟩ ⟨v,_⟩ h; simp_all [b])
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hu := mass_pos U
  apply le_of_mul_le_mul_left _ (mass_pos (Root A U))
  have ha : 0 ≤ mass A := Nat.cast_nonneg _
  rw [Fintype.card_mul_expect,root_mass,show 2*(mass A + mass U)*(mass U * log 2/(mass A+mass U)) =
    mass U * (2*log 2) by field_simp]
  rw [show mass Unit = 1 by simp [mass],show ent 1 1 = 2 * log 2 by unfold ent; norm_num;ring] at he
  exact he

end Pairs

end TruthMines.BMC.Corner
