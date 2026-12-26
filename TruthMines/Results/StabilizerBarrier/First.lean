module

public import TruthMines.Results.StabilizerBarrier.LocalAlgebra

/-!
# Orthogonal decomposition by the first failed test
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StabilizerBarrier

open Finset
open scoped InnerProductSpace Classical ComplexConjugate

variable {Ω : Type} [Fintype Ω] {l m : ℕ}

namespace Frame

variable (F : Frame Ω l)

structure Split (v : Vec Ω) (T : Finset (Label l)) (Y : Op Ω) (L : Label l → Op Ω) : Prop where
  passes : ∀ x, Y x ∈ F.fixed v T
  inner : ∀ z ∈ F.fixed v T, ∀ x, ⟪z,Y x⟫_ℂ = ⟪z,x⟫_ℂ
  kills : ∀ a ∈ T, ∀ x, F.signed v a x = x → L a x = 0
  squares : ∀ x, ‖Y x‖^2 + ∑ a ∈ T, ‖L a x‖^2 = ‖x‖^2
  member : ∀ B : Submodule Bit (Label l), (∀ p ∈ T, p ∈ B) → Y ∈ F.algebra B

theorem first_failure (v : Vec Ω) (T : Finset (Label l)) (hc : F.Compatible T) :
    ∃ Y L, F.Split v T Y L := by
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨1,0,fun _ => by simp,fun _ _ _ => rfl,by simp,by simp,fun B _ => F.algebra_one B⟩
  | @insert a T ha ih =>
    have hsub : T ⊆ insert a T := subset_insert ..
    obtain ⟨Y,L,h⟩ := ih (fun i hi j hj => hc i (hsub hi) j (hsub hj))
    let P : Op Ω := 1 - F.failTest v a
    have e (x : Vec Ω) : P x = x - F.failTest v a x := rfl
    have hpass (x : Vec Ω) : F.signed v a (Y (P x)) = Y (P x) := by
      let u := F.failTest v a (Y (P x))
      have hm : u ∈ F.fixed v T := by
        intro b hb
        rw [show u = F.failTest v a (Y (P x)) from rfl,
          F.fail_comm v (hc b (hsub hb) a (mem_insert_self ..)),h.passes (P x) b hb]
      have hu : ⟪u,u⟫_ℂ = 0 := by
        have h1 : F.failTest v a u = u := F.fail_sq v a _
        have h2 : F.failTest v a (P x) = 0 := F.fail_zero (F.pass_fix ..)
        calc
          _ = ⟪F.failTest v a u, Y (P x)⟫_ℂ := (F.fail_symmetric v a u _).symm
          _ = ⟪u,P x⟫_ℂ := by rw [h1,h.inner _ hm]
          _ = ⟪u,F.failTest v a (P x)⟫_ℂ :=
            (congrArg (fun z => ⟪z,P x⟫_ℂ) h1).symm.trans (F.fail_symmetric v a _ _)
          _ = 0 := by rw [h2,inner_zero_right]
      have hz : F.failTest v a (Y (P x)) = 0 := inner_self_eq_zero.mp hu
      simpa only [hz,sub_zero] using F.pass_fix v a (Y (P x))
    refine ⟨Y * P, fun b => if b = a then F.failTest v a else L b * P, ?_,?_,?_,?_,?_⟩
    · intro x b hb
      rcases mem_insert.mp hb with h'|h'
      · rw [h']; exact hpass x
      · exact h.passes (P x) b h'
    · intro z hz x
      have ht : z ∈ F.fixed v T := fun i hi => hz i (hsub hi)
      rw [Module.End.mul_apply,h.inner _ ht,e,inner_sub_right,← F.fail_symmetric,
        F.fail_zero (hz a (mem_insert_self ..)),inner_zero_left,sub_zero]
    · intro b hb x hx
      split
      · rename_i hba
        subst b
        exact F.fail_zero hx
      · rename_i hba
        apply h.kills _ ((mem_insert.mp hb).resolve_left hba)
        rw [e,map_sub,F.fail_comm v (hc b hb a (mem_insert_self ..)),hx]
    · intro x
      rw [sum_insert ha,ite_eq_left rfl,add_comm (‖F.failTest v a x‖^2),← add_assoc]
      have hl : (∑ b ∈ T, ‖(if b = a then F.failTest v a else L b * P) x‖^2) =
          ∑ b ∈ T, ‖L b (P x)‖^2 := by
        refine sum_congr rfl fun b hb => ?_
        rw [ite_eq_right (show b ≠ a from fun g => ha (g ▸ hb))]
        rfl
      rw [hl,Module.End.mul_apply,h.squares,e,← F.pythagoras (F.pass_fix v a x),sub_add_cancel]
    · intro B hb
      exact F.algebra_pass B (h.member B fun p hp => hb p (hsub hp)) v (hb a (mem_insert_self ..))

end Frame

end TruthMines.Results.StabilizerBarrier
