module

public import TruthMines.Results.StabilizerBarrier.Frame
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Commuting failure projections and their union bound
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

def failTest (v : Vec Ω) (a : Label l) : Op Ω :=
  (2⁻¹ : ℂ) • (1 - F.signed v a)

theorem fail_apply (v : Vec Ω) (a : Label l) (x : Vec Ω) :
    F.failTest v a x = (2⁻¹ : ℂ) • (x - F.signed v a x) := rfl

theorem fail_symmetric (v : Vec Ω) (a : Label l) :
    (F.failTest v a).IsSymmetric := by
  intro x y
  simp [fail_apply,inner_smul_left,inner_smul_right, inner_sub_left,inner_sub_right,
    F.signed_symm v a x y]
  left
  rw [map_ofNat]

theorem fail_flip (v : Vec Ω) (a : Label l) (x : Vec Ω) :
    F.signed v a (F.failTest v a x) = - F.failTest v a x := by
  rw [fail_apply, map_smul, map_sub, F.signed_sq, ← smul_neg, neg_sub]

theorem pass_fix (v : Vec Ω) (a : Label l) (x : Vec Ω) :
    F.signed v a (x - F.failTest v a x) = x - F.failTest v a x := by
  rw [map_sub,F.fail_flip,fail_apply,smul_sub,sub_neg_eq_add]
  module

theorem fail_zero {v x : Vec Ω} {a : Label l} (h : F.signed v a x = x) :
    F.failTest v a x = 0 := by simp [fail_apply,h]

theorem fail_sq (v : Vec Ω) (a : Label l) (x : Vec Ω) :
    F.failTest v a (F.failTest v a x) = F.failTest v a x := by
  have h := F.fail_zero (F.pass_fix v a x)
  rw [map_sub,sub_eq_zero] at h
  exact h.symm

theorem fail_energy (v : Vec Ω) (a : Label l) (x : Vec Ω) :
    energy (F.failTest v a) x = ‖F.failTest v a x‖ ^ 2 := by
  have e := F.fail_symmetric v a x (F.failTest v a x)
  rw [F.fail_sq] at e
  rw [energy,← e]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (F.failTest v a x)

theorem norm_fail (v : Vec Ω) (a : Label l) (x : Vec Ω) :
    ‖F.failTest v a x‖ ≤ ‖x‖ := by
  rw [fail_apply, norm_smul, norm_inv]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity : 0 ≤ ‖(2 : ℂ)‖⁻¹)).trans ?_
  have hn : ‖(2 : ℂ)‖ = 2 := by simp
  rw [F.norm_signed, hn]
  linarith

theorem pythagoras {v x : Vec Ω} {a : Label l} (h : F.signed v a x = x) (y : Vec Ω) :
    ‖x + F.failTest v a y‖ ^ 2 = ‖x‖ ^ 2 + ‖F.failTest v a y‖ ^ 2 := by
  have e := F.fail_symmetric v a x y
  rw [F.fail_zero h,inner_zero_left] at e
  rw [norm_add_sq (𝕜 := ℂ),← e]
  simp

theorem norm_pass (v : Vec Ω) (a : Label l) (x : Vec Ω) :
    ‖x - F.failTest v a x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have e := F.pythagoras (F.pass_fix v a x) x
  rw [sub_add_cancel] at e
  exact e.symm ▸ le_add_of_nonneg_right (sq_nonneg _)

theorem fail_comm {a b : Label l} (v : Vec Ω) (h : Commute (F.W a) (F.W b))
    (x : Vec Ω) :
    F.signed v a (F.failTest v b x) = F.failTest v b (F.signed v a x) := by
  have e : F.signed v a (F.signed v b x) = F.signed v b (F.signed v a x) :=
    congrArg (fun A : Op Ω => A x) (F.signed_comm v h).eq
  rw [fail_apply, map_smul, map_sub, e, fail_apply]

theorem test_comm {a b : Label l} (v : Vec Ω) (h : Commute (F.W a) (F.W b))
    (x : Vec Ω) : F.failTest v a (F.failTest v b x) = F.failTest v b (F.failTest v a x) := by
  rw [F.fail_apply v a,F.fail_comm v h,F.fail_apply v a,map_smul,map_sub]

theorem union_bound (v : Vec Ω) (T : Finset (Label l)) (hc : F.Compatible T) (x : Vec Ω) :
    ∃ y ∈ F.fixed v T, ‖y‖ ≤ ‖x‖ ∧ ‖x - y‖^2 ≤ ∑ a ∈ T, ‖F.failTest v a x‖^2 ∧
      ∀ b, (∀ a ∈ T, Commute (F.W b) (F.W a)) → F.signed v b x = x → F.signed v b y = y := by
  induction T using Finset.induction_on generalizing x with
  | empty => exact ⟨x,by simp,le_rfl,by simp,fun _ _ h => h⟩
  | @insert a T ha ih =>
    let u := x - F.failTest v a x
    have hsub : T ⊆ insert a T := subset_insert ..
    have hcom := fun b hb => hc a (mem_insert_self ..) b (hsub hb)
    obtain ⟨y,hy,hn,hd,hg⟩ := ih (fun b hb c hc' => hc b (hsub hb) c (hsub hc')) u
    have he := hg a hcom (F.pass_fix v a x)
    refine ⟨y,?_,hn.trans (F.norm_pass v a x),?_,?_⟩
    · intro b hb
      rcases mem_insert.mp hb with rfl|hb
      · exact he
      · exact hy b hb
    · have he' : F.signed v a (u-y) = u-y := by
        unfold u
        rw [map_sub,he,F.pass_fix]
      have e := F.pythagoras he' x
      have hr : u - y + F.failTest v a x = x - y := by unfold u; abel
      rw [hr] at e
      rw [e,sum_insert ha,add_comm]
      refine add_le_add le_rfl (hd.trans (sum_le_sum fun b hb => ?_))
      have hz : F.failTest v b u = F.failTest v b x - F.failTest v a (F.failTest v b x) := by
        unfold u
        rw [map_sub,F.test_comm v (hcom b hb).symm]
      rw [hz]
      exact pow_le_pow_left₀ (norm_nonneg _) (F.norm_pass ..) _
    · intro b hb hx
      refine hg b (fun c hc' => hb c (hsub hc')) ?_
      unfold u
      rw [map_sub,F.fail_comm v (hb a (mem_insert_self ..)),hx]

end Frame

end TruthMines.Results.StabilizerBarrier
