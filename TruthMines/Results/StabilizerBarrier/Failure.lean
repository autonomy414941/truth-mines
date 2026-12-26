module

public import TruthMines.Results.StabilizerBarrier.Frame
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Commuting failure projections on the input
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

theorem pythagoras {v x : Vec Ω} {a : Label l} (h : F.signed v a x = x) (y : Vec Ω) :
    ‖x + F.failTest v a y‖ ^ 2 = ‖x‖ ^ 2 + ‖F.failTest v a y‖ ^ 2 := by
  have e := F.fail_symmetric v a x y
  rw [F.fail_zero h,inner_zero_left] at e
  rw [norm_add_sq (𝕜 := ℂ),← e]
  simp

theorem fail_comm {a b : Label l} (v : Vec Ω) (h : Commute (F.W a) (F.W b))
    (x : Vec Ω) :
    F.signed v a (F.failTest v b x) = F.failTest v b (F.signed v a x) := by
  have e : F.signed v a (F.signed v b x) = F.signed v b (F.signed v a x) :=
    congrArg (fun A : Op Ω => A x) (F.signed_comm v h).eq
  rw [fail_apply, map_smul, map_sub, e, fail_apply]

end Frame

end TruthMines.Results.StabilizerBarrier
