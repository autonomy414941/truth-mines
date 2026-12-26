module

public import TruthMines.Results.FlatMarginal.Columns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounding a positive block matrix by its private partial trace
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.FlatMarginal

open Finset
open scoped InnerProductSpace Classical ComplexConjugate

variable {I S J E R : Type} [Fintype I] [Fintype S] [Fintype J] [Fintype E] [Fintype R]
variable {η c : ℝ}

variable {B : I → I → Op R}

def form (B : I → I → Op R) (x y : I → Vec R) : ℝ :=
  ∑ i, ∑ j, RCLike.re ⟪x i, B i j (y j)⟫_ℂ

theorem CompletelyPositive.comm (hb : CompletelyPositive B) (x y : I → Vec R) :
    form B x y = form B y x := by
  unfold form
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [inner_re_symm, hb.hermitian]

theorem form_diff (B : I → I → Op R) (x y : I → Vec R) :
    form B (x - y) (x - y) = form B x x - form B x y - (form B y x - form B y y) := by
  simp only [form, Pi.sub_apply, map_sub, inner_sub_left, inner_sub_right, sum_sub_distrib]
  ring

theorem CompletelyPositive.cross (hb : CompletelyPositive B) (x y : I → Vec R) :
    2 * form B x y ≤ form B x x + form B y y := by
  have h : 0 ≤ form B (x-y) (x-y) := hb.positive _
  rw [form_diff, hb.comm y x] at h
  linarith

theorem form_sum (B : I → I → Op R) (z : J → I → Vec R) (y : I → Vec R) :
    form B (∑ k, z k) y = ∑ k, form B (z k) y := by
  simp only [form, Finset.sum_apply, sum_inner, map_sum]
  rw [sum_comm (f := fun k i => ∑ l, RCLike.re ⟪z k i, B i l (y l)⟫_ℂ)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem CompletelyPositive.sum_le (hb : CompletelyPositive B) (z : J → I → Vec R) :
    form B (∑ k, z k) (∑ k, z k) ≤ (Fintype.card J : ℝ) * ∑ k, form B (z k) (z k) := by
  have h := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => hb.cross (z j) (z i)
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at h
  rw [form_sum]
  have he : ∀ i, form B (z i) (∑ k, z k) = ∑ k, form B (z k) (z i) :=
    fun i => (hb.comm _ _).trans (form_sum _ _ _)
  simp only [he]
  linarith only [h]

variable {T : I → I → Op (S × J)}

def atColumn (j : J) (x : I → Vec S) : I → Vec (S × J) := fun i => place j (x i)

theorem Private.column_le (hp : Private T c) (hb : CompletelyPositive T) (j : J)
    (x : I → Vec S) :
    form T (atColumn j x) (atColumn j x) ≤ c * ∑ i, ‖x i‖^2 := by
  obtain ⟨Z,hZ,hT⟩ := hp
  apply le_trans (single_le_sum (f := fun j => form T (atColumn j x) (atColumn j x))
    (fun j _ => hb.positive _) (mem_univ j))
  unfold form atColumn
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  simp only [← map_sum, hT, apply_ite, map_zero, sum_ite_eq, mem_univ, ite_true]
  exact hZ _

theorem CompletelyPositive.private_bound (hb : CompletelyPositive T) (hp : Private T c)
    (x : I → Vec (S × J)) :
    form T x x ≤ ((Fintype.card J : ℝ) * c) * ∑ i, ‖x i‖^2 := by
  let z := fun j : J => atColumn j (fun i => takeCol j (x i))
  have hs : ∑ j, z j = x := by
    funext i
    rw [Finset.sum_apply]
    exact sum_place (x i)
  have h := hb.sum_le z
  rw [hs] at h
  apply h.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have he := sum_le_sum (s := univ) fun j =>
    fun _ => hp.column_le hb j (fun i => takeCol j (x i))
  rw [← mul_sum, sum_comm] at he
  simpa only [norm_col_sq] using he


end TruthMines.Results.FlatMarginal
