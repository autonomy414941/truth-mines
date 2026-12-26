module

public import TruthMines.Results.LiftComposition.Pair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Complete-graph exchange bound from the sum of squared matrix units. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.LiftComposition

open Finset TruthMines.Core TruthMines.Core.InformationTheory
open scoped Classical InnerProductSpace

variable {V D : Type} [Fintype V] [Fintype D] [DecidableEq V]

private abbrev Aux (V D : Type) := ((V → D) × D) × D

private def column (w : Vector V D) (a : V) (p : Aux V D) : ℂ :=
  if p.2 = p.1.1 a then w (Function.update p.1.1 a p.1.2) else 0

private def entry (w : Vector V D) (a b : V) : ℝ :=
  ∑ p, (column w a p * star (column w b p)).re

private def atIndex (w : Vector V D) (p : Aux V D) : ℝ :=
  ∑ a, ∑ b, (column w a p * star (column w b p)).re

omit [Fintype D] in
private theorem atIndex_nonneg (w : Vector V D) (p : Aux V D) : 0 ≤ atIndex w p := by
  simp only [atIndex, ← Complex.re_sum, ← mul_sum, ← sum_mul, Complex.star_def, ← map_sum,
    Complex.mul_conj, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

omit [Fintype D] in
private theorem counts (w : Vector V D) (x : V → D) (i : D) :
    (∑ a, if x a = i then ‖w x‖^2 else 0) ≤ atIndex w ((x,i),i) := by
  let e := fun a b => (column w a ((x,i),i) * star (column w b ((x,i),i))).re
  have he (a b : V) :
      e a b = if x a = i ∧ x b = i then ‖w x‖^2 else 0 := by
    by_cases ha : x a = i
    · rw [← ha]
      by_cases hb : x b = x a
      · have hu : Function.update x b (x a) = x := by rw [← hb,Function.update_eq_self]
        simp [e,column,← ha,hb,hu,Function.update_eq_self,Complex.mul_conj,
          Complex.sq_norm]
      simp [e,column,← ha,hb, Ne.symm hb]
    simp [e,column,ha,Ne.symm ha]
  apply sum_le_sum
  intro a _
  have hh : e a a ≤ ∑ b, e a b := single_le_sum (fun b _ => by
    rw [he]
    split <;> positivity) (mem_univ a)
  exact le_trans (by simp [he]) hh

private theorem gram (w : Vector V D) (hw : unit w) :
    (Fintype.card V : ℝ) ≤ ∑ a, ∑ b, entry w a b := by
  calc
    _ = ∑ x, ∑ i, ∑ a, if x a = i then ‖w x‖^2 else 0 := by
      have h (x : V → D) :
          (∑ i, ∑ a, if x a = i then ‖w x‖^2 else 0) = Fintype.card V * ‖w x‖^2 := by
        rw [sum_comm]
        simp
      simp only [h, ← mul_sum, show ∑ x, ‖w x‖^2 = 1 from hw, mul_one]
    _ ≤ ∑ p : Aux V D, atIndex w p := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      exact sum_le_sum fun x _ => sum_le_sum fun i _ =>
        (counts w x i).trans (single_le_sum (fun _ _ => atIndex_nonneg w _) (mem_univ i))
    _ = _ := by
      unfold atIndex entry
      rw [sum_comm]
      exact sum_congr rfl fun a _ => sum_comm

private def toggle (a : V) : Equiv.Perm ((V → D) × D) :=
  Function.Involutive.toPerm (fun p => (Function.update p.1 a p.2, p.1 a)) (by
    intro p
    simp [Function.update_idem, Function.update_eq_self])

private theorem row_pair (w : Vector V D) (a b : V) :
    entry w a b = ∑ p : (V → D) × D,
      if p.2 = Function.update p.1 a p.2 b then
        (w p.1 * star (w (Function.update (Function.update p.1 a p.2) b (p.1 a)))).re
      else 0 := by
  unfold entry
  rw [Fintype.sum_prod_type, ← Equiv.sum_comp (toggle a)]
  refine sum_congr rfl fun p _ => ?_
  change ∑ i, (column w a ((Function.update p.1 a p.2,p.1 a),i) *
    star (column w b ((Function.update p.1 a p.2,p.1 a),i))).re = _
  rw [sum_eq_single p.2]
  · simp only [column,Function.update_self,↓reduceIte,Function.update_idem,
      Function.update_eq_self]
    split <;> simp
  · intro i _ hi
    simp [column,hi]
  simp

private theorem diagonal_entry (w : Vector V D) (hw : unit w) (a : V) :
    entry w a a = Fintype.card D := by
  simp only [row_pair, Fintype.sum_prod_type,Function.update_self, ↓reduceIte,
    Function.update_idem,Function.update_eq_self,Complex.star_def,Complex.mul_conj,
    Complex.ofReal_re,← Complex.sq_norm, sum_const,card_univ,nsmul_eq_mul, ← mul_sum]
  rw [show ∑ x, ‖w x‖ ^ 2 = 1 from hw, mul_one]

private theorem crossed_entry (w : Vector V D) (a b : V) (h : a ≠ b) :
    entry w a b = ∑ x, (w x * star (w (x ∘ Equiv.swap a b))).re := by
  rw [row_pair,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  simp only [Function.update_of_ne (Ne.symm h),Fintype.sum_ite_eq']
  have he : Function.update (Function.update x a (x b)) b (x a) = x ∘ Equiv.swap a b := by
    funext c
    by_cases ca : c = a
    · subst c; simp [h]
    by_cases cb : c = b
    · subst c; simp
    simp [Function.update_of_ne ca,Function.update_of_ne cb,Equiv.swap_apply_of_ne_of_ne ca cb]
  rw [he]

private theorem add_sq (x y : ℂ) :
    ‖x+y‖^2 = ‖x‖^2 + ‖y‖^2 + 2 * (x * star y).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im]
  ring

private theorem loss_eq (w : Vector V D) (hw : unit w) (a b : V) :
    2 * loss w a b =
      1 + entry w a b - (if a = b then (Fintype.card D : ℝ) + 1 else 0) := by
  by_cases h : a = b
  · subst b
    simp [loss,diagonal_entry w hw,add_comm]
  rw [loss,ite_eq_right h,ite_eq_right h,crossed_entry w _ _ h]
  simp only [add_sq,sum_add_distrib,← mul_sum]
  rw [relabel (Equiv.swap a b) (fun x => ‖w x‖^2), show ∑ x, ‖w x‖^2 = 1 from hw]
  ring

theorem complete_bound (w : Vector V D) (hw : unit w) :
    (Fintype.card V : ℝ) * (Fintype.card V - (Fintype.card D : ℝ)) ≤
      2 * ∑ a, ∑ b, loss w a b := by
  simp only [mul_sum,loss_eq w hw,sum_sub_distrib,sum_add_distrib,Fintype.sum_ite_eq,
    sum_const,card_univ,nsmul_eq_mul]
  linarith [gram w hw]

end TruthMines.Results.LiftComposition
