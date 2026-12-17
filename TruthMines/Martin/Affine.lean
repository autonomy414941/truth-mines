module

public import TruthMines.Martin.Law
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Computable generators preserve the fair law -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory
namespace TruthMines.Martin


variable {A : Type} [MeasurableSpace A]

@[fun_prop] theorem mshift (r : ℕ) {x : A → Stream} (hx : Measurable x) :
    Measurable (fun z => shift r (x z)) := by
  apply Measurable.of_eval
  intro k
  by_cases h : r ≤ k
  · simp only [shift,h,ite_true]
    exact (measurable_pi_apply _).comp hx
  · simp only [shift,h,ite_false]
    exact measurable_const

@[fun_prop] theorem mmult {a x : A → Stream} (ha : Measurable a) (hx : Measurable x) :
    Measurable (fun z => mult (a z) (x z)) := by
  apply Measurable.of_eval
  intro k
  exact Finset.measurable_fun_sum _ fun i _ =>
    ((measurable_pi_apply i).comp ha).mul ((measurable_pi_apply _).comp hx)

@[fun_prop] theorem msource (b : Bool) {x : A → Stream} (hx : Measurable x) :
    Measurable (fun z => source b (x z)) := by
  cases b
  · exact measurable_const
  · exact hx

theorem mrow {x : A → X} {f : A → Stream → Stream} (i j : Row) (hx : Measurable x)
    (hf : Measurable fun z => f z (x z j)) :
    Measurable (fun z => rowOp i j (f z) (x z)) := by
  apply Measurable.of_eval
  intro k
  by_cases h : k = i
  · simp only [rowOp,h,ite_true]
    exact ((measurable_pi_apply i).comp hx).add hf
  · simp only [rowOp,h,ite_false]
    exact (measurable_pi_apply k).comp hx

@[fun_prop] theorem measurable_gen (i j : Row) (b : Bool) (r : Fin 5) :
    Measurable (gen i j b r) :=
  mrow (f:=fun _ x => shift r.val (source b x)) i j measurable_id
    (mshift _ (msource _ (measurable_pi_apply _)))

@[fun_prop] theorem measurable_change (i j : Row) (b : Bool) (a : Stream) :
    Measurable (changeRow i j b a) :=
  mrow (f:=fun _ x => mult a (source b x)) i j measurable_id
    (mmult measurable_const (msource _ (measurable_pi_apply _)))

theorem shift_add (t : ℕ) (u v : Stream) : shift t (u+v) = shift t u + shift t v := by
  funext k
  by_cases h : t ≤ k <;> simp [shift,h]

theorem row_affine {i j : Row} (h : i ≠ j) {f g : Stream → Stream}
    (hm : Measurable (rowOp i j f)) (hf : ∀ x y, f (x+y) = f x + g y) :
    MeasurePreserving (rowOp i j f) fair fair := by
  apply affine_law hm
  intro b
  refine ⟨rowOp i j g b,?_⟩
  intro x
  funext k
  by_cases hk : k = i
  · simp [rowOp,hk,h.symm,hf]
    have hh : g (b j) + g (b j) = 0 := by ext; simp [CharTwo.add_self_eq_zero]
    calc
      _ = x i + f (x j) + b i + (g (b j)+g (b j)) := by abel
      _ = _ := by rw [hh,add_zero]
  · simp [rowOp,hk]

theorem gen_inv {i j : Row} (h : i ≠ j) (b : Bool) (r : Fin 5) :
    Function.Involutive (gen i j b r) := row_inv h _

theorem gen_law {i j : Row} (h : i ≠ j) (b : Bool) (r : Fin 5) :
    MeasurePreserving (gen i j b r) fair fair := by
  cases b
  · exact row_affine h (g:=fun _ => 0) (measurable_gen i j false r)
      (by intros; simp [source])
  · exact row_affine h (g:=shift r.val) (measurable_gen i j true r) (shift_add _)

theorem gen_prefix (n : ℕ) {i j : Row} (h : i ≠ j) (b : Bool) (r : Fin 5) {x y : X} :
    trunc n (gen i j b r x) = trunc n (gen i j b r y) ↔ trunc n x = trunc n y := by
  rw [trunc_gen,trunc_gen]
  exact (row_inv h (fun u : Word n => lag r.val (src b u))).injective.eq_iff

end TruthMines.Martin
