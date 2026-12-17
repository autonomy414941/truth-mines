module

public import TruthMines.Martin.Multiply
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Simultaneous row operations on two triples -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory
namespace TruthMines.Martin

variable {n : ℕ}


abbrev Row := Option Bool
abbrev Rows (A : Type) := Row → A
abbrev X := Rows Stream
abbrev Block (n : ℕ) := Rows (Word n)

def both {A B : Type} (f : A → B) : A × A → B × B := Prod.map f f

theorem inv_both {A : Type} {f : A → A} (h : Function.Involutive f) :
    Function.Involutive (both f) := fun _ => Prod.ext (h _) (h _)

def rowOp {A : Type} [Add A] (i j : Row) (f : A → A) (x : Rows A) : Rows A :=
  fun k => if k = i then x k + f (x j) else x k

theorem row_inv {ι : Type} {i j : Row} (h : i ≠ j) (f : (ι → Bit) → (ι → Bit)) :
    Function.Involutive (rowOp i j f) := by
  intro x
  funext k l
  by_cases hk : k = i <;> simp [rowOp,hk,h.symm]

theorem row_comp {ι : Type} {i j : Row} (h : i ≠ j) (f g : (ι → Bit) → (ι → Bit)) :
    rowOp i j (fun x => f x + g x) = rowOp i j g ∘ rowOp i j f := by
  funext x k
  by_cases hk : k = i <;> simp [rowOp,hk,h.symm,add_assoc]

def trunc (n : ℕ) (x : X) : Block n := fun i => cut n (x i)

theorem trunc_row (n : ℕ) (i j : Row) {f : Stream → Stream} {g : Word n → Word n}
    (h : ∀ x, cut n (f x) = g (cut n x)) (x : X) :
    trunc n (rowOp i j f x) = rowOp i j g (trunc n x) := by
  funext k
  by_cases hk : k = i
  · simp only [trunc,rowOp,hk,ite_true]
    rw [← h]
    rfl
  · simp [trunc,rowOp,hk]

variable (e : Equiv.Perm Row) (u : Word n → Word n)

/-- Add two independent multiples of an untouched source to the other rows.
The source is either the remaining row or the constant polynomial one. -/
def panel (a : Twin n) (x : Block n) : Block n :=
  fun r => match e.symm r with
    | none => x r
    | some b => x r + conv (a b) (u (x (e none)))

@[simp] theorem panel_source (a : Twin n) (x : Block n) :
    panel e u a x (e none) = x (e none) := by simp [panel]

@[simp] theorem panel_row (a : Twin n) (x : Block n) (b : Bool) :
    panel e u a x (e (some b)) = x (e (some b)) + conv (a b) (u (x (e none))) := by simp [panel]

theorem panel_zero (x : Block n) : panel e u 0 x = x := by
  funext r
  obtain ⟨_|b,rfl⟩ := e.surjective r <;> simp [conv_zero]

theorem panel_add (a b : Twin n) (x : Block n) :
    panel e u (a+b) x = panel e u a (panel e u b x) := by
  funext r
  obtain ⟨_|k,rfl⟩ := e.surjective r <;> simp [conv_add,add_comm,add_left_comm]

def mix (i : Bool) (t : ℕ) : Block n → Block n :=
  rowOp (e (some i)) (e (some (!i))) (lag t)

theorem mix_inv (i : Bool) (t : ℕ) : Function.Involutive (mix (n:=n) e i t) :=
  row_inv (by simp) _

theorem panel_conj (a : Twin n) (x : Block n) (i : Bool) (t : ℕ) :
    mix e i t (panel e u a x) = panel e u (shear i t a) (mix e i t x) := by
  funext r
  obtain ⟨_|k,rfl⟩ := e.surjective r
  · simp [mix,rowOp]
  · by_cases hk : k = i
    · simp [mix,rowOp,hk,shear,conv_add,lag_add,conv_lag,add_comm,add_left_comm]
    · simp [mix,rowOp,hk,shear]

def rowFrame : Frame n (Block n × Block n) where
  P a := both (panel e u a)
  S i j := both (mix e i (j.val+1))
  zero _ := Prod.ext (panel_zero _ _ _) (panel_zero _ _ _)
  add _ _ _ := Prod.ext (panel_add _ _ _ _ _) (panel_add _ _ _ _ _)
  inv i _ := inv_both (mix_inv e i _)
  conj _ _ _ _ := Prod.ext (panel_conj _ _ _ _ _ _) (panel_conj _ _ _ _ _ _)

def solo (i : Bool) (a : Word n) : Twin n := fun b => if b = i then a else 0

theorem panel_solo (i : Bool) (a : Word n) :
    panel e u (solo i a) = rowOp (e (some i)) (e none) (fun x => conv a (u x)) := by
  funext x r
  obtain ⟨_|k,rfl⟩ := e.surjective r
  · simp [rowOp]
  · by_cases h : k = i <;> simp [rowOp,solo,h,conv_zero]

theorem panel_unit (i : Bool) (k : ℕ) :
    panel e u (unitTwin n i k) = rowOp (e (some i)) (e none) (fun x => lag k (u x)) := by
  rw [show unitTwin n i k = solo i (unitWord n k) from rfl, panel_solo]
  simp only [conv_unit]

end TruthMines.Martin
