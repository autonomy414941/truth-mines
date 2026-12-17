module

public import TruthMines.Martin.Walsh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Truncated shifts and contragredient elementary matrices -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory
namespace TruthMines.Martin

variable {n : ℕ}


def lag (t : ℕ) (x : Word n) : Word n := fun i =>
  if h : t ≤ i.val then x ⟨i.val-t,by omega⟩ else 0

def adv (t : ℕ) (x : Word n) : Word n := fun i =>
  if h : i.val+t < n then x ⟨i.val+t,h⟩ else 0

def shear (i : Bool) (t : ℕ) (x : Twin n) : Twin n := fun b =>
  if b = i then x b + lag t (x (!i)) else x b

def dual (i : Bool) (t : ℕ) (d : Twin n) : Twin n := fun b =>
  if b = i then d b else d b + adv t (d i)

theorem shear_sq (i : Bool) (t : ℕ) : Function.Involutive (shear (n:=n) i t) := by
  intro x
  funext b j
  cases i <;> cases b <;> simp [shear]

theorem dual_sq (i : Bool) (t : ℕ) : Function.Involutive (dual (n:=n) i t) := by
  intro x
  funext b j
  cases i <;> cases b <;> simp [dual]

theorem lag_adj (t : ℕ) (d x : Word n) :
    ∑ i, d i * lag t x i = ∑ j, adv t d j * x j := by
  calc
    _ = ∑ i, ∑ j : Fin n, if j.val+t = i.val then d i * x j else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      unfold lag
      split
      next h =>
        rw [Finset.sum_eq_single (⟨i.val-t,by omega⟩ : Fin n)]
        · simp [Nat.sub_add_cancel h]
        · intro j _ hj
          simp only [Ne, Fin.ext_iff] at hj
          simp [show j.val + t ≠ i.val by omega]
        · simp
      next h => simp [show ∀ j : Fin n, j.val + t ≠ i.val by intro j; omega]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      unfold adv
      split
      next h =>
        rw [Finset.sum_eq_single (⟨j.val+t,h⟩ : Fin n)]
        · simp
        · intro i _ hi
          simp only [Ne, Fin.ext_iff] at hi
          simp [show j.val + t ≠ i.val by omega]
        · simp
      next h => simp [show ∀ i : Fin n, j.val + t ≠ i.val by intro i; omega]

theorem inner_shear (i : Bool) (t : ℕ) (d a : Twin n) :
    inner d (shear i t a) = inner (dual i t d) a := by
  cases i <;>
    simp [inner, shear, dual, mul_add, add_mul, Finset.sum_add_distrib, lag_adj] <;> abel

theorem hat_shear (w : Twin n → ℝ) (i : Bool) (t : ℕ) (d : Twin n) :
    hat (fun a => w (shear i t a)) d = hat w (dual i t d) := by
  apply Fintype.sum_equiv (shear_sq i t).toPerm
  intro a
  change _ = sign (inner (dual i t d) (shear i t a)) * w _
  rw [inner_shear, dual_sq i t]
  rfl

end TruthMines.Martin
