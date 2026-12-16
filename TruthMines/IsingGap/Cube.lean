module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A spin configuration is a Boolean vector, with true representing plus.
The flip, even and odd projections in a single coordinate, and the
normalized two-point difference are independent of any probability law. -/

@[expose] public noncomputable section

open scoped Classical
open scoped symmDiff
open Finset
namespace TruthMines.IsingGap

variable {V : Type*}

abbrev State (V : Type*) := V → Bool
abbrev Obs (V : Type*) := State V → ℝ

def spin (i : V) (x : State V) : ℝ := if x i then 1 else -1

def rev (x : State V) : State V := fun i => !(x i)

@[simp] theorem rev_rev (x : State V) : rev (rev x) = x := by ext; simp [rev]

@[simp] theorem spin_rev (i : V) (x : State V) : spin i (rev x) = -spin i x := by
  simp [spin, rev]
  split <;> simp_all

@[simp] theorem spin_sq (i : V) (x : State V) : spin i x * spin i x = 1 := by
  unfold spin
  split <;> norm_num

@[simp] theorem spin_abs (i : V) (x : State V) : |spin i x| = 1 := by
  unfold spin
  split <;> norm_num

variable [DecidableEq V]

def flipAt (i : V) (x : State V) : State V := fun j => if i = j then !(x j) else x j

@[simp] theorem flip_twice (i : V) (x : State V) : flipAt i (flipAt i x) = x := by
  ext j
  by_cases h : i = j <;> simp [flipAt, h]

theorem flip_comm (i j : V) (x : State V) : flipAt i (flipAt j x) = flipAt j (flipAt i x) := by
  ext k
  by_cases hi : i = k <;> by_cases hj : j = k <;> simp [flipAt, hi, hj]

@[simp] theorem rev_flip (i : V) (x : State V) : rev (flipAt i x) = flipAt i (rev x) := by
  ext j
  by_cases h : i = j <;> simp [flipAt, rev, h]

@[simp] theorem spin_flip (i : V) (x : State V) : spin i (flipAt i x) = -spin i x := by
  unfold spin
  cases h : x i <;> simp [flipAt, h]

theorem spin_other {i j : V} (h : i ≠ j) (x : State V) : spin j (flipAt i x) = spin j x := by
  simp [spin, flipAt, h]

def refl (i : V) (f : Obs V) : Obs V := fun x => f (flipAt i x)

def avg (i : V) (f : Obs V) : Obs V := fun x => (f x + f (flipAt i x)) / 2

def part (i : V) (f : Obs V) : Obs V := fun x => (f x - f (flipAt i x)) / 2

def diff (i : V) (f : Obs V) : Obs V := spin i * part i f

theorem diff_apply (i : V) (f : Obs V) (x : State V) :
    diff i f x = spin i x * ((f x - f (flipAt i x)) / 2) := rfl

@[simp] theorem spin_diff (i : V) (f : Obs V) : spin i * diff i f = part i f := by
  ext x
  simp [diff, ← mul_assoc]

@[simp] theorem avg_flip (i : V) (f : Obs V) (x : State V) :
    avg i f (flipAt i x) = avg i f x := by simp [avg, add_comm]

@[simp] theorem diff_flip (i : V) (f : Obs V) (x : State V) :
    diff i f (flipAt i x) = diff i f x := by
  simp only [diff_apply, spin_flip, flip_twice]
  ring

@[simp] theorem diff_self (i : V) : diff i (spin i) = 1 := by
  ext x
  rw [diff_apply, spin_flip, Pi.one_apply]
  linarith [spin_sq i x]

theorem diff_other {i j : V} (h : i ≠ j) : diff i (spin j) = 0 := by
  ext x
  simp [diff_apply, spin_other h]

theorem diff_product (i : V) (f g : Obs V) :
    diff i (f * g) = avg i f * diff i g + diff i f * avg i g := by
  ext x
  simp only [diff_apply, avg, Pi.add_apply, Pi.mul_apply]
  ring

theorem diff_sub (i : V) (f g : Obs V) : diff i (f - g) = diff i f - diff i g := by
  ext x
  simp only [diff_apply, Pi.sub_apply]
  ring

theorem diff_scale (i : V) (a : ℝ) (f : Obs V) : diff i (a • f) = a • diff i f := by
  ext x
  simp only [diff_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem diff_diff (i j : V) (f : Obs V) : diff i (diff j f) = diff j (diff i f) := by
  by_cases h : i = j
  · rw [h]
  ext x
  simp only [diff_apply, spin_other h, spin_other (Ne.symm h), flip_comm j i]
  ring


theorem diff_part (i j : V) (f : Obs V) :
    diff i (part j f) = part j (diff i f) + (if i = j then diff i f else 0) := by
  by_cases h : i = j
  · subst j
    ext x
    simp [part, diff_apply]
    ring
  ext x
  simp only [part, diff_apply, spin_other (Ne.symm h), flip_comm j i, h,
    ↓reduceIte, add_zero]
  ring

theorem diff_sum {ι : Type*} (i : V) (s : Finset ι) (f : ι → Obs V) :
    diff i (∑ j ∈ s, f j) = ∑ j ∈ s, diff i (f j) := by
  ext x
  simp only [diff_apply, Finset.sum_apply, div_eq_mul_inv, mul_sum, ← sum_sub_distrib, sum_mul]

/-- Increasing in every single coordinate. -/
def Increasing (f : Obs V) := ∀ i x, 0 ≤ diff i f x

def Antisymmetric (f : Obs V) := ∀ x, f (rev x) = -f x

theorem sum_flip [Fintype V] (f : Obs V) (i : V) :
    (∑ x, f (flipAt i x)) = ∑ x, f x :=
  Equiv.sum_comp (Function.Involutive.toPerm _ (flip_twice i)) f

theorem sum_rev [Fintype V] (f : Obs V) : (∑ x, f (rev x)) = ∑ x, f x :=
  Equiv.sum_comp (Function.Involutive.toPerm _ rev_rev) f

end TruthMines.IsingGap
