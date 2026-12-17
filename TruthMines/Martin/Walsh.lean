module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Walsh analysis on a pair of finite binary words -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory
namespace TruthMines.Martin

variable {n : ℕ}

abbrev Bit := ZMod 2
abbrev Word (n : ℕ) := Fin n → Bit
abbrev Twin (n : ℕ) := Bool → Word n

theorem bit_cases (b : Bit) : b = 0 ∨ b = 1 := by revert b; decide

@[simp] theorem bit_cancel (u v : Bit) : u + v + v = u := by
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]

def sign (b : Bit) : ℝ := if b = 0 then 1 else -1

@[simp] theorem sign_zero : sign 0 = 1 := by simp [sign]
@[simp] theorem sign_one : sign 1 = -1 := by simp [sign]

theorem sign_add (a b : Bit) : sign (a+b) = sign a * sign b := by
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;>
    simp [show (1:Bit)+1 = 0 by decide]

def unitWord (n k : ℕ) : Word n := fun i => if i.val = k then 1 else 0
def unitTwin (n : ℕ) (b : Bool) (k : ℕ) : Twin n :=
  fun i => if i = b then unitWord n k else 0

def inner (d a : Twin n) := ∑ b, ∑ i, d b i * a b i

theorem inner_unit (d : Twin n) (b : Bool) (i : Fin n) :
    inner d (unitTwin n b i.val) = d b i := by
  rw [inner, Finset.sum_eq_single b]
  · simp [unitTwin, unitWord, ← Fin.ext_iff]
  · intro j _ hj
    simp [unitTwin, hj]
  · simp

theorem inner_comm (d a : Twin n) : inner d a = inner a d := by
  simp only [inner, mul_comm]

theorem inner_add (d a b : Twin n) : inner d (a+b) = inner d a + inner d b := by
  simp [inner, mul_add, Finset.sum_add_distrib]

theorem signs_cancel (a : Twin n) (ha : a ≠ 0) : ∑ d, sign (inner d a) = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hi
  have he : a i j = 1 := (bit_cases _).resolve_left hj
  let e := unitTwin n i j
  have hh := Equiv.sum_comp (Equiv.addRight e) (fun d => sign (inner d a))
  have hs (d : Twin n) : sign (inner (d+e) a) = -sign (inner d a) := by
    rw [inner_comm, inner_add, show inner a e = 1 from (inner_unit a i j).trans he, sign_add,
      sign_one, inner_comm, mul_neg_one]
  simp only [Equiv.coe_addRight,hs, Finset.sum_neg_distrib] at hh
  linarith

theorem signs_orthogonal (a b : Twin n) :
    (∑ d, sign (inner d a) * sign (inner d b)) =
      if a = b then (Fintype.card (Twin n) : ℝ) else 0 := by
  simp_rw [← sign_add, ← inner_add]
  split
  next h =>
    subst b
    have hz : a+a = 0 := by ext; simp [CharTwo.add_self_eq_zero]
    rw [hz]
    simp [inner]
  next h =>
    apply signs_cancel
    intro he
    apply h
    have hb : b+b = 0 := by ext; simp [CharTwo.add_self_eq_zero]
    calc
      a = a+(b+b) := by rw [hb, add_zero]
      _ = b := by rw [← add_assoc, he, zero_add]

def hat (w : Twin n → ℝ) (d : Twin n) := ∑ a, sign (inner d a) * w a

theorem parseval (w : Twin n → ℝ) :
    ∑ d, (hat w d)^2 = (Fintype.card (Twin n) : ℝ) * ∑ a, (w a)^2 := by
  calc
    _ = ∑ a, ∑ b, ∑ d, (sign (inner d a)*sign (inner d b))*(w a*w b) := by
      simp only [hat, sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro d _
      ring
    _ = _ := by
      simp_rw [← Finset.sum_mul, signs_orthogonal]
      simp [ite_mul, sq, Finset.mul_sum]

theorem hat_add_input (w : Twin n → ℝ) (a d : Twin n) :
    hat (fun b => w (b+a)) d = sign (inner d a) * hat w d := by
  rw [hat, hat, Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.addRight a)
  intro b
  simp only [Equiv.coe_addRight, inner_add, sign_add]
  rcases bit_cases (inner d a) with h | h <;> simp [h]


end TruthMines.Martin
