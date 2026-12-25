module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Binary streams and signs -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory
namespace TruthMines.Results.Martin

abbrev Bit := ZMod 2
abbrev Word (n : ℕ) := Fin n → Bit
theorem bit_cases (b : Bit) : b = 0 ∨ b = 1 := by revert b; decide

@[simp] theorem bit_cancel (u v : Bit) : u + v + v = u := by
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]

def sign (b : Bit) : ℝ := if b = 0 then 1 else -1

@[simp] theorem sign_zero : sign 0 = 1 := by simp [sign]
@[simp] theorem sign_one : sign 1 = -1 := by simp [sign]

theorem sign_add (a b : Bit) : sign (a+b) = sign a * sign b := by
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;>
    simp [show (1:Bit)+1 = 0 by decide]

abbrev Stream := ℕ → Bit

def cut (n : ℕ) (x : Stream) : Word n := fun i => x i.val
abbrev Row := Option Bool
abbrev Rows (A : Type) := Row → A
abbrev X := Rows Stream
abbrev Block (n : ℕ) := Rows (Word n)

def trunc (n : ℕ) (x : X) : Block n := fun i => cut n (x i)

end TruthMines.Results.Martin
