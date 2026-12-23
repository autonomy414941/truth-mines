module

public import TruthMines.SevenMonodromy.Multipliers
public import TruthMines.SevenMonodromy.Congruence
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# The monodromy on rational vectors

The first three generators already act irreducibly. The sum with the
first involution maps into the last two coordinates, and the two
differences with the next generators recover the other coordinate
pairs.
-/

@[expose] public section


namespace TruthMines.SevenMonodromy

open Matrix
open scoped Matrix


noncomputable section

abbrev Six := Fin 6 → ℚ

def action (a : Sq 6) : Six →ₗ[ℚ] Six := (scalar ℚ a).mulVecLin

def axis (x y : ℚ) : Six := ![0, 0, 0, 0, x, y]
def head (x y : ℚ) : Six := ![x, y, 0, 0, 0, 0]
def middle (x y : ℚ) : Six := ![0, 0, x, y, 0, 0]

def P (v : Six) := v + action local0 v
def R (v : Six) := v - action local1 v
def S (v : Six) := v - action local2 v

theorem projection (v : Six) :
    P v = axis (v 0 - v 1 - v 2 + 2*v 4) (v 0 + 6*v 1 - v 3 + 2*v 5) := by
  funext i
  fin_cases i <;>
    simp [P, axis, action, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      scalar_apply, local0, Entries.read] <;> ring

theorem reflect₁ (v : Six) : R v = head (2*v 0 + v 4) (2*v 1 + v 5) := by
  funext i
  fin_cases i <;>
    simp [R, head, action, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      scalar_apply, local1, Entries.read] <;> ring

theorem reflect₂ (v : Six) :
    S v = ![-2*v 0-10*v 1+2*v 2+8*v 3-v 4-4*v 5,
      10*v 0+48*v 1-8*v 2-38*v 3+4*v 4+19*v 5,
      -2*v 0-12*v 1+4*v 2+10*v 3-2*v 4-5*v 5,
      12*v 0+58*v 1-10*v 2-46*v 3+5*v 4+23*v 5, 0, 0] := by
  funext i
  fin_cases i <;>
    simp [S, action, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      scalar_apply, local2, Entries.read] <;> ring

theorem norm_ne_zero (x y : ℚ) (h : x ≠ 0 ∨ y ≠ 0) : x^2 + 5*x*y + y^2 ≠ 0 := by
  intro e
  by_cases hy : y = 0
  · simp [hy] at h e
    exact h e
  have ns : ¬IsSquare (21 : ℚ) := by norm_num
  apply ns
  refine ⟨(2*x+5*y)/y, ?_⟩
  field_simp
  linarith only [e]

end

end TruthMines.SevenMonodromy
