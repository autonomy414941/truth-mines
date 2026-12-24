module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Section
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases

/-!
# The four differences on the rational local system

The individual integral actions from Lattice are used here. Each
difference has its image in a real multiplication line.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open TruthMines.MixedRamification
open Matrix Entries
open scoped Matrix

namespace Bend


abbrev RatEight := Fin 8 → ℚ

def move (a : Sq 8) : Module.End ℚ RatEight := (scalar ℚ a).mulVecLin

def difference (a : Sq 8) (v : RatEight) := v - move a v

def pLine (x y : ℚ) : RatEight := ![x, y, 0, 0, 0, 0, 0, 0]
def rLine (x y : ℚ) : RatEight := ![0, 0, x, y, 0, 0, 0, 0]
def sLine (x y : ℚ) : RatEight := ![0, 0, 0, 0, x, y, 0, 0]
def tLine (x y : ℚ) : RatEight := ![0, 0, 0, 0, 0, 0, x, y]

theorem pMove (v : RatEight) :
    difference axis1 v = pLine (2*v 0 + v 3 + 2*v 5 + v 7)
      (2*v 1 + v 2 + v 3 + 2*v 4 + 2*v 5 + v 6 + v 7) := by
  funext i
  fin_cases i <;>
    simp [difference, pLine, move, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      scalar_apply, axis1, Entries.read] <;> ring

theorem rMove (v : RatEight) :
    difference axis2 v = rLine (2*v 0 + 5*v 1 + 2*v 2 + 3*v 4 + 2*v 5 + 3*v 6 + 2*v 7)
      (5*v 0 + 7*v 1 + 2*v 3 + 2*v 4 + 5*v 5 + 2*v 6 + 5*v 7) := by
  funext i
  fin_cases i <;>
    simp [difference, rLine, move, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      scalar_apply, axis2, Entries.read] <;> ring

theorem sMove (v : RatEight) :
    difference axis3 v = sLine (2*v 1 + v 2 + 2*v 4 + v 6 + v 7)
      (2*v 0 + 2*v 1 + v 3 + 2*v 5 + v 6 + 2*v 7) := by
  funext i
  fin_cases i <;>
    simp [difference, sLine, move, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      scalar_apply, axis3, Entries.read] <;> ring

theorem tMove (v : RatEight) :
    difference axis4 v = tLine (v 1 + v 2 + v 4 + v 5 + 2*v 6)
      (v 0 + v 1 + v 3 + v 4 + 2*v 5 + 2*v 7) := by
  funext i
  fin_cases i <;>
    simp [difference, tLine, move, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      scalar_apply, axis4, Entries.read] <;> ring

theorem independent (x y : ℚ) (h : x ≠ 0 ∨ y ≠ 0) :
    x^2 + x*y - y^2 ≠ 0 := by
  intro e
  by_cases hy : y = 0
  · simp [hy] at h e
    exact h e
  have ns : ¬ IsSquare (5 : ℚ) := by norm_num
  apply ns
  refine ⟨(2*x+y)/y, ?_⟩
  field_simp
  linarith only [e]

end Bend

end

end TruthMines.ElevenTwist
