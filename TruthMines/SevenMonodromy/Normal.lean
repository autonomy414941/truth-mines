module

public import TruthMines.SevenMonodromy.Congruence
public import Mathlib.Tactic.NormNum

/-!
# Normal forms for the three twists

All three isometries hold over every field of characteristic zero. The
first diagonal admits an explicit embedding in 3U + ⟨−2⟩. The remaining
two give the same local algebra at seven.
-/

@[expose] public section


namespace TruthMines.SevenMonodromy

open Matrix
open scoped Matrix

def firstDiag : Sq 6 := diagonal ![1, 1, -1, -1, -2, -42]

def splitDiag : Sq 6 := diagonal ![1, 1, -3, -7, -7, -1]

variable (K : Type) [Field K] [CharZero K]

private def untwistedColumns : Rect 6 6 := Entries.read 6 6
  [[-1128, -138, 441, -183, -1518, -336],
   [0, 54, -3, 69, 18, -168],
   [1504, -114, -839, -87, 1794, 2016],
   [-376, 66, 203, 51, -450, -504],
   [2256, -48, -864, -48, 2928, 3024],
   [336, -84, -126, -126, 420, 0]]

private theorem untwisted_congruence :
    untwistedColumnsᵀ * untwisted * untwistedColumns = (336 : ℤ)^2 • firstDiag := by
  apply Entries.ext
  rw [Entries.product_eval, Entries.product_eval]
  decide +kernel

theorem untwisted_normal :
    Nonempty ((form K firstDiag).IsometryEquiv (form K untwisted)) := by
  apply isometry K (by norm_num : (336 : ℤ) ≠ 0) untwisted_congruence
  rw [firstDiag, scalar_diagonal, Matrix.det_diagonal]
  norm_num [Fin.prod_univ_succ]

private def atSevenColumns : Rect 6 6 := Entries.read 6 6
  [[369, 135, 351, -147, -1029, 39],
   [0, 0, -36, -84, 42, -6],
   [-1593, -855, -1131, 2639, 3605, -239],
   [369, 207, 267, -623, -833, 59],
   [-738, -486, -582, 1022, 1862, -314],
   [0, 36, 24, 28, -56, 56]]

private theorem atSeven_congruence :
    atSevenColumnsᵀ * atSeven * atSevenColumns = (252 : ℤ)^2 • splitDiag := by
  apply Entries.ext
  rw [Entries.product_eval, Entries.product_eval]
  decide +kernel

theorem atSeven_normal :
    Nonempty ((form K splitDiag).IsometryEquiv (form K atSeven)) := by
  apply isometry K (by norm_num : (252 : ℤ) ≠ 0) atSeven_congruence
  rw [splitDiag, scalar_diagonal, Matrix.det_diagonal]
  norm_num [Fin.prod_univ_succ]

private def otherSevenColumns : Rect 6 6 := Entries.read 6 6
  [[0, 1260, 2724, 364, 1085, 193],
   [0, -210, -510, -28, -140, -52],
   [-6727, 7049, 8019, -6629, 15757, -5787],
   [1463, -1519, -1737, 1449, -3388, 1256],
   [0, 420, -1116, 280, 3458, 58],
   [0, -168, 144, -112, -854, 2]]

private theorem otherSeven_congruence :
    otherSevenColumnsᵀ * otherSeven * otherSevenColumns = (588 : ℤ)^2 • splitDiag := by
  apply Entries.ext
  rw [Entries.product_eval, Entries.product_eval]
  decide +kernel

theorem otherSeven_normal :
    Nonempty ((form K splitDiag).IsometryEquiv (form K otherSeven)) := by
  apply isometry K (by norm_num : (588 : ℤ) ≠ 0) otherSeven_congruence
  rw [splitDiag, scalar_diagonal, Matrix.det_diagonal]
  norm_num [Fin.prod_univ_succ]


end TruthMines.SevenMonodromy
