module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Congruence
public import Mathlib.Tactic.NormNum

/-!
# Two multiplier changes and their rational diagonal forms

Twisting by 2 + u moves the obstruction at three to five. Twisting by
3 + 2u instead gives the simultaneous comparison space. The three
operators commute with both multipliers.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

open Matrix
open scoped Matrix

def twist : Rect 6 6 := Entries.read 6 6
  [[-12, -6, -12, -18, -9, -12],
   [-6, -18, -21, -24, -12, -21],
   [-12, -21, -7, -8, -4, -7],
   [-18, -24, -8, -12, -6, -8],
   [-9, -12, -4, -6, -4, -2],
   [-12, -21, -7, -8, -2, -6]]

theorem relation_twist : (2 : ℤ) • twist = source * ((4 : ℤ) • 1 + unitTwice) := by
  apply Entries.ext
  rw [Entries.product_eval]
  decide +kernel

theorem relation_eleven : partner = source * ((3 : ℤ) • 1 + unitTwice) := by
  apply Entries.ext
  rw [Entries.product_eval]
  decide +kernel

theorem multiplier_polynomial : unitTwice * unitTwice = (2 : ℤ) • unitTwice + (4 : ℤ) • 1 := by
  apply Entries.ext
  rw [Entries.product_eval]
  decide +kernel

theorem multiplier_commutes :
    unitTwice * local1 = local1 * unitTwice ∧
    unitTwice * local2 = local2 * unitTwice ∧
    unitTwice * local3 = local3 * unitTwice := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Entries.ext <;>
    rw [Entries.product_eval, Entries.product_eval] <;> decide +kernel

def normal (b c : ℤ) : Sq 6 := diagonal ![1, 1, -2, -b, c, -1]

variable (K : Type) [Field K] [CharZero K]

private def sourceColumns : Rect 6 6 := Entries.read 6 6
  [[0, 0, 0, 0, 32, 0],
   [0, -3, 0, 4, -24, -1],
   [-12, 10, 0, 0, 72, 14],
   [0, -2, 0, 0, -48, -6],
   [8, 6, 0, -24, 0, 2],
   [12, 1, -8, -12, 0, -5]]

private theorem source_congruence :
    sourceColumnsᵀ * source * sourceColumns = (8 : ℤ)^2 • normal 6 (-60) := by
  apply Entries.ext
  rw [Entries.product_eval, Entries.product_eval]
  decide +kernel

theorem source_normal :
    Nonempty ((form K (normal 6 (-60))).IsometryEquiv (form K source)) := by
  apply isometry K (by norm_num : (8 : ℤ) ≠ 0) source_congruence
  rw [normal, scalar_diagonal, Matrix.det_diagonal]
  norm_num [Fin.prod_univ_succ]

private def twistColumns : Rect 6 6 := Entries.read 6 6
  [[544, 0, -342, 1450, -70, -28],
   [-832, 0, 456, -1720, 520, -176],
   [1248, 960, -1254, 2970, 2730, 324],
   [-624, 0, 1077, -1515, -1155, 18],
   [0, 0, 120, 120, 1080, 240],
   [0, -960, -240, -240, -2160, -480]]

private theorem twist_congruence :
    twistColumnsᵀ * twist * twistColumns = (960 : ℤ)^2 • normal 5 (-10) := by
  apply Entries.ext
  rw [Entries.product_eval, Entries.product_eval]
  decide +kernel

theorem twist_normal :
    Nonempty ((form K (normal 5 (-10))).IsometryEquiv (form K twist)) := by
  apply isometry K (by norm_num : (960 : ℤ) ≠ 0) twist_congruence
  rw [normal, scalar_diagonal, Matrix.det_diagonal]
  norm_num [Fin.prod_univ_succ]

end

end TruthMines.MixedRamification
