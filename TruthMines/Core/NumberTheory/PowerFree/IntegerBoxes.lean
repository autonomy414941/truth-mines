module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# Symmetric integer intervals

Finite integer boxes with real radii, their exact absolute-value membership
and their elementary cardinality bound.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.NumberTheory.PowerFree.IntegerBoxes

open Finset Real

def box (M : ℝ) : Finset ℤ := Icc (-⌊M⌋) ⌊M⌋

lemma mem_box {m : ℤ} {M : ℝ} : m ∈ box M ↔ |(m : ℝ)| ≤ M := by
  rw [box,mem_Icc,← abs_le,Int.le_floor,Int.cast_abs]

lemma card_box {M : ℝ} (hm : 0 ≤ M) : (#(box M) : ℝ) ≤ 2*M+1 := by
  have hp := Int.floor_nonneg.mpr hm
  rw [box,Int.card_Icc,← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  push_cast
  linarith [Int.floor_le M]

end TruthMines.Core.NumberTheory.PowerFree.IntegerBoxes
