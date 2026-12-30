module

public import Mathlib.Analysis.Normed.Group.AddCircle

/-! # Native unit-circle distance in real coordinates

This module contains only the existing unit additive-circle norm and its
two exact coordinate normal forms. It is the dependency of the public
result specifications; the reusable distance proof API is separate.
-/

@[expose] public section

namespace TruthMines.Core.Geometry.UnitCircleDistance

/-- Real-coordinate view of the native unit additive circle norm. -/
noncomputable abbrev distInt (x : ℝ) : ℝ := ‖(x : UnitAddCircle)‖

theorem distInt_eq_round (x : ℝ) : distInt x = |x - (round x : ℝ)| :=
  UnitAddCircle.norm_eq

theorem distInt_eq_fract (x : ℝ) : distInt x =
    min (Int.fract x) (1 - Int.fract x) := by
  rw [distInt_eq_round, abs_sub_round_eq_min]

end TruthMines.Core.Geometry.UnitCircleDistance
