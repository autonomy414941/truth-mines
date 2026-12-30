module

public import TruthMines.Results.UnitDistanceDensity21D.Statement

/-!
# Auxiliary Definitions and Coloring Reductions for `ℝ²¹`

Building on `Space21`, `IsUnitDistanceAvoiding`, `upperCubeDensity`, `unitDistanceSupremeDensity`,
and `measurableChromaticNumber` from `Statement.lean`, this module provides auxiliary centered-cube
and coloring abbreviations together with the measurable chromatic lower-bound transfer lemmas.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity21D

/-- The closed centered cube `[-L / 2, L / 2]²¹` of side length `L` in `ℝ²¹`. -/
abbrev centeredCube (L : ℝ) : Set Space21 :=
  TruthMines.Core.Geometry.EuclideanPeriodization.centeredCube 21 L

/-- Proper Lebesgue-measurable `k`-coloring of the unit-distance graph of `ℝ²¹`. -/
abbrev IsMeasurableUnitDistanceColoring (k : ℕ) (c : Space21 → Fin k) : Prop :=
  TruthMines.Core.Geometry.EuclideanPeriodization.IsMeasurableUnitDistanceColoring (d := 21) k c

theorem not_exists_measurableUnitDistanceColoring_of_supreme_le {k : ℕ} {B : ℝ}
    (hB : unitDistanceSupremeDensity ≤ B) (hB_nn : 0 ≤ B) (hkB : (k : ℝ) * B < 1) :
    ¬ ∃ c : Space21 → Fin k, IsMeasurableUnitDistanceColoring k c := by
  rintro ⟨c, hc⟩
  have hge := TruthMines.Core.Geometry.EuclideanPeriodization.card_ge_of_measurable_coloring
    hc hB hB_nn hkB
  omega

theorem measurableChromaticNumber_ge_of_supreme_le {m : ℕ} {B : ℝ}
    (hB : unitDistanceSupremeDensity ≤ B) (hB_nn : 0 ≤ B) (hmB : (m : ℝ) * B < 1) :
    m + 1 ≤ measurableChromaticNumber :=
  TruthMines.Core.Geometry.EuclideanPeriodization.measurableChromaticNumber_ge_of_supreme_le hB hB_nn hmB

end TruthMines.Results.UnitDistanceDensity21D
