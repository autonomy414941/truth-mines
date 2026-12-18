import TruthMines.Core.Geometry.EuclideanPeriodization

/-!
# Definitions for Unit-Distance-Avoiding Density and Measurable Colorings in `ℝ²³`

Specializes the canonical dimension-generic definitions of `TruthMines.Core.Geometry.EuclideanPeriodization`
to dimension `d = 23`:

* `Space23 = EuclideanSpace ℝ (Fin 23)` and centered cubes `centeredCube L = [-L/2, L/2]²³`.
* `IsUnitDistanceAvoiding`, `cubeDensityAt`, `upperCubeDensity`, `unitDistanceDensitySet`, and
  `unitDistanceSupremeDensity` (`m₁(ℝ²³)`).
* `IsMeasurableUnitDistanceColoring` and `measurableChromaticNumber` (`χ_m(ℝ²³)`).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity23D

open MeasureTheory

/-- Twenty-three-dimensional Euclidean space `ℝ²³` equipped with the `L²` norm. -/
abbrev Space23 : Type := TruthMines.Core.EuclideanPeriodization.Space 23

/-- The closed centered cube `[-L / 2, L / 2]²³` of side length `L` in `ℝ²³`. -/
abbrev centeredCube (L : ℝ) : Set Space23 :=
  TruthMines.Core.EuclideanPeriodization.centeredCube 23 L

/-- A subset `A ⊆ ℝ²³` avoids unit distances if no two points of `A` lie at Euclidean distance `1`. -/
abbrev IsUnitDistanceAvoiding (A : Set Space23) : Prop :=
  TruthMines.Core.EuclideanPeriodization.IsUnitDistanceAvoiding (d := 23) A

/-- Normalized volume fraction of `A` inside `[-L / 2, L / 2]²³`. -/
noncomputable abbrev cubeDensityAt (A : Set Space23) (L : ℝ) : ℝ :=
  TruthMines.Core.EuclideanPeriodization.cubeDensityAt (d := 23) A L

/-- Centered-cube upper density `d̄(A) = limsup_{L → ∞} vol(A ∩ [-L/2, L/2]²³) / L²³`. -/
noncomputable abbrev upperCubeDensity (A : Set Space23) : ℝ :=
  TruthMines.Core.EuclideanPeriodization.upperCubeDensity (d := 23) A

/-- Centered-cube upper densities of all Lebesgue-measurable unit-distance-avoiding subsets of `ℝ²³`. -/
def unitDistanceDensitySet : Set ℝ :=
  TruthMines.Core.EuclideanPeriodization.unitDistanceDensitySet 23

/-- Supreme centered-cube upper density `m₁(ℝ²³)` over all Lebesgue-measurable unit-distance-avoiding
subsets of `ℝ²³`. -/
noncomputable abbrev unitDistanceSupremeDensity : ℝ :=
  TruthMines.Core.EuclideanPeriodization.unitDistanceSupremeDensity 23

/-- Proper Lebesgue-measurable `k`-coloring of the unit-distance graph of `ℝ²³`. -/
abbrev IsMeasurableUnitDistanceColoring (k : ℕ) (c : Space23 → Fin k) : Prop :=
  TruthMines.Core.EuclideanPeriodization.IsMeasurableUnitDistanceColoring (d := 23) k c

/-- Measurable chromatic number `χ_m(ℝ²³)` of twenty-three-dimensional Euclidean space. -/
noncomputable abbrev measurableChromaticNumber : ℕ :=
  TruthMines.Core.EuclideanPeriodization.measurableChromaticNumber 23

theorem not_exists_measurableUnitDistanceColoring_of_supreme_le {k : ℕ} {B : ℝ}
    (hB : unitDistanceSupremeDensity ≤ B) (hB_nn : 0 ≤ B) (hkB : (k : ℝ) * B < 1) :
    ¬ ∃ c : Space23 → Fin k, IsMeasurableUnitDistanceColoring k c := by
  rintro ⟨c, hc⟩
  have hge := TruthMines.Core.EuclideanPeriodization.card_ge_of_measurable_coloring
    hc hB hB_nn hkB
  omega

theorem measurableChromaticNumber_ge_of_supreme_le {m : ℕ} {B : ℝ}
    (hB : unitDistanceSupremeDensity ≤ B) (hB_nn : 0 ≤ B) (hmB : (m : ℝ) * B < 1) :
    m + 1 ≤ measurableChromaticNumber :=
  TruthMines.Core.EuclideanPeriodization.measurableChromaticNumber_ge_of_supreme_le hB hB_nn hmB

end TruthMines.UnitDistanceDensity23D
