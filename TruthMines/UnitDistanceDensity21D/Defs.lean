import TruthMines.Core.Geometry.EuclideanPeriodization

/-!
# Definitions for Unit-Distance-Avoiding Density and Measurable Colorings in `ℝ²¹`

Specializes the canonical dimension-generic definitions of `TruthMines.Core.Geometry.EuclideanPeriodization`
to dimension `d = 21`:

* `Space21 = EuclideanSpace ℝ (Fin 21)` and centered cubes `centeredCube L = [-L/2, L/2]²¹`.
* `IsUnitDistanceAvoiding`, `cubeDensityAt`, `upperCubeDensity`, `unitDistanceDensitySet`, and
  `unitDistanceSupremeDensity` (`m₁(ℝ²¹)`).
* `IsMeasurableUnitDistanceColoring` and `measurableChromaticNumber` (`χ_m(ℝ²¹)`).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity21D

open MeasureTheory

/-- Twenty-one-dimensional Euclidean space `ℝ²¹` equipped with the `L²` norm. -/
abbrev Space21 : Type := TruthMines.Core.EuclideanPeriodization.Space 21

/-- The closed centered cube `[-L / 2, L / 2]²¹` of side length `L` in `ℝ²¹`. -/
abbrev centeredCube (L : ℝ) : Set Space21 :=
  TruthMines.Core.EuclideanPeriodization.centeredCube 21 L

/-- A subset `A ⊆ ℝ²¹` avoids unit distances if no two points of `A` lie at Euclidean distance `1`. -/
abbrev IsUnitDistanceAvoiding (A : Set Space21) : Prop :=
  TruthMines.Core.EuclideanPeriodization.IsUnitDistanceAvoiding (d := 21) A

/-- Normalized volume fraction of `A` inside `[-L / 2, L / 2]²¹`. -/
noncomputable abbrev cubeDensityAt (A : Set Space21) (L : ℝ) : ℝ :=
  TruthMines.Core.EuclideanPeriodization.cubeDensityAt (d := 21) A L

/-- Centered-cube upper density `d̄(A) = limsup_{L → ∞} vol(A ∩ [-L/2, L/2]²¹) / L²¹`. -/
noncomputable abbrev upperCubeDensity (A : Set Space21) : ℝ :=
  TruthMines.Core.EuclideanPeriodization.upperCubeDensity (d := 21) A

/-- Centered-cube upper densities of all Lebesgue-measurable unit-distance-avoiding subsets of `ℝ²¹`. -/
def unitDistanceDensitySet : Set ℝ :=
  TruthMines.Core.EuclideanPeriodization.unitDistanceDensitySet 21

/-- Supreme centered-cube upper density `m₁(ℝ²¹)` over all Lebesgue-measurable unit-distance-avoiding
subsets of `ℝ²¹`. -/
noncomputable abbrev unitDistanceSupremeDensity : ℝ :=
  TruthMines.Core.EuclideanPeriodization.unitDistanceSupremeDensity 21

/-- Proper Lebesgue-measurable `k`-coloring of the unit-distance graph of `ℝ²¹`. -/
abbrev IsMeasurableUnitDistanceColoring (k : ℕ) (c : Space21 → Fin k) : Prop :=
  TruthMines.Core.EuclideanPeriodization.IsMeasurableUnitDistanceColoring (d := 21) k c

/-- Measurable chromatic number `χ_m(ℝ²¹)` of twenty-one-dimensional Euclidean space. -/
noncomputable abbrev measurableChromaticNumber : ℕ :=
  TruthMines.Core.EuclideanPeriodization.measurableChromaticNumber 21

theorem not_exists_measurableUnitDistanceColoring_of_supreme_le {k : ℕ} {B : ℝ}
    (hB : unitDistanceSupremeDensity ≤ B) (hB_nn : 0 ≤ B) (hkB : (k : ℝ) * B < 1) :
    ¬ ∃ c : Space21 → Fin k, IsMeasurableUnitDistanceColoring k c := by
  rintro ⟨c, hc⟩
  have hge := TruthMines.Core.EuclideanPeriodization.card_ge_of_measurable_coloring
    hc hB hB_nn hkB
  omega

theorem measurableChromaticNumber_ge_of_supreme_le {m : ℕ} {B : ℝ}
    (hB : unitDistanceSupremeDensity ≤ B) (hB_nn : 0 ≤ B) (hmB : (m : ℝ) * B < 1) :
    m + 1 ≤ measurableChromaticNumber :=
  TruthMines.Core.EuclideanPeriodization.measurableChromaticNumber_ge_of_supreme_le hB hB_nn hmB

end TruthMines.UnitDistanceDensity21D
