import TruthMines.Core.Geometry.EuclideanPeriodization

/-!
# Definitions for Unit-Distance-Avoiding Density and Measurable Colorings in `ℝ²⁵`

Specializes the canonical dimension-generic definitions of `TruthMines.Core.Geometry.EuclideanPeriodization`
to dimension `d = 25`:

* `Space25 = EuclideanSpace ℝ (Fin 25)` and centered cubes `centeredCube L = [-L/2, L/2]²⁵`.
* `IsUnitDistanceAvoiding`, `cubeDensityAt`, `upperCubeDensity`, `unitDistanceDensitySet`, and
  `unitDistanceSupremeDensity` (`m₁(ℝ²⁵)`).
* `IsMeasurableUnitDistanceColoring` and `measurableChromaticNumber` (`χ_m(ℝ²⁵)`).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity25D

open MeasureTheory

/-- Twenty-five-dimensional Euclidean space `ℝ²⁵` equipped with the `L²` norm. -/
abbrev Space25 : Type := TruthMines.Core.EuclideanPeriodization.Space 25

/-- The closed centered cube `[-L / 2, L / 2]²⁵` of side length `L` in `ℝ²⁵`. -/
abbrev centeredCube (L : ℝ) : Set Space25 :=
  TruthMines.Core.EuclideanPeriodization.centeredCube 25 L

/-- A subset `A ⊆ ℝ²⁵` avoids unit distances if no two points of `A` lie at Euclidean distance `1`. -/
abbrev IsUnitDistanceAvoiding (A : Set Space25) : Prop :=
  TruthMines.Core.EuclideanPeriodization.IsUnitDistanceAvoiding (d := 25) A

/-- Normalized volume fraction of `A` inside `[-L / 2, L / 2]²⁵`. -/
noncomputable abbrev cubeDensityAt (A : Set Space25) (L : ℝ) : ℝ :=
  TruthMines.Core.EuclideanPeriodization.cubeDensityAt (d := 25) A L

/-- Centered-cube upper density `d̄(A) = limsup_{L → ∞} vol(A ∩ [-L/2, L/2]²⁵) / L²⁵`. -/
noncomputable abbrev upperCubeDensity (A : Set Space25) : ℝ :=
  TruthMines.Core.EuclideanPeriodization.upperCubeDensity (d := 25) A

/-- Centered-cube upper densities of all Lebesgue-measurable unit-distance-avoiding subsets of `ℝ²⁵`. -/
def unitDistanceDensitySet : Set ℝ :=
  TruthMines.Core.EuclideanPeriodization.unitDistanceDensitySet 25

/-- Supreme centered-cube upper density `m₁(ℝ²⁵)` over all Lebesgue-measurable unit-distance-avoiding
subsets of `ℝ²⁵`. -/
noncomputable abbrev unitDistanceSupremeDensity : ℝ :=
  TruthMines.Core.EuclideanPeriodization.unitDistanceSupremeDensity 25

/-- Proper Lebesgue-measurable `k`-coloring of the unit-distance graph of `ℝ²⁵`. -/
abbrev IsMeasurableUnitDistanceColoring (k : ℕ) (c : Space25 → Fin k) : Prop :=
  TruthMines.Core.EuclideanPeriodization.IsMeasurableUnitDistanceColoring (d := 25) k c

/-- Measurable chromatic number `χ_m(ℝ²⁵)` of twenty-five-dimensional Euclidean space. -/
noncomputable abbrev measurableChromaticNumber : ℕ :=
  TruthMines.Core.EuclideanPeriodization.measurableChromaticNumber 25

theorem not_exists_measurableUnitDistanceColoring_of_supreme_le {k : ℕ} {B : ℝ}
    (hB : unitDistanceSupremeDensity ≤ B) (hB_nn : 0 ≤ B) (hkB : (k : ℝ) * B < 1) :
    ¬ ∃ c : Space25 → Fin k, IsMeasurableUnitDistanceColoring k c := by
  rintro ⟨c, hc⟩
  have hge := TruthMines.Core.EuclideanPeriodization.card_ge_of_measurable_coloring
    hc hB hB_nn hkB
  omega

theorem measurableChromaticNumber_ge_of_supreme_le {m : ℕ} {B : ℝ}
    (hB : unitDistanceSupremeDensity ≤ B) (hB_nn : 0 ≤ B) (hmB : (m : ℝ) * B < 1) :
    m + 1 ≤ measurableChromaticNumber :=
  TruthMines.Core.EuclideanPeriodization.measurableChromaticNumber_ge_of_supreme_le hB hB_nn hmB

end TruthMines.UnitDistanceDensity25D
