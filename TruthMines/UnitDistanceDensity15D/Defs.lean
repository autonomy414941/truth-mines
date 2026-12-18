import TruthMines.Core.Geometry.EuclideanPeriodization

/-!
# Definitions for Unit-Distance-Avoiding Density and Measurable Colorings in `ℝ¹⁵`

Specializes the canonical dimension-generic definitions of `TruthMines.Core.Geometry.EuclideanPeriodization`
to dimension `d = 15`:

* `Space15 = EuclideanSpace ℝ (Fin 15)` and centered cubes `centeredCube L = [-L/2, L/2]¹⁵`.
* `IsUnitDistanceAvoiding`, `cubeDensityAt`, `upperCubeDensity`, `unitDistanceDensitySet`, and
  `unitDistanceSupremeDensity` (`m₁(ℝ¹⁵)`).
* `IsMeasurableUnitDistanceColoring` and `measurableChromaticNumber` (`χ_m(ℝ¹⁵)`).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity15D

open MeasureTheory

/-- Fifteen-dimensional Euclidean space `ℝ¹⁵` equipped with the `L²` norm. -/
abbrev Space15 : Type := TruthMines.Core.EuclideanPeriodization.Space 15

/-- The closed centered cube `[-L / 2, L / 2]¹⁵` of side length `L` in `ℝ¹⁵`. -/
abbrev centeredCube (L : ℝ) : Set Space15 :=
  TruthMines.Core.EuclideanPeriodization.centeredCube 15 L

/-- A subset `A ⊆ ℝ¹⁵` avoids unit distances if no two points of `A` lie at Euclidean distance `1`. -/
abbrev IsUnitDistanceAvoiding (A : Set Space15) : Prop :=
  TruthMines.Core.EuclideanPeriodization.IsUnitDistanceAvoiding (d := 15) A

/-- Normalized volume fraction of `A` inside `[-L / 2, L / 2]¹⁵`. -/
noncomputable abbrev cubeDensityAt (A : Set Space15) (L : ℝ) : ℝ :=
  TruthMines.Core.EuclideanPeriodization.cubeDensityAt (d := 15) A L

/-- Centered-cube upper density `d̄(A) = limsup_{L → ∞} vol(A ∩ [-L/2, L/2]¹⁵) / L¹⁵`. -/
noncomputable abbrev upperCubeDensity (A : Set Space15) : ℝ :=
  TruthMines.Core.EuclideanPeriodization.upperCubeDensity (d := 15) A

/-- Centered-cube upper densities of all Lebesgue-measurable unit-distance-avoiding subsets of `ℝ¹⁵`. -/
def unitDistanceDensitySet : Set ℝ :=
  TruthMines.Core.EuclideanPeriodization.unitDistanceDensitySet 15

/-- Supreme centered-cube upper density `m₁(ℝ¹⁵)` over all Lebesgue-measurable unit-distance-avoiding
subsets of `ℝ¹⁵`. -/
noncomputable abbrev unitDistanceSupremeDensity : ℝ :=
  TruthMines.Core.EuclideanPeriodization.unitDistanceSupremeDensity 15

/-- Proper Lebesgue-measurable `k`-coloring of the unit-distance graph of `ℝ¹⁵`. -/
abbrev IsMeasurableUnitDistanceColoring (k : ℕ) (c : Space15 → Fin k) : Prop :=
  TruthMines.Core.EuclideanPeriodization.IsMeasurableUnitDistanceColoring (d := 15) k c

/-- Measurable chromatic number `χ_m(ℝ¹⁵)` of fifteen-dimensional Euclidean space. -/
noncomputable abbrev measurableChromaticNumber : ℕ :=
  TruthMines.Core.EuclideanPeriodization.measurableChromaticNumber 15

theorem not_exists_measurableUnitDistanceColoring_of_supreme_le {k : ℕ} {B : ℝ}
    (hB : unitDistanceSupremeDensity ≤ B) (hB_nn : 0 ≤ B) (hkB : (k : ℝ) * B < 1) :
    ¬ ∃ c : Space15 → Fin k, IsMeasurableUnitDistanceColoring k c := by
  rintro ⟨c, hc⟩
  have hge := TruthMines.Core.EuclideanPeriodization.card_ge_of_measurable_coloring
    hc hB hB_nn hkB
  omega

theorem measurableChromaticNumber_ge_of_supreme_le {m : ℕ} {B : ℝ}
    (hB : unitDistanceSupremeDensity ≤ B) (hB_nn : 0 ≤ B) (hmB : (m : ℝ) * B < 1) :
    m + 1 ≤ measurableChromaticNumber :=
  TruthMines.Core.EuclideanPeriodization.measurableChromaticNumber_ge_of_supreme_le hB hB_nn hmB

end TruthMines.UnitDistanceDensity15D
