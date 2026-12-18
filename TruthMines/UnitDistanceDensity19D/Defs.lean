import TruthMines.Core.Geometry.EuclideanPeriodization

/-!
# Definitions for Unit-Distance-Avoiding Density and Measurable Colorings in `ℝ¹⁹`

Specializes the canonical dimension-generic definitions of `TruthMines.Core.Geometry.EuclideanPeriodization`
to dimension `d = 19`:

* `Space19 = EuclideanSpace ℝ (Fin 19)` and centered cubes `centeredCube L = [-L/2, L/2]¹⁹`.
* `IsUnitDistanceAvoiding`, `cubeDensityAt`, `upperCubeDensity`, `unitDistanceDensitySet`, and
  `unitDistanceSupremeDensity` (`m₁(ℝ¹⁹)`).
* `IsMeasurableUnitDistanceColoring` and `measurableChromaticNumber` (`χ_m(ℝ¹⁹)`).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity19D

open MeasureTheory

/-- Nineteen-dimensional Euclidean space `ℝ¹⁹` equipped with the `L²` norm. -/
abbrev Space19 : Type := TruthMines.Core.EuclideanPeriodization.Space 19

/-- The closed centered cube `[-L / 2, L / 2]¹⁹` of side length `L` in `ℝ¹⁹`. -/
abbrev centeredCube (L : ℝ) : Set Space19 :=
  TruthMines.Core.EuclideanPeriodization.centeredCube 19 L

/-- A subset `A ⊆ ℝ¹⁹` avoids unit distances if no two points of `A` lie at Euclidean distance `1`. -/
abbrev IsUnitDistanceAvoiding (A : Set Space19) : Prop :=
  TruthMines.Core.EuclideanPeriodization.IsUnitDistanceAvoiding (d := 19) A

/-- Normalized volume fraction of `A` inside `[-L / 2, L / 2]¹⁹`. -/
noncomputable abbrev cubeDensityAt (A : Set Space19) (L : ℝ) : ℝ :=
  TruthMines.Core.EuclideanPeriodization.cubeDensityAt (d := 19) A L

/-- Centered-cube upper density `d̄(A) = limsup_{L → ∞} vol(A ∩ [-L/2, L/2]¹⁹) / L¹⁹`. -/
noncomputable abbrev upperCubeDensity (A : Set Space19) : ℝ :=
  TruthMines.Core.EuclideanPeriodization.upperCubeDensity (d := 19) A

/-- Centered-cube upper densities of all Lebesgue-measurable unit-distance-avoiding subsets of `ℝ¹⁹`. -/
def unitDistanceDensitySet : Set ℝ :=
  TruthMines.Core.EuclideanPeriodization.unitDistanceDensitySet 19

/-- Supreme centered-cube upper density `m₁(ℝ¹⁹)` over all Lebesgue-measurable unit-distance-avoiding
subsets of `ℝ¹⁹`. -/
noncomputable abbrev unitDistanceSupremeDensity : ℝ :=
  TruthMines.Core.EuclideanPeriodization.unitDistanceSupremeDensity 19

/-- Proper Lebesgue-measurable `k`-coloring of the unit-distance graph of `ℝ¹⁹`. -/
abbrev IsMeasurableUnitDistanceColoring (k : ℕ) (c : Space19 → Fin k) : Prop :=
  TruthMines.Core.EuclideanPeriodization.IsMeasurableUnitDistanceColoring (d := 19) k c

/-- Measurable chromatic number `χ_m(ℝ¹⁹)` of nineteen-dimensional Euclidean space. -/
noncomputable abbrev measurableChromaticNumber : ℕ :=
  TruthMines.Core.EuclideanPeriodization.measurableChromaticNumber 19

theorem not_exists_measurableUnitDistanceColoring_of_supreme_le {k : ℕ} {B : ℝ}
    (hB : unitDistanceSupremeDensity ≤ B) (hB_nn : 0 ≤ B) (hkB : (k : ℝ) * B < 1) :
    ¬ ∃ c : Space19 → Fin k, IsMeasurableUnitDistanceColoring k c := by
  rintro ⟨c, hc⟩
  have hge := TruthMines.Core.EuclideanPeriodization.card_ge_of_measurable_coloring
    hc hB hB_nn hkB
  omega

theorem measurableChromaticNumber_ge_of_supreme_le {m : ℕ} {B : ℝ}
    (hB : unitDistanceSupremeDensity ≤ B) (hB_nn : 0 ≤ B) (hmB : (m : ℝ) * B < 1) :
    m + 1 ≤ measurableChromaticNumber :=
  TruthMines.Core.EuclideanPeriodization.measurableChromaticNumber_ge_of_supreme_le hB hB_nn hmB

end TruthMines.UnitDistanceDensity19D
