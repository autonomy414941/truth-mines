module

public import TruthMines.Core.Geometry.EuclideanPeriodization

/-!
# Statements for 23D Unit-Distance-Avoiding Density and Chromatic Number

Specializes `TruthMines.Core.Geometry.EuclideanPeriodization` to dimension `d = 23` and declares
the three headline claims:

* `Claim.unitDistanceDensity23DBound17Div100000000` (`m₁(ℝ²³) ≤ 17 / 100000000`)
* `Claim.unitDistanceAvoiding23DMeasurableSetBound17Div100000000`
* `Claim.measurableChromaticNumber23DAtLeast5882353` (`χ_m(ℝ²³) ≥ 5882353`)
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity23D

open MeasureTheory

/-- Twenty-three-dimensional Euclidean space `ℝ²³` equipped with the `L²` norm. -/
abbrev Space23 : Type := TruthMines.Core.Geometry.EuclideanPeriodization.Space 23

/-- The closed centered cube `[-L / 2, L / 2]²³` of side length `L` in `ℝ²³`. -/
abbrev centeredCube (L : ℝ) : Set Space23 :=
  TruthMines.Core.Geometry.EuclideanPeriodization.centeredCube 23 L

/-- A subset `A ⊆ ℝ²³` avoids unit distances if no two points of `A` lie at Euclidean distance `1`. -/
abbrev IsUnitDistanceAvoiding (A : Set Space23) : Prop :=
  TruthMines.Core.Geometry.EuclideanPeriodization.IsUnitDistanceAvoiding (d := 23) A

/-- Normalized volume fraction of `A` inside `[-L / 2, L / 2]²³`. -/
noncomputable abbrev cubeDensityAt (A : Set Space23) (L : ℝ) : ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.cubeDensityAt (d := 23) A L

/-- Centered-cube upper density `d̄(A) = limsup_{L → ∞} vol(A ∩ [-L/2, L/2]²³) / L²³`. -/
noncomputable abbrev upperCubeDensity (A : Set Space23) : ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.upperCubeDensity (d := 23) A

/-- Centered-cube upper densities of all Lebesgue-measurable unit-distance-avoiding subsets of `ℝ²³`. -/
def unitDistanceDensitySet : Set ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.unitDistanceDensitySet 23

/-- Supreme centered-cube upper density `m₁(ℝ²³)` over all Lebesgue-measurable unit-distance-avoiding
subsets of `ℝ²³`. -/
noncomputable abbrev unitDistanceSupremeDensity : ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.unitDistanceSupremeDensity 23

/-- Proper Lebesgue-measurable `k`-coloring of the unit-distance graph of `ℝ²³`. -/
abbrev IsMeasurableUnitDistanceColoring (k : ℕ) (c : Space23 → Fin k) : Prop :=
  TruthMines.Core.Geometry.EuclideanPeriodization.IsMeasurableUnitDistanceColoring (d := 23) k c

/-- Measurable chromatic number `χ_m(ℝ²³)` of twenty-three-dimensional Euclidean space. -/
noncomputable abbrev measurableChromaticNumber : ℕ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.measurableChromaticNumber 23

end TruthMines.UnitDistanceDensity23D

namespace TruthMines.Results.UnitDistanceDensity23D

open MeasureTheory
open TruthMines.UnitDistanceDensity23D

/-- **Unconditional `17 / 100000000 = 0.00000017` Upper Bound on `m₁(ℝ²³)`**:
The supremum `unitDistanceSupremeDensity` of centered-cube upper densities over all
Lebesgue-measurable unit-distance-avoiding subsets of `ℝ²³` is at most `17 / 100000000`
(`< 1 / 5882352 ≈ 1.70000027 × 10⁻⁷`). -/
def Claim.unitDistanceDensity23DBound17Div100000000 : Prop :=
  unitDistanceSupremeDensity ≤ 17 / 100000000

/-- **Centered-Cube Upper Density Bound `17 / 100000000 = 0.00000017` in `ℝ²³`**:
Every Lebesgue-measurable (`NullMeasurableSet · volume`) subset `A ⊆ ℝ²³` avoiding Euclidean
distance `1` has centered-cube upper density at most `17 / 100000000`. -/
def Claim.unitDistanceAvoiding23DMeasurableSetBound17Div100000000 : Prop :=
  ∀ A : Set Space23, NullMeasurableSet A volume → IsUnitDistanceAvoiding A →
    upperCubeDensity A ≤ 17 / 100000000

/-- **Unconditional Measurable Chromatic Number Lower Bound `χ_m(ℝ²³) ≥ 5882353`**:
Every Lebesgue-measurable unit-distance-avoiding coloring of twenty-three-dimensional Euclidean
space requires at least `5882353` colors. -/
def Claim.measurableChromaticNumber23DAtLeast5882353 : Prop :=
  5882353 ≤ measurableChromaticNumber

end TruthMines.Results.UnitDistanceDensity23D
