module

public import TruthMines.Core.Geometry.EuclideanPeriodization

/-!
# Statements for 25D Unit-Distance-Avoiding Density and Chromatic Number

Specializes `TruthMines.Core.Geometry.EuclideanPeriodization` to dimension `d = 25` and declares
the three headline claims:

* `Claim.unitDistanceDensity25DBound99Div2000000000` (`m₁(ℝ²⁵) ≤ 99 / 2000000000`)
* `Claim.unitDistanceAvoiding25DMeasurableSetBound99Div2000000000`
* `Claim.measurableChromaticNumber25DAtLeast20202021` (`χ_m(ℝ²⁵) ≥ 20202021`)
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity25D

open MeasureTheory

/-- Twenty-five-dimensional Euclidean space `ℝ²⁵` equipped with the `L²` norm. -/
abbrev Space25 : Type := TruthMines.Core.Geometry.EuclideanPeriodization.Space 25

/-- The closed centered cube `[-L / 2, L / 2]²⁵` of side length `L` in `ℝ²⁵`. -/
abbrev centeredCube (L : ℝ) : Set Space25 :=
  TruthMines.Core.Geometry.EuclideanPeriodization.centeredCube 25 L

/-- A subset `A ⊆ ℝ²⁵` avoids unit distances if no two points of `A` lie at Euclidean distance `1`. -/
abbrev IsUnitDistanceAvoiding (A : Set Space25) : Prop :=
  TruthMines.Core.Geometry.EuclideanPeriodization.IsUnitDistanceAvoiding (d := 25) A

/-- Normalized volume fraction of `A` inside `[-L / 2, L / 2]²⁵`. -/
noncomputable abbrev cubeDensityAt (A : Set Space25) (L : ℝ) : ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.cubeDensityAt (d := 25) A L

/-- Centered-cube upper density `d̄(A) = limsup_{L → ∞} vol(A ∩ [-L/2, L/2]²⁵) / L²⁵`. -/
noncomputable abbrev upperCubeDensity (A : Set Space25) : ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.upperCubeDensity (d := 25) A

/-- Centered-cube upper densities of all Lebesgue-measurable unit-distance-avoiding subsets of `ℝ²⁵`. -/
def unitDistanceDensitySet : Set ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.unitDistanceDensitySet 25

/-- Supreme centered-cube upper density `m₁(ℝ²⁵)` over all Lebesgue-measurable unit-distance-avoiding
subsets of `ℝ²⁵`. -/
noncomputable abbrev unitDistanceSupremeDensity : ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.unitDistanceSupremeDensity 25

/-- Proper Lebesgue-measurable `k`-coloring of the unit-distance graph of `ℝ²⁵`. -/
abbrev IsMeasurableUnitDistanceColoring (k : ℕ) (c : Space25 → Fin k) : Prop :=
  TruthMines.Core.Geometry.EuclideanPeriodization.IsMeasurableUnitDistanceColoring (d := 25) k c

/-- Measurable chromatic number `χ_m(ℝ²⁵)` of twenty-five-dimensional Euclidean space. -/
noncomputable abbrev measurableChromaticNumber : ℕ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.measurableChromaticNumber 25

end TruthMines.UnitDistanceDensity25D

namespace TruthMines.Results.UnitDistanceDensity25D

open MeasureTheory
open TruthMines.UnitDistanceDensity25D

/-- **Unconditional `99 / 2000000000 = 4.95 × 10⁻⁸` Upper Bound on `m₁(ℝ²⁵)`**:
The supremum `unitDistanceSupremeDensity` of centered-cube upper densities over all
Lebesgue-measurable unit-distance-avoiding subsets of `ℝ²⁵` is at most `99 / 2000000000`
(`< 1 / 20202020 ≈ 4.95000005 × 10⁻⁸`). -/
def Claim.unitDistanceDensity25DBound99Div2000000000 : Prop :=
  unitDistanceSupremeDensity ≤ 99 / 2000000000

/-- **Centered-Cube Upper Density Bound `99 / 2000000000 = 4.95 × 10⁻⁸` in `ℝ²⁵`**:
Every Lebesgue-measurable (`NullMeasurableSet · volume`) subset `A ⊆ ℝ²⁵` avoiding Euclidean
distance `1` has centered-cube upper density at most `99 / 2000000000`. -/
def Claim.unitDistanceAvoiding25DMeasurableSetBound99Div2000000000 : Prop :=
  ∀ A : Set Space25, NullMeasurableSet A volume → IsUnitDistanceAvoiding A →
    upperCubeDensity A ≤ 99 / 2000000000

/-- **Unconditional Measurable Chromatic Number Lower Bound `χ_m(ℝ²⁵) ≥ 20202021`**:
Every Lebesgue-measurable unit-distance-avoiding coloring of twenty-five-dimensional Euclidean
space requires at least `20202021` colors. -/
def Claim.measurableChromaticNumber25DAtLeast20202021 : Prop :=
  20202021 ≤ measurableChromaticNumber

end TruthMines.Results.UnitDistanceDensity25D
