module

public import TruthMines.Core.Geometry.EuclideanPeriodization

/-!
# Statements for 21D Unit-Distance-Avoiding Density and Measurable Chromatic Number

Specializes the canonical dimension-generic definitions of
`TruthMines.Core.Geometry.EuclideanPeriodization` to dimension `d = 21` and states the
unconditional upper bounds `m₁(ℝ²¹) ≤ 33658301 / 50000000000000` and
`upperCubeDensity A ≤ 33658301 / 50000000000000`, together with the measurable chromatic lower
bound `1485518 ≤ measurableChromaticNumber`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity21D

open MeasureTheory

/-- Twenty-one-dimensional Euclidean space `ℝ²¹` equipped with the `L²` norm. -/
abbrev Space21 : Type := TruthMines.Core.Geometry.EuclideanPeriodization.Space 21

/-- A subset `A ⊆ ℝ²¹` avoids unit distances if no two points of `A` lie at Euclidean distance `1`. -/
abbrev IsUnitDistanceAvoiding (A : Set Space21) : Prop :=
  TruthMines.Core.Geometry.EuclideanPeriodization.IsUnitDistanceAvoiding (d := 21) A

/-- Centered-cube upper density `d̄(A) = limsup_{L → ∞} vol(A ∩ [-L/2, L/2]²¹) / L²¹`. -/
noncomputable abbrev upperCubeDensity (A : Set Space21) : ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.upperCubeDensity (d := 21) A

/-- Supreme centered-cube upper density `m₁(ℝ²¹)` over all Lebesgue-measurable unit-distance-avoiding
subsets of `ℝ²¹`. -/
noncomputable abbrev unitDistanceSupremeDensity : ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.unitDistanceSupremeDensity 21

/-- Measurable chromatic number `χ_m(ℝ²¹)` of twenty-one-dimensional Euclidean space. -/
noncomputable abbrev measurableChromaticNumber : ℕ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.measurableChromaticNumber 21

/-- **Unconditional `33658301 / 50000000000000 = 0.00000067316602` Upper Bound on `m₁(ℝ²¹)`**:
The supremum `unitDistanceSupremeDensity` of centered-cube upper densities over all
Lebesgue-measurable unit-distance-avoiding subsets of `ℝ²¹` is at most
`33658301 / 50000000000000` (`< 1 / 1485517 ≈ 0.0000006731663118`). -/
def Claim.unitDistanceDensity21DBound33658301Div50000000000000 : Prop :=
  unitDistanceSupremeDensity ≤ 33658301 / 50000000000000

/-- **Centered-Cube Upper Density Bound `33658301 / 50000000000000 = 0.00000067316602` in `ℝ²¹`**:
Every Lebesgue-measurable (`NullMeasurableSet · volume`) subset `A ⊆ ℝ²¹` avoiding Euclidean
distance `1` has centered-cube upper density at most `33658301 / 50000000000000`. -/
def Claim.unitDistanceAvoiding21DMeasurableSetBound33658301Div50000000000000 : Prop :=
  ∀ A : Set Space21, NullMeasurableSet A volume → IsUnitDistanceAvoiding A →
    upperCubeDensity A ≤ 33658301 / 50000000000000

/-- **Unconditional Measurable Chromatic Number Lower Bound `χ_m(ℝ²¹) ≥ 1485518`**:
Every Lebesgue-measurable unit-distance-avoiding coloring of twenty-one-dimensional Euclidean space
requires at least `1485518` colors. -/
def Claim.measurableChromaticNumber21DAtLeast1485518 : Prop :=
  1485518 ≤ measurableChromaticNumber

end TruthMines.Results.UnitDistanceDensity21D
