module

public import TruthMines.Core.Geometry.EuclideanPeriodization

/-!
# Statements for 15D Unit-Distance-Avoiding Density and Measurable Chromatic Number

Declares the 15D Euclidean unit-distance-avoiding density and measurable coloring vocabulary
(`Space15`, `centeredCube`, `IsUnitDistanceAvoiding`, `cubeDensityAt`, `upperCubeDensity`,
`unitDistanceDensitySet`, `unitDistanceSupremeDensity`, `IsMeasurableUnitDistanceColoring`,
`measurableChromaticNumber`) and the settled upper-bound and chromatic lower-bound claims.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity15D

open MeasureTheory

/-- Fifteen-dimensional Euclidean space `ℝ¹⁵` equipped with the `L²` norm. -/
abbrev Space15 : Type := TruthMines.Core.Geometry.EuclideanPeriodization.Space 15

/-- The closed centered cube `[-L / 2, L / 2]¹⁵` of side length `L` in `ℝ¹⁵`. -/
abbrev centeredCube (L : ℝ) : Set Space15 :=
  TruthMines.Core.Geometry.EuclideanPeriodization.centeredCube 15 L

/-- A subset `A ⊆ ℝ¹⁵` avoids unit distances if no two points of `A` lie at Euclidean distance `1`. -/
abbrev IsUnitDistanceAvoiding (A : Set Space15) : Prop :=
  TruthMines.Core.Geometry.EuclideanPeriodization.IsUnitDistanceAvoiding (d := 15) A

/-- Normalized volume fraction of `A` inside the centered cube `[-L / 2, L / 2]¹⁵`. -/
noncomputable abbrev cubeDensityAt (A : Set Space15) (L : ℝ) : ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.cubeDensityAt (d := 15) A L

/-- Centered-cube upper density `d̄(A) = limsup_{L → ∞} vol(A ∩ [-L/2, L/2]¹⁵) / L¹⁵`. -/
noncomputable abbrev upperCubeDensity (A : Set Space15) : ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.upperCubeDensity (d := 15) A

/-- The set of centered-cube upper densities of all Lebesgue-measurable unit-distance-avoiding
subsets of `ℝ¹⁵`. -/
def unitDistanceDensitySet : Set ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.unitDistanceDensitySet 15

/-- The supreme centered-cube upper density `m₁(ℝ¹⁵)` over all Lebesgue-measurable
unit-distance-avoiding sets `A ⊆ ℝ¹⁵`. -/
noncomputable abbrev unitDistanceSupremeDensity : ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.unitDistanceSupremeDensity 15

/-- A proper Lebesgue-measurable `k`-coloring of the unit-distance graph of `ℝ¹⁵`. -/
abbrev IsMeasurableUnitDistanceColoring (k : ℕ) (c : Space15 → Fin k) : Prop :=
  TruthMines.Core.Geometry.EuclideanPeriodization.IsMeasurableUnitDistanceColoring (d := 15) k c

/-- The measurable chromatic number `χ_m(ℝ¹⁵)` of fifteen-dimensional Euclidean space. -/
noncomputable abbrev measurableChromaticNumber : ℕ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.measurableChromaticNumber 15

/-- **Unconditional `2023 / 50000000 = 0.00004046` Upper Bound on `m₁(ℝ¹⁵)`**:
The supremum `unitDistanceSupremeDensity` of centered-cube upper densities over all
Lebesgue-measurable unit-distance-avoiding subsets of `ℝ¹⁵` is at most `2023 / 50000000`. -/
def UnitDistanceDensity15DBound2023Div50000000 : Prop :=
  unitDistanceSupremeDensity ≤ 2023 / 50000000

/-- Claim asserting `UnitDistanceDensity15DBound2023Div50000000`. -/
def Claim.unitDistanceDensity15DBound2023Div50000000_proved : Prop :=
  UnitDistanceDensity15DBound2023Div50000000

/-- **Centered-Cube Upper Density Bound `2023 / 50000000 = 0.00004046` in `ℝ¹⁵`**:
Every Lebesgue-measurable (`NullMeasurableSet · volume`) subset `A ⊆ ℝ¹⁵` avoiding Euclidean
distance `1` has centered-cube upper density at most `2023 / 50000000`. -/
def UnitDistanceAvoiding15DMeasurableSetBound2023Div50000000 : Prop :=
  ∀ A : Set Space15, NullMeasurableSet A volume → IsUnitDistanceAvoiding A →
    upperCubeDensity A ≤ 2023 / 50000000

/-- Claim asserting `UnitDistanceAvoiding15DMeasurableSetBound2023Div50000000`. -/
def Claim.unitDistanceAvoiding15DMeasurableSetBound2023Div50000000_proved : Prop :=
  UnitDistanceAvoiding15DMeasurableSetBound2023Div50000000

/-- **Unconditional Measurable Chromatic Number Lower Bound `χ_m(ℝ¹⁵) ≥ 24716`**:
Every Lebesgue-measurable unit-distance-avoiding coloring of fifteen-dimensional Euclidean space
requires at least `24716` colors. -/
def MeasurableChromaticNumber15DAtLeast24716 : Prop :=
  24716 ≤ measurableChromaticNumber

/-- Claim asserting `MeasurableChromaticNumber15DAtLeast24716`. -/
def Claim.measurableChromaticNumber15DAtLeast24716_proved : Prop :=
  MeasurableChromaticNumber15DAtLeast24716

end TruthMines.Results.UnitDistanceDensity15D
