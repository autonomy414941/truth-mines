module

public import TruthMines.Core.Geometry.EuclideanPeriodization

/-!
# Statements for 20D Unit-Distance-Avoiding Density and Measurable Chromatic Number

Declares the 20D Euclidean unit-distance-avoiding density and measurable coloring vocabulary
(`Space20`, `centeredCube`, `IsUnitDistanceAvoiding`, `cubeDensityAt`, `upperCubeDensity`,
`unitDistanceDensitySet`, `unitDistanceSupremeDensity`, `IsMeasurableUnitDistanceColoring`,
`measurableChromaticNumber`) and the settled upper-bound and chromatic lower-bound claims.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity20D

open MeasureTheory

/-- Twenty-dimensional Euclidean space `ℝ²⁰` equipped with the `L²` norm. -/
abbrev Space20 : Type := TruthMines.Core.Geometry.EuclideanPeriodization.Space 20

/-- The closed centered cube `[-L / 2, L / 2]²⁰` of side length `L` in `ℝ²⁰`. -/
abbrev centeredCube (L : ℝ) : Set Space20 :=
  TruthMines.Core.Geometry.EuclideanPeriodization.centeredCube 20 L

/-- A subset `A ⊆ ℝ²⁰` avoids unit distances if no two points of `A` lie at Euclidean distance `1`. -/
abbrev IsUnitDistanceAvoiding (A : Set Space20) : Prop :=
  TruthMines.Core.Geometry.EuclideanPeriodization.IsUnitDistanceAvoiding A

/-- Normalized volume fraction of `A` inside the centered cube `[-L / 2, L / 2]²⁰`. -/
noncomputable abbrev cubeDensityAt (A : Set Space20) (L : ℝ) : ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.cubeDensityAt A L

/-- Centered-cube upper density `d̄(A) = limsup_{L → ∞} vol(A ∩ [-L/2, L/2]²⁰) / L²⁰`. -/
noncomputable abbrev upperCubeDensity (A : Set Space20) : ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.upperCubeDensity A

/-- The set of centered-cube upper densities of all Lebesgue-measurable unit-distance-avoiding
subsets of `ℝ²⁰`. -/
abbrev unitDistanceDensitySet : Set ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.unitDistanceDensitySet 20

/-- The supreme centered-cube upper density `m₁(ℝ²⁰)` over all Lebesgue-measurable
unit-distance-avoiding sets `A ⊆ ℝ²⁰`. -/
noncomputable abbrev unitDistanceSupremeDensity : ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.unitDistanceSupremeDensity 20

/-- A proper Lebesgue-measurable `k`-coloring of the unit-distance graph of `ℝ²⁰`: every color
fiber `c ⁻¹' {i}` is Lebesgue-measurable (`NullMeasurableSet · volume`) and no monochromatic pair
lies at Euclidean distance `1`. -/
abbrev IsMeasurableUnitDistanceColoring (k : ℕ) (c : Space20 → Fin k) : Prop :=
  TruthMines.Core.Geometry.EuclideanPeriodization.IsMeasurableUnitDistanceColoring k c

/-- The measurable chromatic number `χ_m(ℝ²⁰)` of twenty-dimensional Euclidean space, defined as
`sInf {k : ℕ | ∃ c : Space20 → Fin k, IsMeasurableUnitDistanceColoring k c}`. -/
noncomputable abbrev measurableChromaticNumber : ℕ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.measurableChromaticNumber 20

/-- **Unconditional `1433 / 1000000000 = 0.000001433` Upper Bound on `m₁(ℝ²⁰)`**:
The supremum `unitDistanceSupremeDensity` of centered-cube upper densities over all
Lebesgue-measurable unit-distance-avoiding subsets of `ℝ²⁰` is at most `1433 / 1000000000`
(`< 1 / 697836 ≈ 0.00000143300145`). -/
def UnitDistanceDensity20DBound1433Div1000000000 : Prop :=
  unitDistanceSupremeDensity ≤ 1433 / 1000000000

/-- **Centered-Cube Upper Density Bound `1433 / 1000000000 = 0.000001433` in `ℝ²⁰`**:
Every Lebesgue-measurable (`NullMeasurableSet · volume`) subset `A ⊆ ℝ²⁰` avoiding Euclidean
distance `1` has centered-cube upper density at most `1433 / 1000000000`. -/
def UnitDistanceAvoiding20DMeasurableSetBound1433Div1000000000 : Prop :=
  ∀ A : Set Space20, NullMeasurableSet A volume → IsUnitDistanceAvoiding A →
    upperCubeDensity A ≤ 1433 / 1000000000

/-- **Unconditional Measurable Chromatic Number Lower Bound `χ_m(ℝ²⁰) ≥ 697837`**:
Every Lebesgue-measurable unit-distance-avoiding coloring of twenty-dimensional Euclidean space
requires at least `697837` colors. -/
def MeasurableChromaticNumber20DAtLeast697837 : Prop :=
  697837 ≤ measurableChromaticNumber

end TruthMines.UnitDistanceDensity20D

namespace TruthMines.Results.UnitDistanceDensity20D

/-- Claim asserting `UnitDistanceDensity20DBound1433Div1000000000`. -/
def Claim.unitDistanceDensity20DBound1433Div1000000000_proved : Prop :=
  TruthMines.UnitDistanceDensity20D.UnitDistanceDensity20DBound1433Div1000000000

/-- Claim asserting `UnitDistanceAvoiding20DMeasurableSetBound1433Div1000000000`. -/
def Claim.unitDistanceAvoiding20DMeasurableSetBound1433Div1000000000_proved : Prop :=
  TruthMines.UnitDistanceDensity20D.UnitDistanceAvoiding20DMeasurableSetBound1433Div1000000000

/-- Claim asserting `MeasurableChromaticNumber20DAtLeast697837`. -/
def Claim.measurableChromaticNumber20DAtLeast697837_proved : Prop :=
  TruthMines.UnitDistanceDensity20D.MeasurableChromaticNumber20DAtLeast697837

end TruthMines.Results.UnitDistanceDensity20D
