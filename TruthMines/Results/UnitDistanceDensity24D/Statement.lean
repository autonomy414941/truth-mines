module

public import TruthMines.Core.Geometry.EuclideanPeriodization

/-!
# Statements for 24D Unit-Distance-Avoiding Density and Measurable Chromatic Number

Declares the 24D Euclidean unit-distance-avoiding density and measurable coloring vocabulary
(`Space24`, `centeredCube`, `IsUnitDistanceAvoiding`, `cubeDensityAt`, `upperCubeDensity`,
`unitDistanceDensitySet`, `unitDistanceSupremeDensity`, `IsMeasurableUnitDistanceColoring`,
`measurableChromaticNumber`) and the settled upper-bound and chromatic lower-bound claims.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity24D

open MeasureTheory

/-- Twenty-four-dimensional Euclidean space `ℝ²⁴` equipped with the `L²` norm. -/
abbrev Space24 : Type := TruthMines.Core.Geometry.EuclideanPeriodization.Space 24

/-- The closed centered cube `[-L / 2, L / 2]²⁴` of side length `L` in `ℝ²⁴`. -/
abbrev centeredCube (L : ℝ) : Set Space24 :=
  TruthMines.Core.Geometry.EuclideanPeriodization.centeredCube 24 L

/-- A subset `A ⊆ ℝ²⁴` avoids unit distances if no two points of `A` lie at Euclidean distance `1`. -/
abbrev IsUnitDistanceAvoiding (A : Set Space24) : Prop :=
  TruthMines.Core.Geometry.EuclideanPeriodization.IsUnitDistanceAvoiding A

/-- Normalized volume fraction of `A` inside the centered cube `[-L / 2, L / 2]²⁴`. -/
noncomputable abbrev cubeDensityAt (A : Set Space24) (L : ℝ) : ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.cubeDensityAt A L

/-- Centered-cube upper density `d̄(A) = limsup_{L → ∞} vol(A ∩ [-L/2, L/2]²⁴) / L²⁴`. -/
noncomputable abbrev upperCubeDensity (A : Set Space24) : ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.upperCubeDensity A

/-- The set of centered-cube upper densities of all Lebesgue-measurable unit-distance-avoiding
subsets of `ℝ²⁴`. -/
abbrev unitDistanceDensitySet : Set ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.unitDistanceDensitySet 24

/-- The supreme centered-cube upper density `m₁(ℝ²⁴)` over all Lebesgue-measurable
unit-distance-avoiding sets `A ⊆ ℝ²⁴`. -/
noncomputable abbrev unitDistanceSupremeDensity : ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.unitDistanceSupremeDensity 24

/-- A proper Lebesgue-measurable `k`-coloring of the unit-distance graph of `ℝ²⁴`: every color
fiber `c ⁻¹' {i}` is Lebesgue-measurable (`NullMeasurableSet · volume`) and no monochromatic pair
lies at Euclidean distance `1`. -/
abbrev IsMeasurableUnitDistanceColoring (k : ℕ) (c : Space24 → Fin k) : Prop :=
  TruthMines.Core.Geometry.EuclideanPeriodization.IsMeasurableUnitDistanceColoring k c

/-- The measurable chromatic number `χ_m(ℝ²⁴)` of twenty-four-dimensional Euclidean space, defined as
`sInf {k : ℕ | ∃ c : Space24 → Fin k, IsMeasurableUnitDistanceColoring k c}`. -/
noncomputable abbrev measurableChromaticNumber : ℕ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.measurableChromaticNumber 24

/-- **Unconditional `23 / 250000000 = 0.000000092` Upper Bound on `m₁(ℝ²⁴)`**. -/
def UnitDistanceDensity24DBound23Div250000000 : Prop :=
  unitDistanceSupremeDensity ≤ 23 / 250000000

/-- **Centered-Cube Upper Density Bound `23 / 250000000 = 0.000000092` in `ℝ²⁴`**. -/
def UnitDistanceAvoiding24DMeasurableSetBound23Div250000000 : Prop :=
  ∀ A : Set Space24, NullMeasurableSet A volume → IsUnitDistanceAvoiding A →
    upperCubeDensity A ≤ 23 / 250000000

/-- **Unconditional Measurable Chromatic Number Lower Bound `χ_m(ℝ²⁴) ≥ 10,869,566`**. -/
def MeasurableChromaticNumber24DAtLeast10869566 : Prop :=
  10869566 ≤ measurableChromaticNumber

end TruthMines.UnitDistanceDensity24D

namespace TruthMines.Results.UnitDistanceDensity24D

/-- Claim asserting `UnitDistanceDensity24DBound23Div250000000`. -/
def Claim.unitDistanceDensity24DBound23Div250000000_proved : Prop :=
  TruthMines.UnitDistanceDensity24D.UnitDistanceDensity24DBound23Div250000000

/-- Claim asserting `UnitDistanceAvoiding24DMeasurableSetBound23Div250000000`. -/
def Claim.unitDistanceAvoiding24DMeasurableSetBound23Div250000000_proved : Prop :=
  TruthMines.UnitDistanceDensity24D.UnitDistanceAvoiding24DMeasurableSetBound23Div250000000

/-- Claim asserting `MeasurableChromaticNumber24DAtLeast10869566`. -/
def Claim.measurableChromaticNumber24DAtLeast10869566_proved : Prop :=
  TruthMines.UnitDistanceDensity24D.MeasurableChromaticNumber24DAtLeast10869566

end TruthMines.Results.UnitDistanceDensity24D
