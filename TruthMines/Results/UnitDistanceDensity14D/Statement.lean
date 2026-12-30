module

public import TruthMines.Core.Geometry.EuclideanPeriodization

/-!
# Statements for 14D Unit-Distance-Avoiding Density and Measurable Chromatic Number

Declares the 14D Euclidean unit-distance-avoiding density and measurable coloring vocabulary
(`Space14`, `centeredCube`, `IsUnitDistanceAvoiding`, `cubeDensityAt`, `upperCubeDensity`,
`unitDistanceDensitySet`, `unitDistanceSupremeDensity`, `IsMeasurableUnitDistanceColoring`,
`measurableChromaticNumber`) and the settled upper-bound and chromatic lower-bound claims.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity14D

open MeasureTheory

/-- Fourteen-dimensional Euclidean space `ℝ¹⁴` equipped with the `L²` norm. -/
abbrev Space14 : Type := TruthMines.Core.Geometry.EuclideanPeriodization.Space 14

/-- The closed centered cube `[-L / 2, L / 2]¹⁴` of side length `L` in `ℝ¹⁴`. -/
abbrev centeredCube (L : ℝ) : Set Space14 :=
  TruthMines.Core.Geometry.EuclideanPeriodization.centeredCube 14 L

/-- A subset `A ⊆ ℝ¹⁴` avoids unit distances if no two points of `A` lie at Euclidean distance `1`. -/
abbrev IsUnitDistanceAvoiding (A : Set Space14) : Prop :=
  TruthMines.Core.Geometry.EuclideanPeriodization.IsUnitDistanceAvoiding A

/-- Normalized volume fraction of `A` inside the centered cube `[-L / 2, L / 2]¹⁴`. -/
noncomputable abbrev cubeDensityAt (A : Set Space14) (L : ℝ) : ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.cubeDensityAt A L

/-- Centered-cube upper density `d̄(A) = limsup_{L → ∞} vol(A ∩ [-L/2, L/2]¹⁴) / L¹⁴`. -/
noncomputable abbrev upperCubeDensity (A : Set Space14) : ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.upperCubeDensity A

/-- The set of centered-cube upper densities of all Lebesgue-measurable unit-distance-avoiding
subsets of `ℝ¹⁴`. -/
abbrev unitDistanceDensitySet : Set ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.unitDistanceDensitySet 14

/-- The supreme centered-cube upper density `m₁(ℝ¹⁴)` over all Lebesgue-measurable
unit-distance-avoiding sets `A ⊆ ℝ¹⁴`. -/
noncomputable abbrev unitDistanceSupremeDensity : ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.unitDistanceSupremeDensity 14

/-- A proper Lebesgue-measurable `k`-coloring of the unit-distance graph of `ℝ¹⁴`: every color
fiber `c ⁻¹' {i}` is Lebesgue-measurable (`NullMeasurableSet · volume`) and no monochromatic pair
lies at Euclidean distance `1`. -/
abbrev IsMeasurableUnitDistanceColoring (k : ℕ) (c : Space14 → Fin k) : Prop :=
  TruthMines.Core.Geometry.EuclideanPeriodization.IsMeasurableUnitDistanceColoring k c

/-- The measurable chromatic number `χ_m(ℝ¹⁴)` of fourteen-dimensional Euclidean space, defined as
`sInf {k : ℕ | ∃ c : Space14 → Fin k, IsMeasurableUnitDistanceColoring k c}`. -/
noncomputable abbrev measurableChromaticNumber : ℕ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.measurableChromaticNumber 14

/-- **Unconditional `19 / 250000 = 0.000076` Upper Bound on `m₁(ℝ¹⁴)`**:
The supremum `unitDistanceSupremeDensity` of centered-cube upper densities over all
Lebesgue-measurable unit-distance-avoiding subsets of `ℝ¹⁴` is at most `19 / 250000`
(`< 1 / 13157 ≈ 0.000076005`). -/
def UnitDistanceDensity14DBound19Div250000 : Prop :=
  unitDistanceSupremeDensity ≤ 19 / 250000

/-- **Centered-Cube Upper Density Bound `19 / 250000 = 0.000076` in `ℝ¹⁴`**:
Every Lebesgue-measurable (`NullMeasurableSet · volume`) subset `A ⊆ ℝ¹⁴` avoiding Euclidean
distance `1` has centered-cube upper density at most `19 / 250000`. -/
def UnitDistanceAvoiding14DMeasurableSetBound19Div250000 : Prop :=
  ∀ A : Set Space14, NullMeasurableSet A volume → IsUnitDistanceAvoiding A →
    upperCubeDensity A ≤ 19 / 250000

/-- **Unconditional Measurable Chromatic Number Lower Bound `χ_m(ℝ¹⁴) ≥ 13158`**:
Every Lebesgue-measurable unit-distance-avoiding coloring of fourteen-dimensional Euclidean space
requires at least `13158` colors. -/
def MeasurableChromaticNumber14DAtLeast13158 : Prop :=
  13158 ≤ measurableChromaticNumber

end TruthMines.UnitDistanceDensity14D

namespace TruthMines.Results.UnitDistanceDensity14D

/-- Claim asserting `UnitDistanceDensity14DBound19Div250000`. -/
def Claim.unitDistanceDensity14DBound19Div250000_proved : Prop :=
  TruthMines.UnitDistanceDensity14D.UnitDistanceDensity14DBound19Div250000

/-- Claim asserting `UnitDistanceAvoiding14DMeasurableSetBound19Div250000`. -/
def Claim.unitDistanceAvoiding14DMeasurableSetBound19Div250000_proved : Prop :=
  TruthMines.UnitDistanceDensity14D.UnitDistanceAvoiding14DMeasurableSetBound19Div250000

/-- Claim asserting `MeasurableChromaticNumber14DAtLeast13158`. -/
def Claim.measurableChromaticNumber14DAtLeast13158_proved : Prop :=
  TruthMines.UnitDistanceDensity14D.MeasurableChromaticNumber14DAtLeast13158

end TruthMines.Results.UnitDistanceDensity14D
