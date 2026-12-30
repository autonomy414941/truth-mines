module

public import TruthMines.Core.Geometry.EuclideanPeriodization

/-!
# Statements for 19D Unit-Distance-Avoiding Density and Measurable Chromatic Number

Declares the 19D Euclidean unit-distance-avoiding density and measurable coloring vocabulary
(`Space19`, `centeredCube`, `IsUnitDistanceAvoiding`, `cubeDensityAt`, `upperCubeDensity`,
`unitDistanceDensitySet`, `unitDistanceSupremeDensity`, `IsMeasurableUnitDistanceColoring`,
`measurableChromaticNumber`) and the settled upper-bound and chromatic lower-bound claims.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity19D

open MeasureTheory

/-- Nineteen-dimensional Euclidean space `ℝ¹⁹` equipped with the `L²` norm. -/
abbrev Space19 : Type := TruthMines.Core.Geometry.EuclideanPeriodization.Space 19

/-- The closed centered cube `[-L / 2, L / 2]¹⁹` of side length `L` in `ℝ¹⁹`. -/
abbrev centeredCube (L : ℝ) : Set Space19 :=
  TruthMines.Core.Geometry.EuclideanPeriodization.centeredCube 19 L

/-- A subset `A ⊆ ℝ¹⁹` avoids unit distances if no two points of `A` lie at Euclidean distance `1`. -/
abbrev IsUnitDistanceAvoiding (A : Set Space19) : Prop :=
  TruthMines.Core.Geometry.EuclideanPeriodization.IsUnitDistanceAvoiding (d := 19) A

/-- Normalized volume fraction of `A` inside the centered cube `[-L / 2, L / 2]¹⁹`. -/
noncomputable abbrev cubeDensityAt (A : Set Space19) (L : ℝ) : ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.cubeDensityAt (d := 19) A L

/-- Centered-cube upper density `d̄(A) = limsup_{L → ∞} vol(A ∩ [-L/2, L/2]¹⁹) / L¹⁹`. -/
noncomputable abbrev upperCubeDensity (A : Set Space19) : ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.upperCubeDensity (d := 19) A

/-- The set of centered-cube upper densities of all Lebesgue-measurable unit-distance-avoiding
subsets of `ℝ¹⁹`. -/
def unitDistanceDensitySet : Set ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.unitDistanceDensitySet 19

/-- The supreme centered-cube upper density `m₁(ℝ¹⁹)` over all Lebesgue-measurable
unit-distance-avoiding sets `A ⊆ ℝ¹⁹`. -/
noncomputable abbrev unitDistanceSupremeDensity : ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.unitDistanceSupremeDensity 19

/-- A proper Lebesgue-measurable `k`-coloring of the unit-distance graph of `ℝ¹⁹`. -/
abbrev IsMeasurableUnitDistanceColoring (k : ℕ) (c : Space19 → Fin k) : Prop :=
  TruthMines.Core.Geometry.EuclideanPeriodization.IsMeasurableUnitDistanceColoring (d := 19) k c

/-- The measurable chromatic number `χ_m(ℝ¹⁹)` of nineteen-dimensional Euclidean space. -/
noncomputable abbrev measurableChromaticNumber : ℕ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.measurableChromaticNumber 19

/-- **Unconditional `349 / 125000000 = 0.000002792` Upper Bound on `m₁(ℝ¹⁹)`**:
The supremum `unitDistanceSupremeDensity` of centered-cube upper densities over all
Lebesgue-measurable unit-distance-avoiding subsets of `ℝ¹⁹` is at most `349 / 125000000`. -/
def UnitDistanceDensity19DBound349Div125000000 : Prop :=
  unitDistanceSupremeDensity ≤ 349 / 125000000

/-- Claim asserting `UnitDistanceDensity19DBound349Div125000000`. -/
def Claim.unitDistanceDensity19DBound349Div125000000_proved : Prop :=
  UnitDistanceDensity19DBound349Div125000000

/-- **Centered-Cube Upper Density Bound `349 / 125000000 = 0.000002792` in `ℝ¹⁹`**:
Every Lebesgue-measurable (`NullMeasurableSet · volume`) subset `A ⊆ ℝ¹⁹` avoiding Euclidean
distance `1` has centered-cube upper density at most `349 / 125000000`. -/
def UnitDistanceAvoiding19DMeasurableSetBound349Div125000000 : Prop :=
  ∀ A : Set Space19, NullMeasurableSet A volume → IsUnitDistanceAvoiding A →
    upperCubeDensity A ≤ 349 / 125000000

/-- Claim asserting `UnitDistanceAvoiding19DMeasurableSetBound349Div125000000`. -/
def Claim.unitDistanceAvoiding19DMeasurableSetBound349Div125000000_proved : Prop :=
  UnitDistanceAvoiding19DMeasurableSetBound349Div125000000

/-- **Unconditional Measurable Chromatic Number Lower Bound `χ_m(ℝ¹⁹) ≥ 358167`**:
Every Lebesgue-measurable unit-distance-avoiding coloring of nineteen-dimensional Euclidean space
requires at least `358167` colors. -/
def MeasurableChromaticNumber19DAtLeast358167 : Prop :=
  358167 ≤ measurableChromaticNumber

/-- Claim asserting `MeasurableChromaticNumber19DAtLeast358167`. -/
def Claim.measurableChromaticNumber19DAtLeast358167_proved : Prop :=
  MeasurableChromaticNumber19DAtLeast358167

end TruthMines.Results.UnitDistanceDensity19D
