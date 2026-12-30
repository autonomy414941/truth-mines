module

public import TruthMines.Core.Geometry.EuclideanPeriodization

/-!
# Statements for 8D Unit-Distance-Avoiding Density and Measurable Chromatic Number

Declares the 8D Euclidean unit-distance-avoiding density and measurable coloring vocabulary
(`Space8`, `centeredCube`, `IsUnitDistanceAvoiding`, `cubeDensityAt`, `upperCubeDensity`,
`unitDistanceDensitySet`, `unitDistanceSupremeDensity`, `IsMeasurableUnitDistanceColoring`,
`measurableChromaticNumber`) and the settled upper-bound and chromatic lower-bound claims.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity8D

open MeasureTheory

/-- Eight-dimensional Euclidean space `ℝ⁸` equipped with the `L²` norm. -/
abbrev Space8 : Type := TruthMines.Core.Geometry.EuclideanPeriodization.Space 8

/-- The closed centered cube `[-L / 2, L / 2]⁸` of side length `L` in `ℝ⁸`. -/
abbrev centeredCube (L : ℝ) : Set Space8 :=
  TruthMines.Core.Geometry.EuclideanPeriodization.centeredCube 8 L

/-- A subset `A ⊆ ℝ⁸` avoids unit distances if no two points of `A` lie at Euclidean distance `1`. -/
abbrev IsUnitDistanceAvoiding (A : Set Space8) : Prop :=
  TruthMines.Core.Geometry.EuclideanPeriodization.IsUnitDistanceAvoiding (d := 8) A

/-- Normalized volume fraction of `A` inside the centered cube `[-L / 2, L / 2]⁸`. -/
noncomputable abbrev cubeDensityAt (A : Set Space8) (L : ℝ) : ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.cubeDensityAt (d := 8) A L

/-- Centered-cube upper density `d̄(A) = limsup_{L → ∞} vol(A ∩ [-L/2, L/2]⁸) / L⁸`. -/
noncomputable abbrev upperCubeDensity (A : Set Space8) : ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.upperCubeDensity (d := 8) A

/-- The set of centered-cube upper densities of all Lebesgue-measurable unit-distance-avoiding
subsets of `ℝ⁸`. -/
abbrev unitDistanceDensitySet : Set ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.unitDistanceDensitySet 8

/-- The supreme centered-cube upper density `m₁(ℝ⁸)` over all Lebesgue-measurable
unit-distance-avoiding sets `A ⊆ ℝ⁸`. -/
noncomputable abbrev unitDistanceSupremeDensity : ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.unitDistanceSupremeDensity 8

/-- A proper Lebesgue-measurable `k`-coloring of the unit-distance graph of `ℝ⁸`. -/
abbrev IsMeasurableUnitDistanceColoring (k : ℕ) (c : Space8 → Fin k) : Prop :=
  TruthMines.Core.Geometry.EuclideanPeriodization.IsMeasurableUnitDistanceColoring (d := 8) k c

/-- The measurable chromatic number `χ_m(ℝ⁸)` of eight-dimensional Euclidean space. -/
noncomputable abbrev measurableChromaticNumber : ℕ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.measurableChromaticNumber 8

/-- **Unconditional `10149 / 2000000 = 0.0050745` Upper Bound on `m₁(ℝ⁸)`**:
The supremum `unitDistanceSupremeDensity` of centered-cube upper densities over all
Lebesgue-measurable unit-distance-avoiding subsets of `ℝ⁸` is at most `10149 / 2000000`. -/
def UnitDistanceDensity8DBound10149Div2000000 : Prop :=
  unitDistanceSupremeDensity ≤ 10149 / 2000000

/-- Claim asserting `UnitDistanceDensity8DBound10149Div2000000`. -/
def Claim.unitDistanceDensity8DBound10149Div2000000_proved : Prop :=
  UnitDistanceDensity8DBound10149Div2000000

/-- **Centered-Cube Upper Density Bound `10149 / 2000000 = 0.0050745` in `ℝ⁸`**:
Every Lebesgue-measurable (`NullMeasurableSet · volume`) subset `A ⊆ ℝ⁸` avoiding Euclidean
distance `1` has centered-cube upper density at most `10149 / 2000000`. -/
def UnitDistanceAvoiding8DMeasurableSetBound10149Div2000000 : Prop :=
  ∀ A : Set Space8, NullMeasurableSet A volume → IsUnitDistanceAvoiding A →
    upperCubeDensity A ≤ 10149 / 2000000

/-- Claim asserting `UnitDistanceAvoiding8DMeasurableSetBound10149Div2000000`. -/
def Claim.unitDistanceAvoiding8DMeasurableSetBound10149Div2000000_proved : Prop :=
  UnitDistanceAvoiding8DMeasurableSetBound10149Div2000000

/-- **Unconditional Measurable Chromatic Number Lower Bound `χ_m(ℝ⁸) ≥ 198`**:
Every Lebesgue-measurable unit-distance-avoiding coloring of eight-dimensional Euclidean space
requires at least `198` colors. -/
def MeasurableChromaticNumber8DAtLeast198 : Prop :=
  198 ≤ measurableChromaticNumber

/-- Claim asserting `MeasurableChromaticNumber8DAtLeast198`. -/
def Claim.measurableChromaticNumber8DAtLeast198_proved : Prop :=
  MeasurableChromaticNumber8DAtLeast198

end TruthMines.Results.UnitDistanceDensity8D
