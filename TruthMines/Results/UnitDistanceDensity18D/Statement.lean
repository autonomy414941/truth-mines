module

public import TruthMines.Core.Geometry.EuclideanPeriodization

/-!
# Statements for 18D Unit-Distance-Avoiding Density and Measurable Chromatic Number

Declares the 18D Euclidean unit-distance-avoiding density and measurable coloring vocabulary
(`Space18`, `centeredCube`, `IsUnitDistanceAvoiding`, `cubeDensityAt`, `upperCubeDensity`,
`unitDistanceDensitySet`, `unitDistanceSupremeDensity`, `IsMeasurableUnitDistanceColoring`,
`measurableChromaticNumber`) and the settled upper-bound and chromatic lower-bound claims.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity18D

open MeasureTheory

/-- Eighteen-dimensional Euclidean space `ℝ¹⁸` equipped with the `L²` norm. -/
abbrev Space18 : Type := TruthMines.Core.Geometry.EuclideanPeriodization.Space 18

/-- The closed centered cube `[-L / 2, L / 2]¹⁸` of side length `L` in `ℝ¹⁸`. -/
abbrev centeredCube (L : ℝ) : Set Space18 :=
  TruthMines.Core.Geometry.EuclideanPeriodization.centeredCube 18 L

/-- A subset `A ⊆ ℝ¹⁸` avoids unit distances if no two points of `A` lie at Euclidean distance `1`. -/
abbrev IsUnitDistanceAvoiding (A : Set Space18) : Prop :=
  TruthMines.Core.Geometry.EuclideanPeriodization.IsUnitDistanceAvoiding A

/-- Normalized volume fraction of `A` inside the centered cube `[-L / 2, L / 2]¹⁸`. -/
noncomputable abbrev cubeDensityAt (A : Set Space18) (L : ℝ) : ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.cubeDensityAt A L

/-- Centered-cube upper density `d̄(A) = limsup_{L → ∞} vol(A ∩ [-L/2, L/2]¹⁸) / L¹⁸`. -/
noncomputable abbrev upperCubeDensity (A : Set Space18) : ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.upperCubeDensity A

/-- The set of centered-cube upper densities of all Lebesgue-measurable unit-distance-avoiding
subsets of `ℝ¹⁸`. -/
abbrev unitDistanceDensitySet : Set ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.unitDistanceDensitySet 18

/-- The supreme centered-cube upper density `m₁(ℝ¹⁸)` over all Lebesgue-measurable
unit-distance-avoiding sets `A ⊆ ℝ¹⁸`. -/
noncomputable abbrev unitDistanceSupremeDensity : ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.unitDistanceSupremeDensity 18

/-- A proper Lebesgue-measurable `k`-coloring of the unit-distance graph of `ℝ¹⁸`: every color
fiber `c ⁻¹' {i}` is Lebesgue-measurable (`NullMeasurableSet · volume`) and no monochromatic pair
lies at Euclidean distance `1`. -/
abbrev IsMeasurableUnitDistanceColoring (k : ℕ) (c : Space18 → Fin k) : Prop :=
  TruthMines.Core.Geometry.EuclideanPeriodization.IsMeasurableUnitDistanceColoring k c

/-- The measurable chromatic number `χ_m(ℝ¹⁸)` of eighteen-dimensional Euclidean space, defined as
`sInf {k : ℕ | ∃ c : Space18 → Fin k, IsMeasurableUnitDistanceColoring k c}`. -/
noncomputable abbrev measurableChromaticNumber : ℕ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.measurableChromaticNumber 18

/-- **Unconditional `69 / 12500000 = 0.00000552` Upper Bound on `m₁(ℝ¹⁸)`**:
The supremum `unitDistanceSupremeDensity` of centered-cube upper densities over all
Lebesgue-measurable unit-distance-avoiding subsets of `ℝ¹⁸` is at most `69 / 12500000`
(`< 1 / 181159 ≈ 0.0000055200128`). -/
def UnitDistanceDensity18DBound69Div12500000 : Prop :=
  unitDistanceSupremeDensity ≤ 69 / 12500000

/-- **Centered-Cube Upper Density Bound `69 / 12500000 = 0.00000552` in `ℝ¹⁸`**:
Every Lebesgue-measurable (`NullMeasurableSet · volume`) subset `A ⊆ ℝ¹⁸` avoiding Euclidean
distance `1` has centered-cube upper density at most `69 / 12500000`. -/
def UnitDistanceAvoiding18DMeasurableSetBound69Div12500000 : Prop :=
  ∀ A : Set Space18, NullMeasurableSet A volume → IsUnitDistanceAvoiding A →
    upperCubeDensity A ≤ 69 / 12500000

/-- **Unconditional Measurable Chromatic Number Lower Bound `χ_m(ℝ¹⁸) ≥ 181160`**:
Every Lebesgue-measurable unit-distance-avoiding coloring of eighteen-dimensional Euclidean space
requires at least `181160` colors. -/
def MeasurableChromaticNumber18DAtLeast181160 : Prop :=
  181160 ≤ measurableChromaticNumber

end TruthMines.UnitDistanceDensity18D

namespace TruthMines.Results.UnitDistanceDensity18D

/-- Claim asserting `UnitDistanceDensity18DBound69Div12500000`. -/
def Claim.unitDistanceDensity18DBound69Div12500000_proved : Prop :=
  TruthMines.UnitDistanceDensity18D.UnitDistanceDensity18DBound69Div12500000

/-- Claim asserting `UnitDistanceAvoiding18DMeasurableSetBound69Div12500000`. -/
def Claim.unitDistanceAvoiding18DMeasurableSetBound69Div12500000_proved : Prop :=
  TruthMines.UnitDistanceDensity18D.UnitDistanceAvoiding18DMeasurableSetBound69Div12500000

/-- Claim asserting `MeasurableChromaticNumber18DAtLeast181160`. -/
def Claim.measurableChromaticNumber18DAtLeast181160_proved : Prop :=
  TruthMines.UnitDistanceDensity18D.MeasurableChromaticNumber18DAtLeast181160

end TruthMines.Results.UnitDistanceDensity18D
