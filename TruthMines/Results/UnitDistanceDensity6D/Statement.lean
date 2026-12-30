module

public import TruthMines.Core.Geometry.EuclideanPeriodization

/-!
# Statements for 6D Unit-Distance-Avoiding Density and Measurable Chromatic Number

Declares the 6D Euclidean unit-distance-avoiding density and measurable coloring vocabulary
(`Space6`, `centeredCube`, `IsUnitDistanceAvoiding`, `cubeDensityAt`, `upperCubeDensity`,
`unitDistanceDensitySet`, `unitDistanceSupremeDensity`, `IsMeasurableUnitDistanceColoring`,
`measurableChromaticNumber`) and the settled upper-bound and chromatic lower-bound claims.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity6D

open MeasureTheory

/-- Six-dimensional Euclidean space `ℝ⁶` equipped with the `L²` norm. -/
abbrev Space6 : Type := TruthMines.Core.Geometry.EuclideanPeriodization.Space 6

/-- The closed centered cube `[-L / 2, L / 2]⁶` of side length `L` in `ℝ⁶`. -/
abbrev centeredCube (L : ℝ) : Set Space6 :=
  TruthMines.Core.Geometry.EuclideanPeriodization.centeredCube 6 L

/-- A subset `A ⊆ ℝ⁶` avoids unit distances if no two points of `A` lie at Euclidean distance `1`. -/
abbrev IsUnitDistanceAvoiding (A : Set Space6) : Prop :=
  TruthMines.Core.Geometry.EuclideanPeriodization.IsUnitDistanceAvoiding A

/-- Normalized volume fraction of `A` inside the centered cube `[-L / 2, L / 2]⁶`. -/
noncomputable abbrev cubeDensityAt (A : Set Space6) (L : ℝ) : ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.cubeDensityAt A L

/-- Centered-cube upper density `d̄(A) = limsup_{L → ∞} vol(A ∩ [-L/2, L/2]⁶) / L⁶`. -/
noncomputable abbrev upperCubeDensity (A : Set Space6) : ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.upperCubeDensity A

/-- The set of centered-cube upper densities of all Lebesgue-measurable unit-distance-avoiding
subsets of `ℝ⁶`. -/
abbrev unitDistanceDensitySet : Set ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.unitDistanceDensitySet 6

/-- The supreme centered-cube upper density `m₁(ℝ⁶)` over all Lebesgue-measurable
unit-distance-avoiding sets `A ⊆ ℝ⁶`. -/
noncomputable abbrev unitDistanceSupremeDensity : ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.unitDistanceSupremeDensity 6

/-- A proper Lebesgue-measurable `k`-coloring of the unit-distance graph of `ℝ⁶`: every color
fiber `c ⁻¹' {i}` is Lebesgue-measurable (`NullMeasurableSet · volume`) and no monochromatic pair
lies at Euclidean distance `1`. -/
abbrev IsMeasurableUnitDistanceColoring (k : ℕ) (c : Space6 → Fin k) : Prop :=
  TruthMines.Core.Geometry.EuclideanPeriodization.IsMeasurableUnitDistanceColoring k c

/-- The measurable chromatic number `χ_m(ℝ⁶)` of six-dimensional Euclidean space, defined as
`sInf {k : ℕ | ∃ c : Space6 → Fin k, IsMeasurableUnitDistanceColoring k c}`. -/
noncomputable abbrev measurableChromaticNumber : ℕ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.measurableChromaticNumber 6

/-- **Unconditional `911 / 50000 = 0.01822` Upper Bound on `m₁(ℝ⁶)`**:
The supremum `unitDistanceSupremeDensity` of centered-cube upper densities over all
Lebesgue-measurable unit-distance-avoiding subsets of `ℝ⁶` is at most `911 / 50000`
(`< 1 / 54 ≈ 0.0185185`). -/
def UnitDistanceDensity6DBound911Div50000 : Prop :=
  unitDistanceSupremeDensity ≤ 911 / 50000

/-- **Centered-Cube Upper Density Bound `911 / 50000 = 0.01822` in `ℝ⁶`**:
Every Lebesgue-measurable (`NullMeasurableSet · volume`) subset `A ⊆ ℝ⁶` avoiding Euclidean
distance `1` has centered-cube upper density at most `911 / 50000`. -/
def UnitDistanceAvoiding6DMeasurableSetBound911Div50000 : Prop :=
  ∀ A : Set Space6, NullMeasurableSet A volume → IsUnitDistanceAvoiding A →
    upperCubeDensity A ≤ 911 / 50000

/-- **Unconditional Measurable Chromatic Number Lower Bound `χ_m(ℝ⁶) ≥ 55`**:
Every Lebesgue-measurable unit-distance-avoiding coloring of six-dimensional Euclidean space
requires at least `55` colors. -/
def MeasurableChromaticNumber6DAtLeast55 : Prop :=
  55 ≤ measurableChromaticNumber

end TruthMines.UnitDistanceDensity6D

namespace TruthMines.Results.UnitDistanceDensity6D

/-- Claim asserting `UnitDistanceDensity6DBound911Div50000`. -/
def Claim.unitDistanceDensity6DBound911Div50000_proved : Prop :=
  TruthMines.UnitDistanceDensity6D.UnitDistanceDensity6DBound911Div50000

/-- Claim asserting `UnitDistanceAvoiding6DMeasurableSetBound911Div50000`. -/
def Claim.unitDistanceAvoiding6DMeasurableSetBound911Div50000_proved : Prop :=
  TruthMines.UnitDistanceDensity6D.UnitDistanceAvoiding6DMeasurableSetBound911Div50000

/-- Claim asserting `MeasurableChromaticNumber6DAtLeast55`. -/
def Claim.measurableChromaticNumber6DAtLeast55_proved : Prop :=
  TruthMines.UnitDistanceDensity6D.MeasurableChromaticNumber6DAtLeast55

end TruthMines.Results.UnitDistanceDensity6D
