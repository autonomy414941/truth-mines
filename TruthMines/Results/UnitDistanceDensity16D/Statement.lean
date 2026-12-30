module

public import TruthMines.Core.Geometry.EuclideanPeriodization

/-!
# Statements for 16D Unit-Distance-Avoiding Density and Measurable Chromatic Number

Declares the 16D Euclidean unit-distance-avoiding density and measurable coloring vocabulary
(`Space16`, `centeredCube`, `IsUnitDistanceAvoiding`, `cubeDensityAt`, `upperCubeDensity`,
`unitDistanceDensitySet`, `unitDistanceSupremeDensity`, `IsMeasurableUnitDistanceColoring`,
`measurableChromaticNumber`) and the settled upper-bound and chromatic lower-bound claims.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity16D

open MeasureTheory

/-- Sixteen-dimensional Euclidean space `ℝ¹⁶` equipped with the `L²` norm. -/
abbrev Space16 : Type := TruthMines.Core.Geometry.EuclideanPeriodization.Space 16

/-- The closed centered cube `[-L / 2, L / 2]¹⁶` of side length `L` in `ℝ¹⁶`. -/
abbrev centeredCube (L : ℝ) : Set Space16 :=
  TruthMines.Core.Geometry.EuclideanPeriodization.centeredCube 16 L

/-- A subset `A ⊆ ℝ¹⁶` avoids unit distances if no two points of `A` lie at Euclidean distance `1`. -/
abbrev IsUnitDistanceAvoiding (A : Set Space16) : Prop :=
  TruthMines.Core.Geometry.EuclideanPeriodization.IsUnitDistanceAvoiding A

/-- Normalized volume fraction of `A` inside the centered cube `[-L / 2, L / 2]¹⁶`. -/
noncomputable abbrev cubeDensityAt (A : Set Space16) (L : ℝ) : ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.cubeDensityAt A L

/-- Centered-cube upper density `d̄(A) = limsup_{L → ∞} vol(A ∩ [-L/2, L/2]¹⁶) / L¹⁶`. -/
noncomputable abbrev upperCubeDensity (A : Set Space16) : ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.upperCubeDensity A

/-- The set of centered-cube upper densities of all Lebesgue-measurable unit-distance-avoiding
subsets of `ℝ¹⁶`. -/
abbrev unitDistanceDensitySet : Set ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.unitDistanceDensitySet 16

/-- The supreme centered-cube upper density `m₁(ℝ¹⁶)` over all Lebesgue-measurable
unit-distance-avoiding sets `A ⊆ ℝ¹⁶`. -/
noncomputable abbrev unitDistanceSupremeDensity : ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.unitDistanceSupremeDensity 16

/-- A proper Lebesgue-measurable `k`-coloring of the unit-distance graph of `ℝ¹⁶`: every color
fiber `c ⁻¹' {i}` is Lebesgue-measurable (`NullMeasurableSet · volume`) and no monochromatic pair
lies at Euclidean distance `1`. -/
abbrev IsMeasurableUnitDistanceColoring (k : ℕ) (c : Space16 → Fin k) : Prop :=
  TruthMines.Core.Geometry.EuclideanPeriodization.IsMeasurableUnitDistanceColoring k c

/-- The measurable chromatic number `χ_m(ℝ¹⁶)` of sixteen-dimensional Euclidean space, defined as
`sInf {k : ℕ | ∃ c : Space16 → Fin k, IsMeasurableUnitDistanceColoring k c}`. -/
noncomputable abbrev measurableChromaticNumber : ℕ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.measurableChromaticNumber 16

/-- **Unconditional `111 / 5000000 = 0.0000222` Upper Bound on `m₁(ℝ¹⁶)`**:
The supremum `unitDistanceSupremeDensity` of centered-cube upper densities over all
Lebesgue-measurable unit-distance-avoiding subsets of `ℝ¹⁶` is at most `111 / 5000000`
(`< 1 / 45045 ≈ 0.000022200022`). -/
def UnitDistanceDensity16DBound111Div5000000 : Prop :=
  unitDistanceSupremeDensity ≤ 111 / 5000000

/-- **Centered-Cube Upper Density Bound `111 / 5000000 = 0.0000222` in `ℝ¹⁶`**:
Every Lebesgue-measurable (`NullMeasurableSet · volume`) subset `A ⊆ ℝ¹⁶` avoiding Euclidean
distance `1` has centered-cube upper density at most `111 / 5000000`. -/
def UnitDistanceAvoiding16DMeasurableSetBound111Div5000000 : Prop :=
  ∀ A : Set Space16, NullMeasurableSet A volume → IsUnitDistanceAvoiding A →
    upperCubeDensity A ≤ 111 / 5000000

/-- **Unconditional Measurable Chromatic Number Lower Bound `χ_m(ℝ¹⁶) ≥ 45046`**:
Every Lebesgue-measurable unit-distance-avoiding coloring of sixteen-dimensional Euclidean space
requires at least `45046` colors. -/
def MeasurableChromaticNumber16DAtLeast45046 : Prop :=
  45046 ≤ measurableChromaticNumber

end TruthMines.UnitDistanceDensity16D

namespace TruthMines.Results.UnitDistanceDensity16D

/-- Claim asserting `UnitDistanceDensity16DBound111Div5000000`. -/
def Claim.unitDistanceDensity16DBound111Div5000000_proved : Prop :=
  TruthMines.UnitDistanceDensity16D.UnitDistanceDensity16DBound111Div5000000

/-- Claim asserting `UnitDistanceAvoiding16DMeasurableSetBound111Div5000000`. -/
def Claim.unitDistanceAvoiding16DMeasurableSetBound111Div5000000_proved : Prop :=
  TruthMines.UnitDistanceDensity16D.UnitDistanceAvoiding16DMeasurableSetBound111Div5000000

/-- Claim asserting `MeasurableChromaticNumber16DAtLeast45046`. -/
def Claim.measurableChromaticNumber16DAtLeast45046_proved : Prop :=
  TruthMines.UnitDistanceDensity16D.MeasurableChromaticNumber16DAtLeast45046

end TruthMines.Results.UnitDistanceDensity16D
