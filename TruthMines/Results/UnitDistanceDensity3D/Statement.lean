module

public import TruthMines.Core.Geometry.EuclideanPeriodization

/-!
# Statements for 3D Unit-Distance-Avoiding Upper Density

Declares the 3D Euclidean unit-distance-avoiding density vocabulary (`Space3`, `centeredCube`,
`IsUnitDistanceAvoiding`, `cubeDensityAt`, `upperCubeDensity`, `unitDistanceDensitySet`,
`unitDistanceSupremeDensity`) and the two settled upper-bound claims.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.UnitDistanceDensity3D

open MeasureTheory

/-- Three-dimensional Euclidean space `ℝ³` equipped with the `L²` norm. -/
abbrev Space3 : Type := TruthMines.Core.Geometry.EuclideanPeriodization.Space 3

/-- The closed centered cube `[-L / 2, L / 2]³` of side length `L` in `ℝ³`. -/
abbrev centeredCube (L : ℝ) : Set Space3 :=
  TruthMines.Core.Geometry.EuclideanPeriodization.centeredCube 3 L

/-- A subset `A ⊆ ℝ³` avoids unit distances if no two points of `A` lie at Euclidean distance `1`. -/
abbrev IsUnitDistanceAvoiding (A : Set Space3) : Prop :=
  TruthMines.Core.Geometry.EuclideanPeriodization.IsUnitDistanceAvoiding A

/-- Normalized volume fraction of `A` inside the centered cube `[-L / 2, L / 2]³`. -/
noncomputable abbrev cubeDensityAt (A : Set Space3) (L : ℝ) : ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.cubeDensityAt A L

/-- Centered-cube upper density `d̄(A) = limsup_{L → ∞} vol(A ∩ [-L/2, L/2]³) / L³`. -/
noncomputable abbrev upperCubeDensity (A : Set Space3) : ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.upperCubeDensity A

/-- The set of centered-cube upper densities of all Lebesgue-measurable unit-distance-avoiding
subsets of `ℝ³`. -/
abbrev unitDistanceDensitySet : Set ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.unitDistanceDensitySet 3

/-- The supreme centered-cube upper density `m₁(ℝ³)` over all Lebesgue-measurable
unit-distance-avoiding sets `A ⊆ ℝ³`. -/
noncomputable abbrev unitDistanceSupremeDensity : ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.unitDistanceSupremeDensity 3

/-- **Unconditional `185537 / 1250000 = 0.1484296` Upper Bound on `m₁(ℝ³)`**:
The supremum `unitDistanceSupremeDensity` of centered-cube upper densities over all
Lebesgue-measurable unit-distance-avoiding subsets of `ℝ³` is at most `185537 / 1250000`
(`< 14843 / 100000 = 0.148430`). -/
def UnitDistanceDensity3DBound185537Div1250000 : Prop :=
  unitDistanceSupremeDensity ≤ 185537 / 1250000

/-- Claim asserting `UnitDistanceDensity3DBound185537Div1250000`. -/
def Claim.unitDistanceDensity3DBound185537Div1250000_proved : Prop :=
  UnitDistanceDensity3DBound185537Div1250000

/-- **Centered-Cube Upper Density Bound `14843 / 100000 = 0.148430` in `ℝ³`**:
Every Lebesgue-measurable (`NullMeasurableSet · volume`) subset `A ⊆ ℝ³` avoiding Euclidean
distance `1` has centered-cube upper density at most `14843 / 100000`. -/
def UnitDistanceAvoidingMeasurableSetBound14843Div100000 : Prop :=
  ∀ A : Set Space3, NullMeasurableSet A volume → IsUnitDistanceAvoiding A →
    upperCubeDensity A ≤ 14843 / 100000

/-- Claim asserting `UnitDistanceAvoidingMeasurableSetBound14843Div100000`. -/
def Claim.unitDistanceAvoidingMeasurableSetBound14843Div100000_proved : Prop :=
  UnitDistanceAvoidingMeasurableSetBound14843Div100000

end TruthMines.Results.UnitDistanceDensity3D
