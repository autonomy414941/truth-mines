module

public import TruthMines.Core.Geometry.EuclideanPeriodization

/-!
# Statements for 17D Unit-Distance-Avoiding Density and Measurable Chromatic Number

Specializes the canonical dimension-generic definitions of
`TruthMines.Core.Geometry.EuclideanPeriodization` to dimension `d = 17` and states the
unconditional upper bounds `m₁(ℝ¹⁷) ≤ 2310589 / 200000000000` and
`upperCubeDensity A ≤ 2310589 / 200000000000`, together with the measurable chromatic lower bound
`86559 ≤ measurableChromaticNumber`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity17D

open MeasureTheory

/-- Seventeen-dimensional Euclidean space `ℝ¹⁷` equipped with the `L²` norm. -/
abbrev Space17 : Type := TruthMines.Core.Geometry.EuclideanPeriodization.Space 17

/-- A subset `A ⊆ ℝ¹⁷` avoids unit distances if no two points of `A` lie at Euclidean distance `1`. -/
abbrev IsUnitDistanceAvoiding (A : Set Space17) : Prop :=
  TruthMines.Core.Geometry.EuclideanPeriodization.IsUnitDistanceAvoiding (d := 17) A

/-- Centered-cube upper density `d̄(A) = limsup_{L → ∞} vol(A ∩ [-L/2, L/2]¹⁷) / L¹⁷`. -/
noncomputable abbrev upperCubeDensity (A : Set Space17) : ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.upperCubeDensity (d := 17) A

/-- Supreme centered-cube upper density `m₁(ℝ¹⁷)` over all Lebesgue-measurable unit-distance-avoiding
subsets of `ℝ¹⁷`. -/
noncomputable abbrev unitDistanceSupremeDensity : ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.unitDistanceSupremeDensity 17

/-- Measurable chromatic number `χ_m(ℝ¹⁷)` of seventeen-dimensional Euclidean space. -/
noncomputable abbrev measurableChromaticNumber : ℕ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.measurableChromaticNumber 17

/-- **Unconditional `2310589 / 200000000000 = 0.000011552945` Upper Bound on `m₁(ℝ¹⁷)`**:
The supremum `unitDistanceSupremeDensity` of centered-cube upper densities over all
Lebesgue-measurable unit-distance-avoiding subsets of `ℝ¹⁷` is at most `2310589 / 200000000000`
(`< 1 / 86558 ≈ 0.0000115529471568`). -/
def Claim.unitDistanceDensity17DBound2310589Div200000000000 : Prop :=
  unitDistanceSupremeDensity ≤ 2310589 / 200000000000

/-- **Centered-Cube Upper Density Bound `2310589 / 200000000000 = 0.000011552945` in `ℝ¹⁷`**:
Every Lebesgue-measurable (`NullMeasurableSet · volume`) subset `A ⊆ ℝ¹⁷` avoiding Euclidean
distance `1` has centered-cube upper density at most `2310589 / 200000000000`. -/
def Claim.unitDistanceAvoiding17DMeasurableSetBound2310589Div200000000000 : Prop :=
  ∀ A : Set Space17, NullMeasurableSet A volume → IsUnitDistanceAvoiding A →
    upperCubeDensity A ≤ 2310589 / 200000000000

/-- **Unconditional Measurable Chromatic Number Lower Bound `χ_m(ℝ¹⁷) ≥ 86559`**:
Every Lebesgue-measurable unit-distance-avoiding coloring of seventeen-dimensional Euclidean space
requires at least `86559` colors. -/
def Claim.measurableChromaticNumber17DAtLeast86559 : Prop :=
  86559 ≤ measurableChromaticNumber

end TruthMines.Results.UnitDistanceDensity17D
