module

public import TruthMines.Core.Geometry.EuclideanPeriodization

/-!
# Statements for 4D Unit-Distance-Avoiding Upper Density and Measurable Chromatic Number

Declares the 4D Euclidean unit-distance-avoiding density vocabulary (`Space4`, `centeredCube`,
`IsUnitDistanceAvoiding`, `cubeDensityAt`, `upperCubeDensity`, `unitDistanceDensitySet`,
`unitDistanceSupremeDensity`) and the settled upper-bound and twelve-color measurable chromatic
lower-bound claims.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity4D

/-- Four-dimensional Euclidean space `ℝ⁴` equipped with the `L²` norm. -/
abbrev Space4 : Type := TruthMines.Core.Geometry.EuclideanPeriodization.Space 4

/-- The closed centered hypercube `[-L / 2, L / 2]⁴` of side length `L` in `ℝ⁴`. -/
abbrev centeredCube (L : ℝ) : Set Space4 :=
  TruthMines.Core.Geometry.EuclideanPeriodization.centeredCube 4 L

/-- A subset `A ⊆ ℝ⁴` avoids unit distances if no two points of `A` lie at Euclidean distance `1`. -/
abbrev IsUnitDistanceAvoiding (A : Set Space4) : Prop :=
  TruthMines.Core.Geometry.EuclideanPeriodization.IsUnitDistanceAvoiding A

/-- Normalized volume fraction of `A` inside the centered hypercube `[-L / 2, L / 2]⁴`. -/
noncomputable abbrev cubeDensityAt (A : Set Space4) (L : ℝ) : ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.cubeDensityAt A L

/-- Centered-cube upper density `d̄(A) = limsup_{L → ∞} vol(A ∩ [-L/2, L/2]⁴) / L⁴`. -/
noncomputable abbrev upperCubeDensity (A : Set Space4) : ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.upperCubeDensity A

/-- The set of centered-cube upper densities of all Lebesgue-measurable unit-distance-avoiding
subsets of `ℝ⁴`. -/
abbrev unitDistanceDensitySet : Set ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.unitDistanceDensitySet 4

/-- The supreme centered-cube upper density `m₁(ℝ⁴)` over all Lebesgue-measurable
unit-distance-avoiding sets `A ⊆ ℝ⁴`. -/
noncomputable abbrev unitDistanceSupremeDensity : ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.unitDistanceSupremeDensity 4

/-- **Unconditional `447209 / 5000000 = 0.0894418` Upper Bound on `m₁(ℝ⁴)`**:
The supremum `unitDistanceSupremeDensity` of centered-cube upper densities over all
Lebesgue-measurable unit-distance-avoiding subsets of `ℝ⁴` is at most `447209 / 5000000`
(`< 44721 / 500000 = 0.0894420 < 8964961832167 / 100000000000000`). -/
def UnitDistanceDensity4DBound447209Div5000000 : Prop :=
  unitDistanceSupremeDensity ≤ 447209 / 5000000

/-- **Centered-Cube Upper Density Bound `44721 / 500000 = 0.089442` in `ℝ⁴`**:
Every Lebesgue-measurable subset `A ⊆ ℝ⁴` avoiding Euclidean distance `1` has centered-cube upper
density at most `44721 / 500000`. -/
def UnitDistanceAvoiding4DMeasurableSetBound44721Div500000 : Prop :=
  ∀ A : Set Space4, MeasureTheory.NullMeasurableSet A MeasureTheory.volume → IsUnitDistanceAvoiding A →
    upperCubeDensity A ≤ 44721 / 500000

/-- **Twelve-Color Measurable Chromatic Number of `ℝ⁴` (`χ_m(ℝ⁴) ≥ 12`)**:
Every finite cover of `ℝ⁴` by `k` Lebesgue-measurable unit-distance-avoiding sets satisfies
`12 ≤ k`. -/
def MeasurableChromaticNumber4DAtLeast12 : Prop :=
  ∀ (k : Nat) (C : Fin k → Set Space4),
    (∀ i : Fin k, MeasureTheory.NullMeasurableSet (C i) MeasureTheory.volume) →
    (∀ i : Fin k, IsUnitDistanceAvoiding (C i)) →
    (⋃ i : Fin k, C i) = Set.univ →
    12 ≤ k

end TruthMines.UnitDistanceDensity4D

namespace TruthMines.Results.UnitDistanceDensity4D

/-- Claim asserting `UnitDistanceDensity4DBound447209Div5000000`. -/
def Claim.unitDistanceDensity4DBound447209Div5000000_proved : Prop :=
  TruthMines.UnitDistanceDensity4D.UnitDistanceDensity4DBound447209Div5000000

/-- Claim asserting `UnitDistanceAvoiding4DMeasurableSetBound44721Div500000`. -/
def Claim.unitDistanceAvoiding4DMeasurableSetBound44721Div500000_proved : Prop :=
  TruthMines.UnitDistanceDensity4D.UnitDistanceAvoiding4DMeasurableSetBound44721Div500000

/-- Claim asserting `MeasurableChromaticNumber4DAtLeast12`. -/
def Claim.measurableChromaticNumber4DAtLeast12_proved : Prop :=
  TruthMines.UnitDistanceDensity4D.MeasurableChromaticNumber4DAtLeast12

end TruthMines.Results.UnitDistanceDensity4D
