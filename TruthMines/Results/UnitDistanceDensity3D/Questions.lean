module

public import TruthMines.Results.UnitDistanceDensity3D.Statement

/-!
# Open Frontier Questions for 3D Unit-Distance-Avoiding Upper Density

Settled upper bounds `m₁(ℝ³) ≤ 185537 / 1250000` and `upperCubeDensity A ≤ 14843 / 100000`
live in `Statement.lean` and `Solution.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.UnitDistanceDensity3D

/-- **Crossing the Eight-Coloring Measurable Density Threshold `m₁(ℝ³) < 1 / 7`**:
Does the supreme centered-cube upper density of Lebesgue-measurable unit-distance-avoiding sets in
`ℝ³` satisfy `m₁(ℝ³) < 1 / 7` (`≈ 0.142857`), which would establish that the measurable chromatic
number of three-dimensional Euclidean space satisfies `χ_m(ℝ³) ≥ 8`? -/
def UnitDistanceDensity3DStrictlyBelowOneSeventh : Prop :=
  unitDistanceSupremeDensity < 1 / 7

/-- **Closing the Gap Toward Croft's Tortoise Lower Bound (`m₁(ℝ³) ≤ 1 / 10`)**:
Croft's 1967 truncated-sphere ("tortoise") construction on the body-centered cubic lattice achieves
unit-distance-avoiding density `≈ 0.07257` in `ℝ³`. Does `m₁(ℝ³) ≤ 1 / 10` hold? -/
def UnitDistanceDensity3DAtMost1Div10 : Prop :=
  unitDistanceSupremeDensity ≤ 1 / 10

end TruthMines.Results.UnitDistanceDensity3D
