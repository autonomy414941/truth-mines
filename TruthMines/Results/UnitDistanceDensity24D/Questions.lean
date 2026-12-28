module

public import TruthMines.Results.UnitDistanceDensity24D.Statement

/-!
# Open Follow-Up Questions for 24D Unit-Distance-Avoiding Density and Chromatic Number

Records open follow-up questions beyond the settled bounds proved in
`TruthMines.Results.UnitDistanceDensity24D.Solution`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity24D

/-- **Crossing the `10,869,567`-Coloring Measurable Density Threshold `m₁(ℝ²⁴) < 1 / 10869566`**. -/
def UnitDistanceDensity24DStrictlyBelow1Div10869566 : Prop :=
  unitDistanceSupremeDensity < 1 / 10869566

/-- **Closing the Gap Toward the Leech Lattice `Λ₂₄` Sphere-Packing Lower Bound (`m₁(ℝ²⁴) ≤ 1 / 25000000`)**:
Cohn, Kumar, Miller, Radchenko, and Viazovska proved that the Leech lattice `Λ₂₄` achieves the optimal
sphere-packing center density `(1 / 2)²⁴ · π¹² / 12! ≈ 1.1535 × 10⁻⁸` for open radius-`1/2` balls in `ℝ²⁴`.
Does `m₁(ℝ²⁴) ≤ 1 / 25000000` hold? -/
def UnitDistanceDensity24DAtMost1Div25000000 : Prop :=
  unitDistanceSupremeDensity ≤ 1 / 25000000

end TruthMines.UnitDistanceDensity24D
