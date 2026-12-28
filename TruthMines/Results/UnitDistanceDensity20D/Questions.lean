module

public import TruthMines.Results.UnitDistanceDensity20D.Statement

/-!
# Open Follow-Up Questions for 20D Unit-Distance-Avoiding Density and Chromatic Number

Records open follow-up questions beyond the settled bounds proved in
`TruthMines.Results.UnitDistanceDensity20D.Solution`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity20D

/-- **Crossing the 697838-Coloring Measurable Density Threshold `m₁(ℝ²⁰) < 1 / 697837`**:
Does the supreme centered-cube upper density of Lebesgue-measurable unit-distance-avoiding sets in
`ℝ²⁰` satisfy `m₁(ℝ²⁰) < 1 / 697837`, which would establish `χ_m(ℝ²⁰) ≥ 697838`? -/
def UnitDistanceDensity20DStrictlyBelowOneDiv697837 : Prop :=
  unitDistanceSupremeDensity < 1 / 697837

/-- **Closing the Gap Toward the Laminated Lattice `Λ₂₀` Sphere-Packing Lower Bound (`m₁(ℝ²⁰) ≤ 1 / 2000000`)**:
Placing open balls of radius `1 / 2` at the centers of the 20D Conway-Sloane laminated lattice sphere
packing `Λ₂₀` achieves a positive lower bound on `m₁(ℝ²⁰)`. Does `m₁(ℝ²⁰) ≤ 1 / 2000000` hold? -/
def UnitDistanceDensity20DAtMostOneDiv2000000 : Prop :=
  unitDistanceSupremeDensity ≤ 1 / 2000000

end TruthMines.UnitDistanceDensity20D
