module

public import TruthMines.Results.UnitDistanceDensity6D.Statement

/-!
# Open Follow-Up Questions for 6D Unit-Distance-Avoiding Density and Chromatic Number

Records open follow-up questions beyond the settled bounds proved in
`TruthMines.Results.UnitDistanceDensity6D.Solution`: `m₁(ℝ⁶) < 1 / 55` for `χ_m(ℝ⁶) ≥ 56`, and `m₁(ℝ⁶) ≤ 1 / 150` toward the classical `E₆` lattice sphere-packing lower bound.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity6D

/-- **Crossing the 56-Coloring Measurable Density Threshold `m₁(ℝ⁶) < 1 / 55`**:
Does the supreme centered-cube upper density of Lebesgue-measurable unit-distance-avoiding sets in
`ℝ⁶` satisfy `m₁(ℝ⁶) < 1 / 55` (`≈ 0.0181818`), which would establish `χ_m(ℝ⁶) ≥ 56`? -/
def UnitDistanceDensity6DStrictlyBelowOneDiv55 : Prop :=
  unitDistanceSupremeDensity < 1 / 55

/-- **Closing the Gap Toward the `E₆` Lattice Sphere-Packing Lower Bound (`m₁(ℝ⁶) ≤ 1 / 150`)**:
Placing open balls of radius `1 / 2` at the centers of the `E₆` root-lattice sphere packing
(packing density `Δ₆(E₆) = π³ / (84 √3) ≈ 0.21329`) achieves unit-distance-avoiding density
`2⁻⁶ Δ₆(E₆) = π³ / (5376 √3) ≈ 0.0033326`. Does `m₁(ℝ⁶) ≤ 1 / 150` (`≈ 0.0066667`) hold? -/
def UnitDistanceDensity6DAtMostOneDiv150 : Prop :=
  unitDistanceSupremeDensity ≤ 1 / 150

end TruthMines.UnitDistanceDensity6D
