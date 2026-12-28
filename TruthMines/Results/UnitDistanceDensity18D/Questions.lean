module

public import TruthMines.Results.UnitDistanceDensity18D.Statement

/-!
# Open Follow-Up Questions for 18D Unit-Distance-Avoiding Density and Chromatic Number

Records open follow-up questions beyond the settled bounds proved in
`TruthMines.Results.UnitDistanceDensity18D.Solution`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity18D

/-- **Crossing the 181161-Coloring Measurable Density Threshold `m₁(ℝ¹⁸) < 1 / 181160`**:
Does the supreme centered-cube upper density of Lebesgue-measurable unit-distance-avoiding sets in
`ℝ¹⁸` satisfy `m₁(ℝ¹⁸) < 1 / 181160` (`≈ 0.000005519982`), which would establish `χ_m(ℝ¹⁸) ≥ 181161`? -/
def UnitDistanceDensity18DStrictlyBelowOneDiv181160 : Prop :=
  unitDistanceSupremeDensity < 1 / 181160

/-- **Closing the Gap Toward the Laminated Lattice `Λ₁₈` Sphere-Packing Lower Bound (`m₁(ℝ¹⁸) ≤ 1 / 500000`)**:
Placing open balls of radius `1 / 2` at the centers of the 18D Conway–Sloane laminated lattice sphere
packing `Λ₁₈` (`Δ₁₈(Λ₁₈) = π⁹ / (9! · 8 √3) = π⁹ / (2903040 √3) ≈ 0.0059283`) achieves
unit-distance-avoiding density `2⁻¹⁸ Δ₁₈(Λ₁₈) = π⁹ / (761012879360 √3) ≈ 2.26146 × 10⁻⁸`.
Does `m₁(ℝ¹⁸) ≤ 1 / 500000` (`= 0.000002`) hold? -/
def UnitDistanceDensity18DAtMostOneDiv500000 : Prop :=
  unitDistanceSupremeDensity ≤ 1 / 500000

end TruthMines.UnitDistanceDensity18D
