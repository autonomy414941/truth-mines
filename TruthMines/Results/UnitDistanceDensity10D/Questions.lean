module

public import TruthMines.Results.UnitDistanceDensity10D.Statement

/-!
# Open Follow-Up Questions for 10D Unit-Distance-Avoiding Density and Chromatic Number

Records open follow-up questions beyond the settled bounds proved in
`TruthMines.Results.UnitDistanceDensity10D.Solution`: `m₁(ℝ¹⁰) < 1 / 760` for `χ_m(ℝ¹⁰) ≥ 761`, and `m₁(ℝ¹⁰) ≤ 1 / 5000` toward M. R. Best's 10D sphere-packing lower bound.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity10D

/-- **Crossing the 761-Coloring Measurable Density Threshold `m₁(ℝ¹⁰) < 1 / 760`**:
Does the supreme centered-cube upper density of Lebesgue-measurable unit-distance-avoiding sets in
`ℝ¹⁰` satisfy `m₁(ℝ¹⁰) < 1 / 760` (`≈ 0.001315789`), which would establish `χ_m(ℝ¹⁰) ≥ 761`? -/
def UnitDistanceDensity10DStrictlyBelowOneDiv760 : Prop :=
  unitDistanceSupremeDensity < 1 / 760

/-- **Closing the Gap Toward Best's `P_{10c}` Sphere-Packing Lower Bound (`m₁(ℝ¹⁰) ≤ 1 / 5000`)**:
Placing open balls of radius `1 / 2` at the centers of M. R. Best's 1980 non-lattice binary-code
10D sphere packing `P_{10c}` (center density `5 / 128`, packing density `Δ₁₀(P_{10c}) = π⁵ / 3072 ≈ 0.099615`)
achieves unit-distance-avoiding density `2⁻¹⁰ Δ₁₀(P_{10c}) = π⁵ / 3145728 ≈ 0.00009728`. Does
`m₁(ℝ¹⁰) ≤ 1 / 5000` (`= 0.0002`) hold? -/
def UnitDistanceDensity10DAtMostOneDiv5000 : Prop :=
  unitDistanceSupremeDensity ≤ 1 / 5000

end TruthMines.UnitDistanceDensity10D
