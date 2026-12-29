module

public import TruthMines.Results.UnitDistanceDensity14D.Statement

/-!
# Open Follow-Up Questions for 14D Unit-Distance-Avoiding Density and Chromatic Number

Records open follow-up questions beyond the settled bounds proved in
`TruthMines.Results.UnitDistanceDensity14D.Solution`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity14D

/-- **Crossing the 13159-Coloring Measurable Density Threshold `m₁(ℝ¹⁴) < 1 / 13158`**:
Does the supreme centered-cube upper density of Lebesgue-measurable unit-distance-avoiding sets in
`ℝ¹⁴` satisfy `m₁(ℝ¹⁴) < 1 / 13158` (`≈ 0.0000759994`), which would establish `χ_m(ℝ¹⁴) ≥ 13159`? -/
def UnitDistanceDensity14DStrictlyBelowOneDiv13158 : Prop :=
  unitDistanceSupremeDensity < 1 / 13158

/-- **Closing the Gap Toward the Laminated Lattice `Λ₁₄` Sphere-Packing Lower Bound (`m₁(ℝ¹⁴) ≤ 1 / 100000`)**:
Placing open balls of radius `1 / 2` at the centers of the 14D laminated lattice sphere packing
`Λ₁₄` (`Δ₁₄(Λ₁₄) = π⁷ / (80640 √3) ≈ 0.0216241`) achieves unit-distance-avoiding density
`2⁻¹⁴ Δ₁₄(Λ₁₄) = π⁷ / (1321205760 √3) ≈ 0.0000013198`. Does `m₁(ℝ¹⁴) ≤ 1 / 100000` (`= 0.00001`) hold? -/
def UnitDistanceDensity14DAtMostOneDiv100000 : Prop :=
  unitDistanceSupremeDensity ≤ 1 / 100000

end TruthMines.UnitDistanceDensity14D
