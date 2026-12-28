module

public import TruthMines.Results.UnitDistanceDensity16D.Statement

/-!
# Open Follow-Up Questions for 16D Unit-Distance-Avoiding Density and Chromatic Number

Records open follow-up questions beyond the settled bounds proved in
`TruthMines.Results.UnitDistanceDensity16D.Solution`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity16D

/-- **Crossing the 45047-Coloring Measurable Density Threshold `m₁(ℝ¹⁶) < 1 / 45046`**:
Does the supreme centered-cube upper density of Lebesgue-measurable unit-distance-avoiding sets in
`ℝ¹⁶` satisfy `m₁(ℝ¹⁶) < 1 / 45046` (`≈ 0.00002219953`), which would establish `χ_m(ℝ¹⁶) ≥ 45047`? -/
def UnitDistanceDensity16DStrictlyBelowOneDiv45046 : Prop :=
  unitDistanceSupremeDensity < 1 / 45046

/-- **Closing the Gap Toward the Barnes–Wall Lattice `Λ₁₆` Sphere-Packing Lower Bound (`m₁(ℝ¹⁶) ≤ 1 / 100000`)**:
Placing open balls of radius `1 / 2` at the centers of the 16D Barnes–Wall lattice sphere packing
`Λ₁₆` (`Δ₁₆(Λ₁₆) = π⁸ / (16 · 8!) = π⁸ / 645120 ≈ 0.0147082`) achieves unit-distance-avoiding
density `2⁻¹⁶ Δ₁₆(Λ₁₆) = π⁸ / 42278584320 ≈ 2.24429 × 10⁻⁷`. Does `m₁(ℝ¹⁶) ≤ 1 / 100000` (`= 0.00001`) hold? -/
def UnitDistanceDensity16DAtMostOneDiv100000 : Prop :=
  unitDistanceSupremeDensity ≤ 1 / 100000

end TruthMines.UnitDistanceDensity16D
