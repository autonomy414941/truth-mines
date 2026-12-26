module

public import TruthMines.Results.UnitDistanceDensity15D.Statement

/-!
# Open Questions for 15D Unit-Distance-Avoiding Density and Chromatic Number

The settled upper bounds and measurable chromatic number lower bound live in `Statement.lean`
and `Solution.lean`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity15D

/-- **Crossing the 24717-Coloring Measurable Density Threshold `m₁(ℝ¹⁵) < 1 / 24716`**:
Does the supreme centered-cube upper density of Lebesgue-measurable unit-distance-avoiding sets in
`ℝ¹⁵` satisfy `m₁(ℝ¹⁵) < 1 / 24716` (`≈ 0.00004045962`), which would establish `χ_m(ℝ¹⁵) ≥ 24717`? -/
def UnitDistanceDensity15DStrictlyBelowOneDiv24716 : Prop :=
  unitDistanceSupremeDensity < 1 / 24716

/-- **Closing the Gap Toward the Laminated Lattice `Λ₁₅` Sphere-Packing Lower Bound (`m₁(ℝ¹⁵) ≤ 1 / 100000`)**:
Placing open balls of radius `1 / 2` at the centers of the 15D laminated lattice sphere packing
`Λ₁₅` (`Δ₁₅(Λ₁₅) = 8 √2 π⁷ / 2027025 ≈ 0.0168576`) achieves unit-distance-avoiding density
`2⁻¹⁵ Δ₁₅(Λ₁₅) = √2 π⁷ / 8302694400 ≈ 5.14452 × 10⁻⁷`. Does `m₁(ℝ¹⁵) ≤ 1 / 100000` (`= 0.00001`) hold? -/
def UnitDistanceDensity15DAtMostOneDiv100000 : Prop :=
  unitDistanceSupremeDensity ≤ 1 / 100000

end TruthMines.Results.UnitDistanceDensity15D
