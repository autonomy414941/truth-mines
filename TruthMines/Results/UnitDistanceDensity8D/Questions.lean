module

public import TruthMines.Results.UnitDistanceDensity8D.Statement

/-!
# Open Questions for 8D Unit-Distance-Avoiding Density and Chromatic Number

The settled upper bounds and measurable chromatic number lower bound live in `Statement.lean`
and `Solution.lean`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity8D

/-- **Crossing the 199-Coloring Measurable Density Threshold `m₁(ℝ⁸) < 1 / 198`**:
Does the supreme centered-cube upper density of Lebesgue-measurable unit-distance-avoiding sets in
`ℝ⁸` satisfy `m₁(ℝ⁸) < 1 / 198` (`≈ 0.0050505`), which would establish `χ_m(ℝ⁸) ≥ 199`? -/
def UnitDistanceDensity8DStrictlyBelowOneDiv198 : Prop :=
  unitDistanceSupremeDensity < 1 / 198

/-- **Closing the Gap Toward Viazovska's `E₈` Sphere-Packing Lower Bound (`m₁(ℝ⁸) ≤ 1 / 500`)**:
Placing open balls of radius `1 / 2` at the centers of the optimal `E₈` lattice sphere packing
(Viazovska 2017, packing density `Δ₈(E₈) = π⁴ / 384 ≈ 0.25367`) achieves unit-distance-avoiding
density `2⁻⁸ Δ₈(E₈) = π⁴ / 98304 ≈ 0.00099089`. Does `m₁(ℝ⁸) ≤ 1 / 500` (`= 0.002`) hold? -/
def UnitDistanceDensity8DAtMostOneDiv500 : Prop :=
  unitDistanceSupremeDensity ≤ 1 / 500

end TruthMines.Results.UnitDistanceDensity8D
