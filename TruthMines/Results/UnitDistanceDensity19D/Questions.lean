module

public import TruthMines.Results.UnitDistanceDensity19D.Statement

/-!
# Open Questions for 19D Unit-Distance-Avoiding Density and Chromatic Number

The settled upper bounds and measurable chromatic number lower bound live in `Statement.lean`
and `Solution.lean`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity19D

/-- **Crossing the 358168-Coloring Measurable Density Threshold `m₁(ℝ¹⁹) < 1 / 358167`**:
Does the supreme centered-cube upper density of Lebesgue-measurable unit-distance-avoiding sets in
`ℝ¹⁹` satisfy `m₁(ℝ¹⁹) < 1 / 358167` (`≈ 0.00000279199368`), which would establish `χ_m(ℝ¹⁹) ≥ 358168`? -/
def UnitDistanceDensity19DStrictlyBelowOneDiv358167 : Prop :=
  unitDistanceSupremeDensity < 1 / 358167

/-- **Closing the Gap Toward the Laminated Lattice `Λ₁₉` Sphere-Packing Lower Bound (`m₁(ℝ¹⁹) ≤ 1 / 1000000`)**:
Placing open balls of radius `1 / 2` at the centers of the 19D laminated lattice sphere packing
`Λ₁₉` (`Δ₁₉(Λ₁₉) = 64 √2 π⁹ / 654729075 ≈ 0.00412081`) achieves unit-distance-avoiding density
`2⁻¹⁹ Δ₁₉(Λ₁₉) = √2 π⁹ / 5363540582400 ≈ 7.85981 × 10⁻⁹` (and Bierbrauer–Edel's 6-coset
non-lattice sphere packing achieves `2⁻¹⁹ Δ₁₉ ≈ 7.91048 × 10⁻⁹`). Does `m₁(ℝ¹⁹) ≤ 1 / 1000000`
(`= 10⁻⁶`) hold? -/
def UnitDistanceDensity19DAtMostOneDiv1000000 : Prop :=
  unitDistanceSupremeDensity ≤ 1 / 1000000

end TruthMines.Results.UnitDistanceDensity19D
