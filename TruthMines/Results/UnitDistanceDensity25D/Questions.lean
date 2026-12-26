module

public import TruthMines.Results.UnitDistanceDensity25D.Statement

/-!
# Open Frontier Questions for 25D Unit-Distance-Avoiding Density and Chromatic Number

Settled bounds and proofs live in `Statement.lean` and `Solution.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity25D

/-- **Crossing the 20202022-Coloring Measurable Density Threshold `m₁(ℝ²⁵) < 1 / 20202021`**:
Does the supreme centered-cube upper density of Lebesgue-measurable unit-distance-avoiding sets in
`ℝ²⁵` satisfy `m₁(ℝ²⁵) < 1 / 20202021` (`≈ 4.94999980 × 10⁻⁸`), which would establish
`χ_m(ℝ²⁵) ≥ 20202022`? -/
def UnitDistanceDensity25DStrictlyBelowOneDiv20202021 : Prop :=
  unitDistanceSupremeDensity < 1 / 20202021

/-- **Closing the Gap Toward the Laminated Lattice `Λ₂₅` Sphere-Packing Lower Bound (`m₁(ℝ²⁵) ≤ 1 / 1000000000`)**:
Placing open balls of radius `1 / 2` at the centers of the 25D laminated lattice sphere packing
`Λ₂₅` over the Leech lattice `Λ₂₄` (`Δ₂₅(Λ₂₅) = 2^{25/2} π¹² / 7905853580625 ≈ 6.7721201 × 10⁻⁴`)
achieves unit-distance-avoiding density
`2⁻²⁵ Δ₂₅(Λ₂₅) = √2 π¹² / (2¹³ · 7905853580625) ≈ 2.0182491 × 10⁻¹¹`. Does
`m₁(ℝ²⁵) ≤ 1 / 1000000000` (`= 10⁻⁹`) hold? -/
def UnitDistanceDensity25DAtMostOneDiv1000000000 : Prop :=
  unitDistanceSupremeDensity ≤ 1 / 1000000000

end TruthMines.UnitDistanceDensity25D
