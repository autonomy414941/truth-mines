module

public import TruthMines.Results.UnitDistanceDensity4D.Statement

/-!
# Open Follow-Up Questions for 4D Unit-Distance-Avoiding Upper Density

Records open follow-up questions beyond the settled bounds proved in
`TruthMines.Results.UnitDistanceDensity4D.Solution`: `m₁(ℝ⁴) < 1 / 12` (which would imply
`χ(ℝ⁴) ≥ 13`) and `m₁(ℝ⁴) ≤ 1 / 16` toward `D₄`-lattice packing/tortoise lower bounds.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity4D

/-- **Crossing the Thirteen-Coloring Density Threshold `m₁(ℝ⁴) < 1 / 12`**:
Does the supreme centered-cube upper density of Lebesgue-measurable unit-distance-avoiding sets in
`ℝ⁴` satisfy `m₁(ℝ⁴) < 1 / 12` (`≈ 0.083333`), which by Davies's measurable chromatic equality
(`χ(ℝ⁴) = χ_m(ℝ⁴)`, `arXiv:2610.12301`) would establish that the chromatic number of
four-dimensional Euclidean space is at least `13`? -/
def UnitDistanceDensity4DStrictlyBelowOneDiv12 : Prop :=
  unitDistanceSupremeDensity < 1 / 12

/-- **Closing the Gap Toward Four-Dimensional Tortoise Lower Bounds (`m₁(ℝ⁴) ≤ 1 / 16`)**:
`D₄`-lattice truncated-ball constructions in `ℝ⁴` achieve unit-distance-avoiding density above
`0.04`. Does `m₁(ℝ⁴) ≤ 1 / 16` (`= 0.0625`) hold? -/
def UnitDistanceDensity4DAtMostOneDiv16 : Prop :=
  unitDistanceSupremeDensity ≤ 1 / 16

end TruthMines.UnitDistanceDensity4D
