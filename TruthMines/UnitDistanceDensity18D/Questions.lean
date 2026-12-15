import TruthMines.UnitDistanceDensity18D.MainBound

/-!
# Named Questions and Frontier for 18D Unit-Distance-Avoiding Density and Chromatic Number

Registers the settled unconditional upper bounds `m₁(ℝ¹⁸) ≤ 69 / 12500000` (`= 0.00000552 < 1 / 181159`)
and `upperCubeDensity A ≤ 69 / 12500000` together with the measurable chromatic lower bound
`181160 ≤ measurableChromaticNumber` (`χ_m(ℝ¹⁸) ≥ 181160`), alongside open follow-up questions in
`#frontier` (`m₁(ℝ¹⁸) < 1 / 181160` for `χ_m(ℝ¹⁸) ≥ 181161`, and `m₁(ℝ¹⁸) ≤ 1 / 500000` toward the
Conway–Sloane laminated lattice `Λ₁₈` sphere-packing lower bound
`2⁻¹⁸ Δ₁₈(Λ₁₈) = π⁹ / (761012879360 √3) ≈ 2.26146 × 10⁻⁸`).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity18D

open MeasureTheory

/-! ## Settled questions -/

/-- **Unconditional `69 / 12500000 = 0.00000552` Upper Bound on `m₁(ℝ¹⁸)`**:
The supremum `unitDistanceSupremeDensity` of centered-cube upper densities over all
Lebesgue-measurable unit-distance-avoiding subsets of `ℝ¹⁸` is at most `69 / 12500000`
(`< 1 / 181159 ≈ 0.0000055200128`). -/
def UnitDistanceDensity18DBound69Div12500000 : Prop :=
  unitDistanceSupremeDensity ≤ 69 / 12500000

theorem unitDistanceDensity18DBound69Div12500000_proved :
    UnitDistanceDensity18DBound69Div12500000 :=
  unitDistanceSupremeDensity_le_69_div_12500000

/-- **Centered-Cube Upper Density Bound `69 / 12500000 = 0.00000552` in `ℝ¹⁸`**:
Every Lebesgue-measurable (`NullMeasurableSet · volume`) subset `A ⊆ ℝ¹⁸` avoiding Euclidean
distance `1` has centered-cube upper density at most `69 / 12500000`. -/
def UnitDistanceAvoiding18DMeasurableSetBound69Div12500000 : Prop :=
  ∀ A : Set Space18, NullMeasurableSet A volume → IsUnitDistanceAvoiding A →
    upperCubeDensity A ≤ 69 / 12500000

theorem unitDistanceAvoiding18DMeasurableSetBound69Div12500000_proved :
    UnitDistanceAvoiding18DMeasurableSetBound69Div12500000 :=
  fun _ hA_meas hA_avoid => upperCubeDensity_le_69_div_12500000 hA_meas hA_avoid

/-- **Unconditional Measurable Chromatic Number Lower Bound `χ_m(ℝ¹⁸) ≥ 181160`**:
Every Lebesgue-measurable unit-distance-avoiding coloring of eighteen-dimensional Euclidean space
requires at least `181160` colors. -/
def MeasurableChromaticNumber18DAtLeast181160 : Prop :=
  181160 ≤ measurableChromaticNumber

theorem measurableChromaticNumber18DAtLeast181160_proved :
    MeasurableChromaticNumber18DAtLeast181160 :=
  measurableChromaticNumber_ge_181160

/-! ## Open next questions in the vein -/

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
