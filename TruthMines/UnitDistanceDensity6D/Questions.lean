import TruthMines.Frontier
import TruthMines.UnitDistanceDensity6D.MainBound

/-!
# Named Questions and Frontier for 6D Unit-Distance-Avoiding Density and Chromatic Number

Registers the settled unconditional upper bounds `m₁(ℝ⁶) ≤ 911 / 50000` (`= 0.01822 < 1 / 54`)
and `upperCubeDensity A ≤ 911 / 50000` together with the measurable chromatic lower bound
`55 ≤ measurableChromaticNumber` (`χ_m(ℝ⁶) ≥ 55`), alongside open follow-up questions in
`#frontier` (`m₁(ℝ⁶) < 1 / 55` for `χ_m(ℝ⁶) ≥ 56`, and `m₁(ℝ⁶) ≤ 1 / 150` toward the classical
`E₆` lattice sphere-packing lower bound `2⁻⁶ Δ₆(E₆) = π³ / (5376 √3) ≈ 0.0033326`).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity6D

open MeasureTheory

/-! ## Settled questions -/

/-- **Unconditional `911 / 50000 = 0.01822` Upper Bound on `m₁(ℝ⁶)`**:
The supremum `unitDistanceSupremeDensity` of centered-cube upper densities over all
Lebesgue-measurable unit-distance-avoiding subsets of `ℝ⁶` is at most `911 / 50000`
(`< 1 / 54 ≈ 0.0185185`). -/
@[open_question, search_keys "unit-distance-avoiding sets R^6 upper density" "m_1(R^6)" "911/50000" "1/54"]
def UnitDistanceDensity6DBound911Div50000 : Prop :=
  unitDistanceSupremeDensity ≤ 911 / 50000

theorem unitDistanceDensity6DBound911Div50000_proved :
    UnitDistanceDensity6DBound911Div50000 :=
  unitDistanceSupremeDensity_le_911_div_50000

/-- **Centered-Cube Upper Density Bound `911 / 50000 = 0.01822` in `ℝ⁶`**:
Every Lebesgue-measurable (`NullMeasurableSet · volume`) subset `A ⊆ ℝ⁶` avoiding Euclidean
distance `1` has centered-cube upper density at most `911 / 50000`. -/
@[open_question, search_keys "unit-distance-avoiding density R^6" "911/50000" "planar hypermetric Fourier constraint 6D"]
def UnitDistanceAvoiding6DMeasurableSetBound911Div50000 : Prop :=
  ∀ A : Set Space6, NullMeasurableSet A volume → IsUnitDistanceAvoiding A →
    upperCubeDensity A ≤ 911 / 50000

theorem unitDistanceAvoiding6DMeasurableSetBound911Div50000_proved :
    UnitDistanceAvoiding6DMeasurableSetBound911Div50000 :=
  fun _ hA_meas hA_avoid => upperCubeDensity_le_911_div_50000 hA_meas hA_avoid

/-- **Unconditional Measurable Chromatic Number Lower Bound `χ_m(ℝ⁶) ≥ 55`**:
Every Lebesgue-measurable unit-distance-avoiding coloring of six-dimensional Euclidean space
requires at least `55` colors. -/
@[open_question, search_keys "measurable chromatic number of R^6" "chi_m(R^6) >= 55" "Hadwiger-Nelson 6D"]
def MeasurableChromaticNumber6DAtLeast55 : Prop :=
  55 ≤ measurableChromaticNumber

theorem measurableChromaticNumber6DAtLeast55_proved :
    MeasurableChromaticNumber6DAtLeast55 :=
  measurableChromaticNumber_ge_55

/-! ## Open next questions in the vein -/

/-- **Crossing the 56-Coloring Measurable Density Threshold `m₁(ℝ⁶) < 1 / 55`**:
Does the supreme centered-cube upper density of Lebesgue-measurable unit-distance-avoiding sets in
`ℝ⁶` satisfy `m₁(ℝ⁶) < 1 / 55` (`≈ 0.0181818`), which would establish `χ_m(ℝ⁶) ≥ 56`? -/
@[open_question, search_keys "measurable chromatic number of R^6" "m_1(R^6) < 1/55" "chi_m(R^6) >= 56"]
def UnitDistanceDensity6DStrictlyBelowOneDiv55 : Prop :=
  unitDistanceSupremeDensity < 1 / 55

/-- **Closing the Gap Toward the `E₆` Lattice Sphere-Packing Lower Bound (`m₁(ℝ⁶) ≤ 1 / 150`)**:
Placing open balls of radius `1 / 2` at the centers of the `E₆` root-lattice sphere packing
(packing density `Δ₆(E₆) = π³ / (84 √3) ≈ 0.21329`) achieves unit-distance-avoiding density
`2⁻⁶ Δ₆(E₆) = π³ / (5376 √3) ≈ 0.0033326`. Does `m₁(ℝ⁶) ≤ 1 / 150` (`≈ 0.0066667`) hold? -/
@[open_question, search_keys "E_6 sphere packing density R^6" "m_1(R^6) <= 1/150" "measurable independence ratio R^6"]
def UnitDistanceDensity6DAtMostOneDiv150 : Prop :=
  unitDistanceSupremeDensity ≤ 1 / 150

end TruthMines.UnitDistanceDensity6D
