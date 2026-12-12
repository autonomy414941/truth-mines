import TruthMines.Frontier
import TruthMines.UnitDistanceDensity8D.MainBound

/-!
# Named Questions and Frontier for 8D Unit-Distance-Avoiding Density and Chromatic Number

Registers the settled unconditional upper bounds `m₁(ℝ⁸) ≤ 10149 / 2000000` (`= 0.0050745 < 1 / 197`)
and `upperCubeDensity A ≤ 10149 / 2000000` together with the measurable chromatic lower bound
`198 ≤ measurableChromaticNumber` (`χ_m(ℝ⁸) ≥ 198`), alongside open follow-up questions in
`#frontier` (`m₁(ℝ⁸) < 1 / 198` for `χ_m(ℝ⁸) ≥ 199`, and `m₁(ℝ⁸) ≤ 1 / 500` toward Viazovska's
`E₈` sphere-packing lower bound `2⁻⁸ Δ₈(E₈) = π⁴ / 98304 ≈ 0.00099089`).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity8D

open MeasureTheory

/-! ## Settled questions -/

/-- **Unconditional `10149 / 2000000 = 0.0050745` Upper Bound on `m₁(ℝ⁸)`**:
The supremum `unitDistanceSupremeDensity` of centered-cube upper densities over all
Lebesgue-measurable unit-distance-avoiding subsets of `ℝ⁸` is at most `10149 / 2000000`
(`< 1 / 197 ≈ 0.00507614`). -/
@[open_question, search_keys "unit-distance-avoiding sets R^8 upper density" "m_1(R^8)" "10149/2000000" "1/197"]
def UnitDistanceDensity8DBound10149Div2000000 : Prop :=
  unitDistanceSupremeDensity ≤ 10149 / 2000000

theorem unitDistanceDensity8DBound10149Div2000000_proved :
    UnitDistanceDensity8DBound10149Div2000000 :=
  unitDistanceSupremeDensity_le_10149_div_2000000

/-- **Centered-Cube Upper Density Bound `10149 / 2000000 = 0.0050745` in `ℝ⁸`**:
Every Lebesgue-measurable (`NullMeasurableSet · volume`) subset `A ⊆ ℝ⁸` avoiding Euclidean
distance `1` has centered-cube upper density at most `10149 / 2000000`. -/
@[open_question, search_keys "unit-distance-avoiding density R^8" "10149/2000000" "planar hypermetric Fourier constraint 8D"]
def UnitDistanceAvoiding8DMeasurableSetBound10149Div2000000 : Prop :=
  ∀ A : Set Space8, NullMeasurableSet A volume → IsUnitDistanceAvoiding A →
    upperCubeDensity A ≤ 10149 / 2000000

theorem unitDistanceAvoiding8DMeasurableSetBound10149Div2000000_proved :
    UnitDistanceAvoiding8DMeasurableSetBound10149Div2000000 :=
  fun _ hA_meas hA_avoid => upperCubeDensity_le_10149_div_2000000 hA_meas hA_avoid

/-- **Unconditional Measurable Chromatic Number Lower Bound `χ_m(ℝ⁸) ≥ 198`**:
Every Lebesgue-measurable unit-distance-avoiding coloring of eight-dimensional Euclidean space
requires at least `198` colors. -/
@[open_question, search_keys "measurable chromatic number of R^8" "chi_m(R^8) >= 198" "Hadwiger-Nelson 8D"]
def MeasurableChromaticNumber8DAtLeast198 : Prop :=
  198 ≤ measurableChromaticNumber

theorem measurableChromaticNumber8DAtLeast198_proved :
    MeasurableChromaticNumber8DAtLeast198 :=
  measurableChromaticNumber_ge_198

/-! ## Open next questions in the vein -/

/-- **Crossing the 199-Coloring Measurable Density Threshold `m₁(ℝ⁸) < 1 / 198`**:
Does the supreme centered-cube upper density of Lebesgue-measurable unit-distance-avoiding sets in
`ℝ⁸` satisfy `m₁(ℝ⁸) < 1 / 198` (`≈ 0.0050505`), which would establish `χ_m(ℝ⁸) ≥ 199`? -/
@[open_question, search_keys "measurable chromatic number of R^8" "m_1(R^8) < 1/198" "chi_m(R^8) >= 199"]
def UnitDistanceDensity8DStrictlyBelowOneDiv198 : Prop :=
  unitDistanceSupremeDensity < 1 / 198

/-- **Closing the Gap Toward Viazovska's `E₈` Sphere-Packing Lower Bound (`m₁(ℝ⁸) ≤ 1 / 500`)**:
Placing open balls of radius `1 / 2` at the centers of the optimal `E₈` lattice sphere packing
(Viazovska 2017, packing density `Δ₈(E₈) = π⁴ / 384 ≈ 0.25367`) achieves unit-distance-avoiding
density `2⁻⁸ Δ₈(E₈) = π⁴ / 98304 ≈ 0.00099089`. Does `m₁(ℝ⁸) ≤ 1 / 500` (`= 0.002`) hold? -/
@[open_question, search_keys "E_8 sphere packing density R^8" "m_1(R^8) <= 1/500" "measurable independence ratio R^8"]
def UnitDistanceDensity8DAtMostOneDiv500 : Prop :=
  unitDistanceSupremeDensity ≤ 1 / 500

end TruthMines.UnitDistanceDensity8D
