import TruthMines.Frontier
import TruthMines.UnitDistanceDensity7D.MainBound

/-!
# Named Questions and Frontier for 7D Unit-Distance-Avoiding Density and Chromatic Number

The density bound `1143 / 125000` improves on `1833 / 200000`. The strict
threshold `1 / 110` needed for the next coloring bound remains open.
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity7D

open MeasureTheory

/-! ## Settled questions -/

/-- The supremum of centered-cube upper densities of Lebesgue-measurable
unit-distance-avoiding sets in `ℝ⁷` is at most `1143 / 125000`. -/
@[open_question, search_keys "unit-distance-avoiding sets R^7" "m_1(R^7)" "1143/125000"]
def UnitDistanceDensity7DBound1143Div125000 : Prop :=
  unitDistanceSupremeDensity ≤ 1143 / 125000

theorem unitDistanceDensity7DBound1143Div125000_proved :
    UnitDistanceDensity7DBound1143Div125000 :=
  unitDistanceSupremeDensity_le_1143_div_125000

/-- **Unconditional `1833 / 200000 = 0.009165` Upper Bound on `m₁(ℝ⁷)`**:
The supremum `unitDistanceSupremeDensity` of centered-cube upper densities over all
Lebesgue-measurable unit-distance-avoiding subsets of `ℝ⁷` is at most `1833 / 200000`
(`< 917 / 100000 = 0.009170`). -/
@[open_question, search_keys "unit-distance-avoiding sets R^7 upper density" "m_1(R^7)" "1833/200000" "917/100000"]
def UnitDistanceDensity7DBound1833Div200000 : Prop :=
  unitDistanceSupremeDensity ≤ 1833 / 200000

theorem unitDistanceDensity7DBound1833Div200000_proved :
    UnitDistanceDensity7DBound1833Div200000 :=
  unitDistanceSupremeDensity_le_1833_div_200000

/-- **Centered-Cube Upper Density Bound `917 / 100000 = 0.009170` in `ℝ⁷`**:
Every Lebesgue-measurable (`NullMeasurableSet · volume`) subset `A ⊆ ℝ⁷` avoiding Euclidean
distance `1` has centered-cube upper density at most `917 / 100000`. -/
@[open_question, search_keys "unit-distance-avoiding density R^7" "917/100000" "planar hypermetric Fourier constraint"]
def UnitDistanceAvoiding7DMeasurableSetBound917Div100000 : Prop :=
  ∀ A : Set Space7, NullMeasurableSet A volume → IsUnitDistanceAvoiding A →
    upperCubeDensity A ≤ 917 / 100000

theorem unitDistanceAvoiding7DMeasurableSetBound917Div100000_proved :
    UnitDistanceAvoiding7DMeasurableSetBound917Div100000 :=
  fun _ hA_meas hA_avoid => upperCubeDensity_le_917_div_100000 hA_meas hA_avoid

/-- **Unconditional Measurable Chromatic Number Lower Bound `χ_m(ℝ⁷) ≥ 110`**:
Every Lebesgue-measurable unit-distance-avoiding coloring of seven-dimensional Euclidean space
requires at least `110` colors. -/
@[open_question, search_keys "measurable chromatic number of R^7" "chi_m(R^7) >= 110" "Hadwiger-Nelson 7D"]
def MeasurableChromaticNumber7DAtLeast110 : Prop :=
  110 ≤ measurableChromaticNumber

theorem measurableChromaticNumber7DAtLeast110_proved :
    MeasurableChromaticNumber7DAtLeast110 :=
  measurableChromaticNumber_ge_110

/-! ## Open next questions in the vein -/

/-- **Crossing the 111-Coloring Measurable Density Threshold `m₁(ℝ⁷) < 1 / 110`**:
Does the supreme centered-cube upper density of Lebesgue-measurable unit-distance-avoiding sets in
`ℝ⁷` satisfy `m₁(ℝ⁷) < 1 / 110` (`≈ 0.0090909`), which would establish `χ_m(ℝ⁷) ≥ 111`? -/
@[open_question, search_keys "measurable chromatic number of R^7" "m_1(R^7) < 1/110" "chi_m(R^7) >= 111"]
def UnitDistanceDensity7DStrictlyBelowOneDiv110 : Prop :=
  unitDistanceSupremeDensity < 1 / 110

/-- **Closing the Gap Toward the `E₇` Half-Radius Ball-Packing Lower Bound (`m₁(ℝ⁷) ≤ 1 / 200`)**:
Placing open balls of radius `1 / 2` at the points of the scaled `E₇` root lattice `2 E₇ / √2`
achieves unit-distance-avoiding density `2⁻⁷ Δ₇(E₇) = π³ / 13440 ≈ 0.0023070`. Does
`m₁(ℝ⁷) ≤ 1 / 200` (`= 0.005`) hold? -/
@[open_question, search_keys "E_7 lattice ball packing density R^7" "m_1(R^7) <= 1/200" "measurable independence ratio R^7"]
def UnitDistanceDensity7DAtMostOneDiv200 : Prop :=
  unitDistanceSupremeDensity ≤ 1 / 200

end TruthMines.UnitDistanceDensity7D
