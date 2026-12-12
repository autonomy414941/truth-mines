import TruthMines.Frontier
import TruthMines.UnitDistanceDensity20D.MainBound

/-!
# Named Questions and Frontier for 20D Unit-Distance-Avoiding Density and Chromatic Number

Registers the settled unconditional upper bounds `m₁(ℝ²⁰) ≤ 1433 / 1000000000` (`= 0.000001433 < 1 / 697836`)
and `upperCubeDensity A ≤ 1433 / 1000000000` together with the measurable chromatic lower bound
`697837 ≤ measurableChromaticNumber` (`χ_m(ℝ²⁰) ≥ 697837`), alongside open follow-up questions in
`#frontier` (`m₁(ℝ²⁰) < 1 / 697837` for `χ_m(ℝ²⁰) ≥ 697838`, and `m₁(ℝ²⁰) ≤ 1 / 2000000` toward the
20D laminated lattice `Λ₂₀` sphere-packing lower bound).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity20D

open MeasureTheory

/-! ## Settled questions -/

/-- **Unconditional `1433 / 1000000000 = 0.000001433` Upper Bound on `m₁(ℝ²⁰)`**:
The supremum `unitDistanceSupremeDensity` of centered-cube upper densities over all
Lebesgue-measurable unit-distance-avoiding subsets of `ℝ²⁰` is at most `1433 / 1000000000`
(`< 1 / 697836 ≈ 0.00000143300145`). -/
@[open_question, search_keys "unit-distance-avoiding sets R^20 upper density" "m_1(R^20)" "1433/1000000000" "1/697836"]
def UnitDistanceDensity20DBound1433Div1000000000 : Prop :=
  unitDistanceSupremeDensity ≤ 1433 / 1000000000

theorem unitDistanceDensity20DBound1433Div1000000000_proved :
    UnitDistanceDensity20DBound1433Div1000000000 :=
  unitDistanceSupremeDensity_le_1433_div_1000000000

/-- **Centered-Cube Upper Density Bound `1433 / 1000000000 = 0.000001433` in `ℝ²⁰`**:
Every Lebesgue-measurable (`NullMeasurableSet · volume`) subset `A ⊆ ℝ²⁰` avoiding Euclidean
distance `1` has centered-cube upper density at most `1433 / 1000000000`. -/
@[open_question, search_keys "unit-distance-avoiding density R^20" "1433/1000000000" "nine-rung Bessel ladder hypermetric 20D"]
def UnitDistanceAvoiding20DMeasurableSetBound1433Div1000000000 : Prop :=
  ∀ A : Set Space20, NullMeasurableSet A volume → IsUnitDistanceAvoiding A →
    upperCubeDensity A ≤ 1433 / 1000000000

theorem unitDistanceAvoiding20DMeasurableSetBound1433Div1000000000_proved :
    UnitDistanceAvoiding20DMeasurableSetBound1433Div1000000000 :=
  fun _ hA_meas hA_avoid => upperCubeDensity_le_1433_div_1000000000 hA_meas hA_avoid

/-- **Unconditional Measurable Chromatic Number Lower Bound `χ_m(ℝ²⁰) ≥ 697837`**:
Every Lebesgue-measurable unit-distance-avoiding coloring of twenty-dimensional Euclidean space
requires at least `697837` colors. -/
@[open_question, search_keys "measurable chromatic number of R^20" "chi_m(R^20) >= 697837" "Hadwiger-Nelson 20D"]
def MeasurableChromaticNumber20DAtLeast697837 : Prop :=
  697837 ≤ measurableChromaticNumber

theorem measurableChromaticNumber20DAtLeast697837_proved :
    MeasurableChromaticNumber20DAtLeast697837 :=
  measurableChromaticNumber_ge_697837

/-! ## Open next questions in the vein -/

/-- **Crossing the 697838-Coloring Measurable Density Threshold `m₁(ℝ²⁰) < 1 / 697837`**:
Does the supreme centered-cube upper density of Lebesgue-measurable unit-distance-avoiding sets in
`ℝ²⁰` satisfy `m₁(ℝ²⁰) < 1 / 697837`, which would establish `χ_m(ℝ²⁰) ≥ 697838`? -/
@[open_question, search_keys "measurable chromatic number of R^20" "m_1(R^20) < 1/697837" "chi_m(R^20) >= 697838"]
def UnitDistanceDensity20DStrictlyBelowOneDiv697837 : Prop :=
  unitDistanceSupremeDensity < 1 / 697837

/-- **Closing the Gap Toward the Laminated Lattice `Λ₂₀` Sphere-Packing Lower Bound (`m₁(ℝ²⁰) ≤ 1 / 2000000`)**:
Placing open balls of radius `1 / 2` at the centers of the 20D Conway-Sloane laminated lattice sphere
packing `Λ₂₀` achieves a positive lower bound on `m₁(ℝ²⁰)`. Does `m₁(ℝ²⁰) ≤ 1 / 2000000` hold? -/
@[open_question, search_keys "laminated lattice Lambda_20 sphere packing density R^20" "m_1(R^20) <= 1/2000000" "measurable independence ratio R^20"]
def UnitDistanceDensity20DAtMostOneDiv2000000 : Prop :=
  unitDistanceSupremeDensity ≤ 1 / 2000000

end TruthMines.UnitDistanceDensity20D
