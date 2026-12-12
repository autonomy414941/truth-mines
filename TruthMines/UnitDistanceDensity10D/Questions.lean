import TruthMines.Frontier
import TruthMines.UnitDistanceDensity10D.MainBound

/-!
# Named Questions and Frontier for 10D Unit-Distance-Avoiding Density and Chromatic Number

Registers the settled unconditional upper bounds `m₁(ℝ¹⁰) ≤ 527 / 400000` (`= 0.0013175 < 1 / 759`)
and `upperCubeDensity A ≤ 527 / 400000` together with the measurable chromatic lower bound
`760 ≤ measurableChromaticNumber` (`χ_m(ℝ¹⁰) ≥ 760`), alongside open follow-up questions in
`#frontier` (`m₁(ℝ¹⁰) < 1 / 760` for `χ_m(ℝ¹⁰) ≥ 761`, and `m₁(ℝ¹⁰) ≤ 1 / 5000` toward M. R. Best's
10D non-lattice binary-code sphere-packing lower bound `2⁻¹⁰ Δ₁₀(P_{10c}) = π⁵ / 3145728 ≈ 0.00009728`).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity10D

open MeasureTheory

/-! ## Settled questions -/

/-- **Unconditional `527 / 400000 = 0.0013175` Upper Bound on `m₁(ℝ¹⁰)`**:
The supremum `unitDistanceSupremeDensity` of centered-cube upper densities over all
Lebesgue-measurable unit-distance-avoiding subsets of `ℝ¹⁰` is at most `527 / 400000`
(`< 1 / 759 ≈ 0.001317523`). -/
@[open_question, search_keys "unit-distance-avoiding sets R^10 upper density" "m_1(R^10)" "527/400000" "1/759"]
def UnitDistanceDensity10DBound527Div400000 : Prop :=
  unitDistanceSupremeDensity ≤ 527 / 400000

theorem unitDistanceDensity10DBound527Div400000_proved :
    UnitDistanceDensity10DBound527Div400000 :=
  unitDistanceSupremeDensity_le_527_div_400000

/-- **Centered-Cube Upper Density Bound `527 / 400000 = 0.0013175` in `ℝ¹⁰`**:
Every Lebesgue-measurable (`NullMeasurableSet · volume`) subset `A ⊆ ℝ¹⁰` avoiding Euclidean
distance `1` has centered-cube upper density at most `527 / 400000`. -/
@[open_question, search_keys "unit-distance-avoiding density R^10" "527/400000" "four-rung Bessel ladder hypermetric 10D"]
def UnitDistanceAvoiding10DMeasurableSetBound527Div400000 : Prop :=
  ∀ A : Set Space10, NullMeasurableSet A volume → IsUnitDistanceAvoiding A →
    upperCubeDensity A ≤ 527 / 400000

theorem unitDistanceAvoiding10DMeasurableSetBound527Div400000_proved :
    UnitDistanceAvoiding10DMeasurableSetBound527Div400000 :=
  fun _ hA_meas hA_avoid => upperCubeDensity_le_527_div_400000 hA_meas hA_avoid

/-- **Unconditional Measurable Chromatic Number Lower Bound `χ_m(ℝ¹⁰) ≥ 760`**:
Every Lebesgue-measurable unit-distance-avoiding coloring of ten-dimensional Euclidean space
requires at least `760` colors. -/
@[open_question, search_keys "measurable chromatic number of R^10" "chi_m(R^10) >= 760" "Hadwiger-Nelson 10D"]
def MeasurableChromaticNumber10DAtLeast760 : Prop :=
  760 ≤ measurableChromaticNumber

theorem measurableChromaticNumber10DAtLeast760_proved :
    MeasurableChromaticNumber10DAtLeast760 :=
  measurableChromaticNumber_ge_760

/-! ## Open next questions in the vein -/

/-- **Crossing the 761-Coloring Measurable Density Threshold `m₁(ℝ¹⁰) < 1 / 760`**:
Does the supreme centered-cube upper density of Lebesgue-measurable unit-distance-avoiding sets in
`ℝ¹⁰` satisfy `m₁(ℝ¹⁰) < 1 / 760` (`≈ 0.001315789`), which would establish `χ_m(ℝ¹⁰) ≥ 761`? -/
@[open_question, search_keys "measurable chromatic number of R^10" "m_1(R^10) < 1/760" "chi_m(R^10) >= 761"]
def UnitDistanceDensity10DStrictlyBelowOneDiv760 : Prop :=
  unitDistanceSupremeDensity < 1 / 760

/-- **Closing the Gap Toward Best's `P_{10c}` Sphere-Packing Lower Bound (`m₁(ℝ¹⁰) ≤ 1 / 5000`)**:
Placing open balls of radius `1 / 2` at the centers of M. R. Best's 1980 non-lattice binary-code
10D sphere packing `P_{10c}` (center density `5 / 128`, packing density `Δ₁₀(P_{10c}) = π⁵ / 3072 ≈ 0.099615`)
achieves unit-distance-avoiding density `2⁻¹⁰ Δ₁₀(P_{10c}) = π⁵ / 3145728 ≈ 0.00009728`. Does
`m₁(ℝ¹⁰) ≤ 1 / 5000` (`= 0.0002`) hold? -/
@[open_question, search_keys "Best P_10c sphere packing density R^10" "m_1(R^10) <= 1/5000" "measurable independence ratio R^10"]
def UnitDistanceDensity10DAtMostOneDiv5000 : Prop :=
  unitDistanceSupremeDensity ≤ 1 / 5000

end TruthMines.UnitDistanceDensity10D
