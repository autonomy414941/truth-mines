import TruthMines.Frontier
import TruthMines.UnitDistanceDensity11D.MainBound

/-!
# Named Questions and Frontier for 11D Unit-Distance-Avoiding Density and Chromatic Number

Registers the settled unconditional upper bounds `m₁(ℝ¹¹) ≤ 3333 / 5000000` (`= 0.0006666 < 1 / 1500`)
and `upperCubeDensity A ≤ 3333 / 5000000` together with the measurable chromatic lower bound
`1501 ≤ measurableChromaticNumber` (`χ_m(ℝ¹¹) ≥ 1501`), alongside open follow-up questions in
`#frontier` (`m₁(ℝ¹¹) < 1 / 1501` for `χ_m(ℝ¹¹) ≥ 1502`, and `m₁(ℝ¹¹) ≤ 1 / 5000` toward the
11D sphere-packing lower bound `2⁻¹¹ Δ₁₁(P₁₁ₐ) = π⁵ / 9461760 ≈ 0.00003234`).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity11D

open MeasureTheory

/-! ## Settled questions -/

/-- **Unconditional `3333 / 5000000 = 0.0006666` Upper Bound on `m₁(ℝ¹¹)`**:
The supremum `unitDistanceSupremeDensity` of centered-cube upper densities over all
Lebesgue-measurable unit-distance-avoiding subsets of `ℝ¹¹` is at most `3333 / 5000000`
(`< 1 / 1500 = 0.0006666...`). -/
@[open_question, search_keys "unit-distance-avoiding sets R^11 upper density" "m_1(R^11)" "3333/5000000" "1/1500"]
def UnitDistanceDensity11DBound3333Div5000000 : Prop :=
  unitDistanceSupremeDensity ≤ 3333 / 5000000

theorem unitDistanceDensity11DBound3333Div5000000_proved :
    UnitDistanceDensity11DBound3333Div5000000 :=
  unitDistanceSupremeDensity_le_3333_div_5000000

/-- **Centered-Cube Upper Density Bound `3333 / 5000000 = 0.0006666` in `ℝ¹¹`**:
Every Lebesgue-measurable (`NullMeasurableSet · volume`) subset `A ⊆ ℝ¹¹` avoiding Euclidean
distance `1` has centered-cube upper density at most `3333 / 5000000`. -/
@[open_question, search_keys "unit-distance-avoiding density R^11" "3333/5000000" "planar hypermetric Fourier constraint 11D"]
def UnitDistanceAvoiding11DMeasurableSetBound3333Div5000000 : Prop :=
  ∀ A : Set Space11, NullMeasurableSet A volume → IsUnitDistanceAvoiding A →
    upperCubeDensity A ≤ 3333 / 5000000

theorem unitDistanceAvoiding11DMeasurableSetBound3333Div5000000_proved :
    UnitDistanceAvoiding11DMeasurableSetBound3333Div5000000 :=
  fun _ hA_meas hA_avoid => upperCubeDensity_le_3333_div_5000000 hA_meas hA_avoid

/-- **Unconditional Measurable Chromatic Number Lower Bound `χ_m(ℝ¹¹) ≥ 1501`**:
Every Lebesgue-measurable unit-distance-avoiding coloring of eleven-dimensional Euclidean space
requires at least `1501` colors. -/
@[open_question, search_keys "measurable chromatic number of R^11" "chi_m(R^11) >= 1501" "Hadwiger-Nelson 11D"]
def MeasurableChromaticNumber11DAtLeast1501 : Prop :=
  1501 ≤ measurableChromaticNumber

theorem measurableChromaticNumber11DAtLeast1501_proved :
    MeasurableChromaticNumber11DAtLeast1501 :=
  measurableChromaticNumber_ge_1501

/-! ## Open next questions in the vein -/

/-- **Crossing the 1502-Coloring Measurable Density Threshold `m₁(ℝ¹¹) < 1 / 1501`**:
Does the supreme centered-cube upper density of Lebesgue-measurable unit-distance-avoiding sets in
`ℝ¹¹` satisfy `m₁(ℝ¹¹) < 1 / 1501` (`≈ 0.0006662225`), which would establish `χ_m(ℝ¹¹) ≥ 1502`? -/
@[open_question, search_keys "measurable chromatic number of R^11" "m_1(R^11) < 1/1501" "chi_m(R^11) >= 1502"]
def UnitDistanceDensity11DStrictlyBelowOneDiv1501 : Prop :=
  unitDistanceSupremeDensity < 1 / 1501

/-- **Closing the Gap Toward the 11D Sphere-Packing Lower Bound (`m₁(ℝ¹¹) ≤ 1 / 5000`)**:
Placing open balls of radius `1 / 2` at the centers of the 11D binary-code sphere packing `P₁₁ₐ`
(center density `9 / 256`) achieves unit-distance-avoiding density
`2⁻¹¹ Δ₁₁(P₁₁ₐ) = π⁵ / 9461760 ≈ 0.00003234`. Does `m₁(ℝ¹¹) ≤ 1 / 5000` (`= 0.0002`) hold? -/
@[open_question, search_keys "P_11a sphere packing density R^11" "m_1(R^11) <= 1/5000" "measurable independence ratio R^11"]
def UnitDistanceDensity11DAtMostOneDiv5000 : Prop :=
  unitDistanceSupremeDensity ≤ 1 / 5000

end TruthMines.UnitDistanceDensity11D
