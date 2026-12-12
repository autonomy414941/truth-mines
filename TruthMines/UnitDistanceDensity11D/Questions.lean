import TruthMines.Frontier
import TruthMines.UnitDistanceDensity11D.MainBound

/-!
# Named Questions and Frontier for 11D Unit-Distance-Avoiding Density and Chromatic Number

The bound `2663 / 4000000 < 1 / 1502` settles the earlier `1 / 1501` question and
implies `χ_m(ℝ¹¹) ≥ 1503`. The next strict reciprocal threshold is `1 / 1503`.
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity11D

open MeasureTheory

/-! ## Settled questions -/

/-- The supremum of centered-cube upper densities of Lebesgue-measurable
unit-distance-avoiding sets in `ℝ¹¹` is at most `2663 / 4000000`. -/
@[open_question, search_keys "unit-distance-avoiding sets R^11" "m_1(R^11)" "2663/4000000"]
def UnitDistanceDensity11DBound2663Div4000000 : Prop :=
  unitDistanceSupremeDensity ≤ 2663 / 4000000

theorem unitDistanceDensity11DBound2663Div4000000_proved :
    UnitDistanceDensity11DBound2663Div4000000 :=
  unitDistanceSupremeDensity_le_2663_div_4000000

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

/-- The density threshold for excluding measurable colorings with 1501 colors. -/
@[open_question, search_keys "measurable chromatic number of R^11" "m_1(R^11) < 1/1501" "chi_m(R^11) >= 1502"]
def UnitDistanceDensity11DStrictlyBelowOneDiv1501 : Prop :=
  unitDistanceSupremeDensity < 1 / 1501

theorem unitDistanceDensity11DStrictlyBelowOneDiv1501_proved :
    UnitDistanceDensity11DStrictlyBelowOneDiv1501 :=
  unitDistanceSupremeDensity_lt_one_div_1501

/-- Every measurable proper coloring of the unit-distance graph of `ℝ¹¹`
uses at least 1503 colors. -/
@[open_question, search_keys "measurable chromatic number of R^11" "chi_m(R^11) >= 1503" "Hadwiger-Nelson 11D"]
def MeasurableChromaticNumber11DAtLeast1503 : Prop :=
  1503 ≤ measurableChromaticNumber

theorem measurableChromaticNumber11DAtLeast1503_proved :
    MeasurableChromaticNumber11DAtLeast1503 :=
  measurableChromaticNumber_ge_1503

/-! ## Open questions -/

/-- Is `m₁(ℝ¹¹) < 1 / 1503`? This would exclude measurable colorings with 1503 colors. -/
@[open_question, search_keys "measurable chromatic number of R^11" "m_1(R^11) < 1/1503" "chi_m(R^11) >= 1504"]
def UnitDistanceDensity11DStrictlyBelowOneDiv1503 : Prop :=
  unitDistanceSupremeDensity < 1 / 1503

/-- **Closing the Gap Toward the 11D Sphere-Packing Lower Bound (`m₁(ℝ¹¹) ≤ 1 / 5000`)**:
Placing open balls of radius `1 / 2` at the centers of the 11D binary-code sphere packing `P₁₁ₐ`
(center density `9 / 256`) achieves unit-distance-avoiding density
`2⁻¹¹ Δ₁₁(P₁₁ₐ) = π⁵ / 9461760 ≈ 0.00003234`. Does `m₁(ℝ¹¹) ≤ 1 / 5000` (`= 0.0002`) hold? -/
@[open_question, search_keys "P_11a sphere packing density R^11" "m_1(R^11) <= 1/5000" "measurable independence ratio R^11"]
def UnitDistanceDensity11DAtMostOneDiv5000 : Prop :=
  unitDistanceSupremeDensity ≤ 1 / 5000

end TruthMines.UnitDistanceDensity11D
