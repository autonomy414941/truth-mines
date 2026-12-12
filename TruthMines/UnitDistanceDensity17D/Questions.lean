import TruthMines.Frontier
import TruthMines.UnitDistanceDensity17D.MainBound

/-!
# Named Questions and Frontier for 17D Unit-Distance-Avoiding Density and Chromatic Number

Registers the settled unconditional upper bounds `m₁(ℝ¹⁷) ≤ 2310589 / 200000000000`
(`= 0.000011552945 < 1 / 86558 ≈ 0.0000115529471568`) and
`upperCubeDensity A ≤ 2310589 / 200000000000` together with the measurable chromatic lower bound
`86559 ≤ measurableChromaticNumber` (`χ_m(ℝ¹⁷) ≥ 86559`), alongside open follow-up questions in
`#frontier` (`m₁(ℝ¹⁷) < 1 / 86559` for `χ_m(ℝ¹⁷) ≥ 86560`, and `m₁(ℝ¹⁷) ≤ 1 / 500000` toward the
17D laminated lattice `Λ₁₇` sphere-packing lower bound
`2⁻¹⁷ Δ₁₇(Λ₁₇) = π⁸ / 141145804800 ≈ 6.725222 × 10⁻⁸`).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity17D

open MeasureTheory

/-! ## Settled questions -/

/-- **Unconditional `2310589 / 200000000000 = 0.000011552945` Upper Bound on `m₁(ℝ¹⁷)`**:
The supremum `unitDistanceSupremeDensity` of centered-cube upper densities over all
Lebesgue-measurable unit-distance-avoiding subsets of `ℝ¹⁷` is at most `2310589 / 200000000000`
(`< 1 / 86558 ≈ 0.0000115529471568`). -/
@[open_question, search_keys "unit-distance-avoiding sets R^17 upper density" "m_1(R^17)" "2310589/200000000000" "1/86558"]
def UnitDistanceDensity17DBound2310589Div200000000000 : Prop :=
  unitDistanceSupremeDensity ≤ 2310589 / 200000000000

theorem unitDistanceDensity17DBound2310589Div200000000000_proved :
    UnitDistanceDensity17DBound2310589Div200000000000 :=
  unitDistanceSupremeDensity_le_2310589_div_200000000000

/-- **Centered-Cube Upper Density Bound `2310589 / 200000000000 = 0.000011552945` in `ℝ¹⁷`**:
Every Lebesgue-measurable (`NullMeasurableSet · volume`) subset `A ⊆ ℝ¹⁷` avoiding Euclidean
distance `1` has centered-cube upper density at most `2310589 / 200000000000`. -/
@[open_question, search_keys "unit-distance-avoiding density R^17" "2310589/200000000000" "nine-rung odd spherical ladder 17D"]
def UnitDistanceAvoiding17DMeasurableSetBound2310589Div200000000000 : Prop :=
  ∀ A : Set Space17, NullMeasurableSet A volume → IsUnitDistanceAvoiding A →
    upperCubeDensity A ≤ 2310589 / 200000000000

theorem unitDistanceAvoiding17DMeasurableSetBound2310589Div200000000000_proved :
    UnitDistanceAvoiding17DMeasurableSetBound2310589Div200000000000 :=
  fun _ hA_meas hA_avoid => upperCubeDensity_le_2310589_div_200000000000 hA_meas hA_avoid

/-- **Unconditional Measurable Chromatic Number Lower Bound `χ_m(ℝ¹⁷) ≥ 86559`**:
Every Lebesgue-measurable unit-distance-avoiding coloring of seventeen-dimensional Euclidean space
requires at least `86559` colors. -/
@[open_question, search_keys "measurable chromatic number of R^17" "chi_m(R^17) >= 86559" "Hadwiger-Nelson 17D"]
def MeasurableChromaticNumber17DAtLeast86559 : Prop :=
  86559 ≤ measurableChromaticNumber

theorem measurableChromaticNumber17DAtLeast86559_proved :
    MeasurableChromaticNumber17DAtLeast86559 :=
  measurableChromaticNumber_ge_86559

/-! ## Open next questions in the vein -/

/-- **Crossing the 86560-Coloring Measurable Density Threshold `m₁(ℝ¹⁷) < 1 / 86559`**:
Does the supreme centered-cube upper density of Lebesgue-measurable unit-distance-avoiding sets in
`ℝ¹⁷` satisfy `m₁(ℝ¹⁷) < 1 / 86559` (`≈ 0.0000115528137`), which would establish `χ_m(ℝ¹⁷) ≥ 86560`? -/
@[open_question, search_keys "measurable chromatic number of R^17" "m_1(R^17) < 1/86559" "chi_m(R^17) >= 86560"]
def UnitDistanceDensity17DStrictlyBelowOneDiv86559 : Prop :=
  unitDistanceSupremeDensity < 1 / 86559

/-- **Closing the Gap Toward the Laminated Lattice `Λ₁₇` Sphere-Packing Lower Bound (`m₁(ℝ¹⁷) ≤ 1 / 500000`)**:
Placing open balls of radius `1 / 2` at the centers of the 17D laminated lattice sphere packing
`Λ₁₇` (center density `δ(Λ₁₇) = 1 / 16`, packing density `Δ₁₇(Λ₁₇) = 32 π⁸ / 34459425 ≈ 0.008814925`)
achieves unit-distance-avoiding density
`2⁻¹⁷ Δ₁₇(Λ₁₇) = π⁸ / 141145804800 ≈ 6.725222 × 10⁻⁸`. Does `m₁(ℝ¹⁷) ≤ 1 / 500000` (`= 2 × 10⁻⁶`) hold? -/
@[open_question, search_keys "laminated lattice Lambda_17 sphere packing density R^17" "m_1(R^17) <= 1/500000" "measurable independence ratio R^17"]
def UnitDistanceDensity17DAtMostOneDiv500000 : Prop :=
  unitDistanceSupremeDensity ≤ 1 / 500000

end TruthMines.UnitDistanceDensity17D
