import TruthMines.Frontier
import TruthMines.UnitDistanceDensity23D.MainBound

/-!
# Named Questions and Frontier for 23D Unit-Distance-Avoiding Density and Chromatic Number

Registers the settled unconditional upper bounds `m₁(ℝ²³) ≤ 17 / 100000000`
(`= 0.00000017 < 1 / 5882352`) and `upperCubeDensity A ≤ 17 / 100000000` together with the
measurable chromatic lower bound `5882353 ≤ measurableChromaticNumber` (`χ_m(ℝ²³) ≥ 5882353`),
alongside open follow-up questions in `#frontier` (`m₁(ℝ²³) < 1 / 5882353` for `χ_m(ℝ²³) ≥ 5882354`,
and `m₁(ℝ²³) ≤ 1 / 100000000` toward the laminated lattice `Λ₂₃` sphere-packing lower bound
`2⁻²³ Δ₂₃(Λ₂₃) = π¹¹ / 1295295050649600 ≈ 2.2713282 × 10⁻¹⁰`).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity23D

open MeasureTheory

/-! ## Settled questions -/

/-- **Unconditional `17 / 100000000 = 0.00000017` Upper Bound on `m₁(ℝ²³)`**:
The supremum `unitDistanceSupremeDensity` of centered-cube upper densities over all
Lebesgue-measurable unit-distance-avoiding subsets of `ℝ²³` is at most `17 / 100000000`
(`< 1 / 5882352 ≈ 1.70000027 × 10⁻⁷`). -/
@[open_question, search_keys "unit-distance-avoiding sets R^23 upper density" "m_1(R^23)" "17/100000000" "1/5882352"]
def UnitDistanceDensity23DBound17Div100000000 : Prop :=
  unitDistanceSupremeDensity ≤ 17 / 100000000

theorem unitDistanceDensity23DBound17Div100000000_proved :
    UnitDistanceDensity23DBound17Div100000000 :=
  unitDistanceSupremeDensity_le_17_div_100000000

/-- **Centered-Cube Upper Density Bound `17 / 100000000 = 0.00000017` in `ℝ²³`**:
Every Lebesgue-measurable (`NullMeasurableSet · volume`) subset `A ⊆ ℝ²³` avoiding Euclidean
distance `1` has centered-cube upper density at most `17 / 100000000`. -/
@[open_question, search_keys "unit-distance-avoiding density R^23" "17/100000000" "eleven-rung odd spherical ladder hypermetric 23D"]
def UnitDistanceAvoiding23DMeasurableSetBound17Div100000000 : Prop :=
  ∀ A : Set Space23, NullMeasurableSet A volume → IsUnitDistanceAvoiding A →
    upperCubeDensity A ≤ 17 / 100000000

theorem unitDistanceAvoiding23DMeasurableSetBound17Div100000000_proved :
    UnitDistanceAvoiding23DMeasurableSetBound17Div100000000 :=
  fun _ hA_meas hA_avoid => upperCubeDensity_le_17_div_100000000 hA_meas hA_avoid

/-- **Unconditional Measurable Chromatic Number Lower Bound `χ_m(ℝ²³) ≥ 5882353`**:
Every Lebesgue-measurable unit-distance-avoiding coloring of twenty-three-dimensional Euclidean
space requires at least `5882353` colors. -/
@[open_question, search_keys "measurable chromatic number of R^23" "chi_m(R^23) >= 5882353" "Hadwiger-Nelson 23D"]
def MeasurableChromaticNumber23DAtLeast5882353 : Prop :=
  5882353 ≤ measurableChromaticNumber

theorem measurableChromaticNumber23DAtLeast5882353_proved :
    MeasurableChromaticNumber23DAtLeast5882353 :=
  measurableChromaticNumber_ge_5882353

/-! ## Open next questions in the vein -/

/-- **Crossing the 5882354-Coloring Measurable Density Threshold `m₁(ℝ²³) < 1 / 5882353`**:
Does the supreme centered-cube upper density of Lebesgue-measurable unit-distance-avoiding sets in
`ℝ²³` satisfy `m₁(ℝ²³) < 1 / 5882353` (`≈ 1.699999983 × 10⁻⁷`), which would establish
`χ_m(ℝ²³) ≥ 5882354`? -/
@[open_question, search_keys "measurable chromatic number of R^23" "m_1(R^23) < 1/5882353" "chi_m(R^23) >= 5882354"]
def UnitDistanceDensity23DStrictlyBelowOneDiv5882353 : Prop :=
  unitDistanceSupremeDensity < 1 / 5882353

/-- **Closing the Gap Toward the Laminated Lattice `Λ₂₃` Sphere-Packing Lower Bound (`m₁(ℝ²³) ≤ 1 / 100000000`)**:
Placing open balls of radius `1 / 2` at the centers of the 23D laminated lattice sphere packing
`Λ₂₃` (`Δ₂₃(Λ₂₃) = 2048 π¹¹ / 316234143225 ≈ 0.00190533`) achieves unit-distance-avoiding density
`2⁻²³ Δ₂₃(Λ₂₃) = π¹¹ / 1295295050649600 ≈ 2.2713282 × 10⁻¹⁰` (and Chen–Hu–Li–Wang–Wu's 2025
2-coset antipode non-lattice packing achieves `2⁻²³ Δ₂₃ ≈ 2.2735531 × 10⁻¹⁰`). Does
`m₁(ℝ²³) ≤ 1 / 100000000` (`= 10⁻⁸`) hold? -/
@[open_question, search_keys "laminated lattice Lambda_23 sphere packing density R^23" "m_1(R^23) <= 1/100000000" "measurable independence ratio R^23"]
def UnitDistanceDensity23DAtMostOneDiv100000000 : Prop :=
  unitDistanceSupremeDensity ≤ 1 / 100000000

end TruthMines.UnitDistanceDensity23D
