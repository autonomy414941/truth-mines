import TruthMines.Frontier
import TruthMines.UnitDistanceDensity14D.MainBound

/-!
# Named Questions and Frontier for 14D Unit-Distance-Avoiding Density and Chromatic Number

Registers the settled unconditional upper bounds `m₁(ℝ¹⁴) ≤ 19 / 250000` (`= 0.000076 < 1 / 13157`)
and `upperCubeDensity A ≤ 19 / 250000` together with the measurable chromatic lower bound
`13158 ≤ measurableChromaticNumber` (`χ_m(ℝ¹⁴) ≥ 13158`), alongside open follow-up questions in
`#frontier` (`m₁(ℝ¹⁴) < 1 / 13158` for `χ_m(ℝ¹⁴) ≥ 13159`, and `m₁(ℝ¹⁴) ≤ 1 / 100000` toward the
laminated lattice `Λ₁₄` sphere-packing lower bound `2⁻¹⁴ Δ₁₄(Λ₁₄) = π⁷ / (1321205760 √3) ≈ 0.0000013198`).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity14D

open MeasureTheory

/-! ## Settled questions -/

/-- **Unconditional `19 / 250000 = 0.000076` Upper Bound on `m₁(ℝ¹⁴)`**:
The supremum `unitDistanceSupremeDensity` of centered-cube upper densities over all
Lebesgue-measurable unit-distance-avoiding subsets of `ℝ¹⁴` is at most `19 / 250000`
(`< 1 / 13157 ≈ 0.000076005`). -/
@[open_question, search_keys "unit-distance-avoiding sets R^14 upper density" "m_1(R^14)" "19/250000" "1/13157"]
def UnitDistanceDensity14DBound19Div250000 : Prop :=
  unitDistanceSupremeDensity ≤ 19 / 250000

theorem unitDistanceDensity14DBound19Div250000_proved :
    UnitDistanceDensity14DBound19Div250000 :=
  unitDistanceSupremeDensity_le_19_div_250000

/-- **Centered-Cube Upper Density Bound `19 / 250000 = 0.000076` in `ℝ¹⁴`**:
Every Lebesgue-measurable (`NullMeasurableSet · volume`) subset `A ⊆ ℝ¹⁴` avoiding Euclidean
distance `1` has centered-cube upper density at most `19 / 250000`. -/
@[open_question, search_keys "unit-distance-avoiding density R^14" "19/250000" "six-rung Bessel ladder hypermetric 14D"]
def UnitDistanceAvoiding14DMeasurableSetBound19Div250000 : Prop :=
  ∀ A : Set Space14, NullMeasurableSet A volume → IsUnitDistanceAvoiding A →
    upperCubeDensity A ≤ 19 / 250000

theorem unitDistanceAvoiding14DMeasurableSetBound19Div250000_proved :
    UnitDistanceAvoiding14DMeasurableSetBound19Div250000 :=
  fun _ hA_meas hA_avoid => upperCubeDensity_le_19_div_250000 hA_meas hA_avoid

/-- **Unconditional Measurable Chromatic Number Lower Bound `χ_m(ℝ¹⁴) ≥ 13158`**:
Every Lebesgue-measurable unit-distance-avoiding coloring of fourteen-dimensional Euclidean space
requires at least `13158` colors. -/
@[open_question, search_keys "measurable chromatic number of R^14" "chi_m(R^14) >= 13158" "Hadwiger-Nelson 14D"]
def MeasurableChromaticNumber14DAtLeast13158 : Prop :=
  13158 ≤ measurableChromaticNumber

theorem measurableChromaticNumber14DAtLeast13158_proved :
    MeasurableChromaticNumber14DAtLeast13158 :=
  measurableChromaticNumber_ge_13158

/-! ## Open next questions in the vein -/

/-- **Crossing the 13159-Coloring Measurable Density Threshold `m₁(ℝ¹⁴) < 1 / 13158`**:
Does the supreme centered-cube upper density of Lebesgue-measurable unit-distance-avoiding sets in
`ℝ¹⁴` satisfy `m₁(ℝ¹⁴) < 1 / 13158` (`≈ 0.0000759994`), which would establish `χ_m(ℝ¹⁴) ≥ 13159`? -/
@[open_question, search_keys "measurable chromatic number of R^14" "m_1(R^14) < 1/13158" "chi_m(R^14) >= 13159"]
def UnitDistanceDensity14DStrictlyBelowOneDiv13158 : Prop :=
  unitDistanceSupremeDensity < 1 / 13158

/-- **Closing the Gap Toward the Laminated Lattice `Λ₁₄` Sphere-Packing Lower Bound (`m₁(ℝ¹⁴) ≤ 1 / 100000`)**:
Placing open balls of radius `1 / 2` at the centers of the 14D laminated lattice sphere packing
`Λ₁₄` (`Δ₁₄(Λ₁₄) = π⁷ / (80640 √3) ≈ 0.0216241`) achieves unit-distance-avoiding density
`2⁻¹⁴ Δ₁₄(Λ₁₄) = π⁷ / (1321205760 √3) ≈ 0.0000013198`. Does `m₁(ℝ¹⁴) ≤ 1 / 100000` (`= 0.00001`) hold? -/
@[open_question, search_keys "laminated lattice Lambda_14 sphere packing density R^14" "m_1(R^14) <= 1/100000" "measurable independence ratio R^14"]
def UnitDistanceDensity14DAtMostOneDiv100000 : Prop :=
  unitDistanceSupremeDensity ≤ 1 / 100000

end TruthMines.UnitDistanceDensity14D
