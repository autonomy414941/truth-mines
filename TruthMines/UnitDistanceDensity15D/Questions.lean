import TruthMines.Frontier
import TruthMines.UnitDistanceDensity15D.MainBound

/-!
# Named Questions and Frontier for 15D Unit-Distance-Avoiding Density and Chromatic Number

Registers the settled unconditional upper bounds `m₁(ℝ¹⁵) ≤ 2023 / 50000000`
(`= 0.00004046 < 1 / 24715`) and `upperCubeDensity A ≤ 2023 / 50000000` together with the
measurable chromatic lower bound `24716 ≤ measurableChromaticNumber` (`χ_m(ℝ¹⁵) ≥ 24716`),
alongside open follow-up questions in `#frontier` (`m₁(ℝ¹⁵) < 1 / 24716` for `χ_m(ℝ¹⁵) ≥ 24717`,
and `m₁(ℝ¹⁵) ≤ 1 / 100000` toward the laminated lattice `Λ₁₅` sphere-packing lower bound
`2⁻¹⁵ Δ₁₅(Λ₁₅) = √2 π⁷ / 8302694400 ≈ 5.14452 × 10⁻⁷`).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity15D

open MeasureTheory

/-! ## Settled questions -/

/-- **Unconditional `2023 / 50000000 = 0.00004046` Upper Bound on `m₁(ℝ¹⁵)`**:
The supremum `unitDistanceSupremeDensity` of centered-cube upper densities over all
Lebesgue-measurable unit-distance-avoiding subsets of `ℝ¹⁵` is at most `2023 / 50000000`
(`< 1 / 24715 ≈ 0.000040461258`). -/
@[open_question, search_keys "unit-distance-avoiding sets R^15 upper density" "m_1(R^15)" "2023/50000000" "1/24715"]
def UnitDistanceDensity15DBound2023Div50000000 : Prop :=
  unitDistanceSupremeDensity ≤ 2023 / 50000000

theorem unitDistanceDensity15DBound2023Div50000000_proved :
    UnitDistanceDensity15DBound2023Div50000000 :=
  unitDistanceSupremeDensity_le_2023_div_50000000

/-- **Centered-Cube Upper Density Bound `2023 / 50000000 = 0.00004046` in `ℝ¹⁵`**:
Every Lebesgue-measurable (`NullMeasurableSet · volume`) subset `A ⊆ ℝ¹⁵` avoiding Euclidean
distance `1` has centered-cube upper density at most `2023 / 50000000`. -/
@[open_question, search_keys "unit-distance-avoiding density R^15" "2023/50000000" "six-rung odd spherical ladder hypermetric 15D"]
def UnitDistanceAvoiding15DMeasurableSetBound2023Div50000000 : Prop :=
  ∀ A : Set Space15, NullMeasurableSet A volume → IsUnitDistanceAvoiding A →
    upperCubeDensity A ≤ 2023 / 50000000

theorem unitDistanceAvoiding15DMeasurableSetBound2023Div50000000_proved :
    UnitDistanceAvoiding15DMeasurableSetBound2023Div50000000 :=
  fun _ hA_meas hA_avoid => upperCubeDensity_le_2023_div_50000000 hA_meas hA_avoid

/-- **Unconditional Measurable Chromatic Number Lower Bound `χ_m(ℝ¹⁵) ≥ 24716`**:
Every Lebesgue-measurable unit-distance-avoiding coloring of fifteen-dimensional Euclidean space
requires at least `24716` colors. -/
@[open_question, search_keys "measurable chromatic number of R^15" "chi_m(R^15) >= 24716" "Hadwiger-Nelson 15D"]
def MeasurableChromaticNumber15DAtLeast24716 : Prop :=
  24716 ≤ measurableChromaticNumber

theorem measurableChromaticNumber15DAtLeast24716_proved :
    MeasurableChromaticNumber15DAtLeast24716 :=
  measurableChromaticNumber_ge_24716

/-! ## Open next questions in the vein -/

/-- **Crossing the 24717-Coloring Measurable Density Threshold `m₁(ℝ¹⁵) < 1 / 24716`**:
Does the supreme centered-cube upper density of Lebesgue-measurable unit-distance-avoiding sets in
`ℝ¹⁵` satisfy `m₁(ℝ¹⁵) < 1 / 24716` (`≈ 0.00004045962`), which would establish `χ_m(ℝ¹⁵) ≥ 24717`? -/
@[open_question, search_keys "measurable chromatic number of R^15" "m_1(R^15) < 1/24716" "chi_m(R^15) >= 24717"]
def UnitDistanceDensity15DStrictlyBelowOneDiv24716 : Prop :=
  unitDistanceSupremeDensity < 1 / 24716

/-- **Closing the Gap Toward the Laminated Lattice `Λ₁₅` Sphere-Packing Lower Bound (`m₁(ℝ¹⁵) ≤ 1 / 100000`)**:
Placing open balls of radius `1 / 2` at the centers of the 15D laminated lattice sphere packing
`Λ₁₅` (`Δ₁₅(Λ₁₅) = 8 √2 π⁷ / 2027025 ≈ 0.0168576`) achieves unit-distance-avoiding density
`2⁻¹⁵ Δ₁₅(Λ₁₅) = √2 π⁷ / 8302694400 ≈ 5.14452 × 10⁻⁷`. Does `m₁(ℝ¹⁵) ≤ 1 / 100000` (`= 0.00001`) hold? -/
@[open_question, search_keys "laminated lattice Lambda_15 sphere packing density R^15" "m_1(R^15) <= 1/100000" "measurable independence ratio R^15"]
def UnitDistanceDensity15DAtMostOneDiv100000 : Prop :=
  unitDistanceSupremeDensity ≤ 1 / 100000

end TruthMines.UnitDistanceDensity15D
