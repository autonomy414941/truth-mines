import TruthMines.Frontier
import TruthMines.UnitDistanceDensity25D.MainBound

/-!
# Named Questions and Frontier for 25D Unit-Distance-Avoiding Density and Chromatic Number

Registers the settled unconditional upper bounds `m₁(ℝ²⁵) ≤ 99 / 2000000000`
(`= 4.95 × 10⁻⁸ < 1 / 20202020`) and `upperCubeDensity A ≤ 99 / 2000000000` together with the
measurable chromatic lower bound `20202021 ≤ measurableChromaticNumber` (`χ_m(ℝ²⁵) ≥ 20202021`,
strictly improving the 24D hyperplane-slicing bounds of Davies, `arXiv:2610.12301`, Table 1,
`9.5102091 × 10⁻⁸` / `χ_m ≥ 10,515,016`, by `+9,687,005` colors and
`TruthMines.UnitDistanceDensity24D`, `23 / 250000000 = 9.2 × 10⁻⁸` / `χ_m ≥ 10,869,566`, by
`+9,332,455` colors), alongside open follow-up questions in `#frontier`
(`m₁(ℝ²⁵) < 1 / 20202021` for `χ_m(ℝ²⁵) ≥ 20202022`, and `m₁(ℝ²⁵) ≤ 1 / 1000000000` toward the
laminated lattice `Λ₂₅` sphere-packing lower bound
`2⁻²⁵ Δ₂₅(Λ₂₅) = √2 π¹² / (2¹³ · 7905853580625) ≈ 2.0182491 × 10⁻¹¹`).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity25D

open MeasureTheory

/-! ## Settled questions -/

/-- **Unconditional `99 / 2000000000 = 4.95 × 10⁻⁸` Upper Bound on `m₁(ℝ²⁵)`**:
The supremum `unitDistanceSupremeDensity` of centered-cube upper densities over all
Lebesgue-measurable unit-distance-avoiding subsets of `ℝ²⁵` is at most `99 / 2000000000`
(`< 1 / 20202020 ≈ 4.95000005 × 10⁻⁸`). -/
@[open_question, search_keys "unit-distance-avoiding sets R^25 upper density" "m_1(R^25)" "99/2000000000" "1/20202020"]
def UnitDistanceDensity25DBound99Div2000000000 : Prop :=
  unitDistanceSupremeDensity ≤ 99 / 2000000000

theorem unitDistanceDensity25DBound99Div2000000000_proved :
    UnitDistanceDensity25DBound99Div2000000000 :=
  unitDistanceSupremeDensity_le_99_div_2000000000

/-- **Centered-Cube Upper Density Bound `99 / 2000000000 = 4.95 × 10⁻⁸` in `ℝ²⁵`**:
Every Lebesgue-measurable (`NullMeasurableSet · volume`) subset `A ⊆ ℝ²⁵` avoiding Euclidean
distance `1` has centered-cube upper density at most `99 / 2000000000`. -/
@[open_question, search_keys "unit-distance-avoiding density R^25" "99/2000000000" "twelve-rung odd spherical ladder hypermetric 25D"]
def UnitDistanceAvoiding25DMeasurableSetBound99Div2000000000 : Prop :=
  ∀ A : Set Space25, NullMeasurableSet A volume → IsUnitDistanceAvoiding A →
    upperCubeDensity A ≤ 99 / 2000000000

theorem unitDistanceAvoiding25DMeasurableSetBound99Div2000000000_proved :
    UnitDistanceAvoiding25DMeasurableSetBound99Div2000000000 :=
  fun _ hA_meas hA_avoid => upperCubeDensity_le_99_div_2000000000 hA_meas hA_avoid

/-- **Unconditional Measurable Chromatic Number Lower Bound `χ_m(ℝ²⁵) ≥ 20202021`**:
Every Lebesgue-measurable unit-distance-avoiding coloring of twenty-five-dimensional Euclidean
space requires at least `20202021` colors. -/
@[open_question, search_keys "measurable chromatic number of R^25" "chi_m(R^25) >= 20202021" "Hadwiger-Nelson 25D"]
def MeasurableChromaticNumber25DAtLeast20202021 : Prop :=
  20202021 ≤ measurableChromaticNumber

theorem measurableChromaticNumber25DAtLeast20202021_proved :
    MeasurableChromaticNumber25DAtLeast20202021 :=
  measurableChromaticNumber_ge_20202021

/-! ## Open next questions in the vein -/

/-- **Crossing the 20202022-Coloring Measurable Density Threshold `m₁(ℝ²⁵) < 1 / 20202021`**:
Does the supreme centered-cube upper density of Lebesgue-measurable unit-distance-avoiding sets in
`ℝ²⁵` satisfy `m₁(ℝ²⁵) < 1 / 20202021` (`≈ 4.94999980 × 10⁻⁸`), which would establish
`χ_m(ℝ²⁵) ≥ 20202022`? -/
@[open_question, search_keys "measurable chromatic number of R^25" "m_1(R^25) < 1/20202021" "chi_m(R^25) >= 20202022"]
def UnitDistanceDensity25DStrictlyBelowOneDiv20202021 : Prop :=
  unitDistanceSupremeDensity < 1 / 20202021

/-- **Closing the Gap Toward the Laminated Lattice `Λ₂₅` Sphere-Packing Lower Bound (`m₁(ℝ²⁵) ≤ 1 / 1000000000`)**:
Placing open balls of radius `1 / 2` at the centers of the 25D laminated lattice sphere packing
`Λ₂₅` over the Leech lattice `Λ₂₄` (`Δ₂₅(Λ₂₅) = 2^{25/2} π¹² / 7905853580625 ≈ 6.7721201 × 10⁻⁴`)
achieves unit-distance-avoiding density
`2⁻²⁵ Δ₂₅(Λ₂₅) = √2 π¹² / (2¹³ · 7905853580625) ≈ 2.0182491 × 10⁻¹¹`. Does
`m₁(ℝ²⁵) ≤ 1 / 1000000000` (`= 10⁻⁹`) hold? -/
@[open_question, search_keys "laminated lattice Lambda_25 sphere packing density R^25" "m_1(R^25) <= 1/1000000000" "measurable independence ratio R^25"]
def UnitDistanceDensity25DAtMostOneDiv1000000000 : Prop :=
  unitDistanceSupremeDensity ≤ 1 / 1000000000

end TruthMines.UnitDistanceDensity25D
