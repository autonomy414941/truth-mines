import TruthMines.Frontier
import TruthMines.UnitDistanceDensity16D.MainBound

/-!
# Named Questions and Frontier for 16D Unit-Distance-Avoiding Density and Chromatic Number

Registers the settled unconditional upper bounds `m₁(ℝ¹⁶) ≤ 111 / 5000000` (`= 0.0000222 < 1 / 45045`)
and `upperCubeDensity A ≤ 111 / 5000000` together with the measurable chromatic lower bound
`45046 ≤ measurableChromaticNumber` (`χ_m(ℝ¹⁶) ≥ 45046`), alongside open follow-up questions in
`#frontier` (`m₁(ℝ¹⁶) < 1 / 45046` for `χ_m(ℝ¹⁶) ≥ 45047`, and `m₁(ℝ¹⁶) ≤ 1 / 100000` toward the
Barnes–Wall lattice `Λ₁₆` sphere-packing lower bound `2⁻¹⁶ Δ₁₆(Λ₁₆) = π⁸ / 42278584320 ≈ 2.24429 × 10⁻⁷`).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity16D

open MeasureTheory

/-! ## Settled questions -/

/-- **Unconditional `111 / 5000000 = 0.0000222` Upper Bound on `m₁(ℝ¹⁶)`**:
The supremum `unitDistanceSupremeDensity` of centered-cube upper densities over all
Lebesgue-measurable unit-distance-avoiding subsets of `ℝ¹⁶` is at most `111 / 5000000`
(`< 1 / 45045 ≈ 0.000022200022`). -/
@[open_question, search_keys "unit-distance-avoiding sets R^16 upper density" "m_1(R^16)" "111/5000000" "1/45045"]
def UnitDistanceDensity16DBound111Div5000000 : Prop :=
  unitDistanceSupremeDensity ≤ 111 / 5000000

theorem unitDistanceDensity16DBound111Div5000000_proved :
    UnitDistanceDensity16DBound111Div5000000 :=
  unitDistanceSupremeDensity_le_111_div_5000000

/-- **Centered-Cube Upper Density Bound `111 / 5000000 = 0.0000222` in `ℝ¹⁶`**:
Every Lebesgue-measurable (`NullMeasurableSet · volume`) subset `A ⊆ ℝ¹⁶` avoiding Euclidean
distance `1` has centered-cube upper density at most `111 / 5000000`. -/
@[open_question, search_keys "unit-distance-avoiding density R^16" "111/5000000" "seven-rung Bessel ladder hypermetric 16D"]
def UnitDistanceAvoiding16DMeasurableSetBound111Div5000000 : Prop :=
  ∀ A : Set Space16, NullMeasurableSet A volume → IsUnitDistanceAvoiding A →
    upperCubeDensity A ≤ 111 / 5000000

theorem unitDistanceAvoiding16DMeasurableSetBound111Div5000000_proved :
    UnitDistanceAvoiding16DMeasurableSetBound111Div5000000 :=
  fun _ hA_meas hA_avoid => upperCubeDensity_le_111_div_5000000 hA_meas hA_avoid

/-- **Unconditional Measurable Chromatic Number Lower Bound `χ_m(ℝ¹⁶) ≥ 45046`**:
Every Lebesgue-measurable unit-distance-avoiding coloring of sixteen-dimensional Euclidean space
requires at least `45046` colors. -/
@[open_question, search_keys "measurable chromatic number of R^16" "chi_m(R^16) >= 45046" "Hadwiger-Nelson 16D"]
def MeasurableChromaticNumber16DAtLeast45046 : Prop :=
  45046 ≤ measurableChromaticNumber

theorem measurableChromaticNumber16DAtLeast45046_proved :
    MeasurableChromaticNumber16DAtLeast45046 :=
  measurableChromaticNumber_ge_45046

/-! ## Open next questions in the vein -/

/-- **Crossing the 45047-Coloring Measurable Density Threshold `m₁(ℝ¹⁶) < 1 / 45046`**:
Does the supreme centered-cube upper density of Lebesgue-measurable unit-distance-avoiding sets in
`ℝ¹⁶` satisfy `m₁(ℝ¹⁶) < 1 / 45046` (`≈ 0.00002219953`), which would establish `χ_m(ℝ¹⁶) ≥ 45047`? -/
@[open_question, search_keys "measurable chromatic number of R^16" "m_1(R^16) < 1/45046" "chi_m(R^16) >= 45047"]
def UnitDistanceDensity16DStrictlyBelowOneDiv45046 : Prop :=
  unitDistanceSupremeDensity < 1 / 45046

/-- **Closing the Gap Toward the Barnes–Wall Lattice `Λ₁₆` Sphere-Packing Lower Bound (`m₁(ℝ¹⁶) ≤ 1 / 100000`)**:
Placing open balls of radius `1 / 2` at the centers of the 16D Barnes–Wall lattice sphere packing
`Λ₁₆` (`Δ₁₆(Λ₁₆) = π⁸ / (16 · 8!) = π⁸ / 645120 ≈ 0.0147082`) achieves unit-distance-avoiding
density `2⁻¹⁶ Δ₁₆(Λ₁₆) = π⁸ / 42278584320 ≈ 2.24429 × 10⁻⁷`. Does `m₁(ℝ¹⁶) ≤ 1 / 100000` (`= 0.00001`) hold? -/
@[open_question, search_keys "Barnes-Wall lattice Lambda_16 sphere packing density R^16" "m_1(R^16) <= 1/100000" "measurable independence ratio R^16"]
def UnitDistanceDensity16DAtMostOneDiv100000 : Prop :=
  unitDistanceSupremeDensity ≤ 1 / 100000

end TruthMines.UnitDistanceDensity16D
