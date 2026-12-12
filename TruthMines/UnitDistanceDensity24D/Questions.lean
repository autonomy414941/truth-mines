import TruthMines.Frontier
import TruthMines.UnitDistanceDensity24D.MainBound

/-!
# Named Questions and Frontier for 24D (Leech Lattice Dimension) Unit-Distance-Avoiding Density

Registers the settled unconditional world-record upper bounds `m₁(ℝ²⁴) ≤ 23 / 250000000`
(`= 0.000000092 < 1 / 10869565`) and `10869566 ≤ measurableChromaticNumber` (`χ_m(ℝ²⁴) ≥ 10,869,566`),
alongside open follow-up questions in `#frontier`.
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity24D

open MeasureTheory

/-! ## Settled questions -/

/-- **Unconditional `23 / 250000000 = 0.000000092` Upper Bound on `m₁(ℝ²⁴)`**. -/
@[open_question, search_keys "unit-distance-avoiding sets R^24 upper density" "m_1(R^24)" "23/250000000" "Leech lattice dimension"]
def UnitDistanceDensity24DBound23Div250000000 : Prop :=
  unitDistanceSupremeDensity ≤ 23 / 250000000

theorem unitDistanceDensity24DBound23Div250000000_proved :
    UnitDistanceDensity24DBound23Div250000000 :=
  unitDistanceSupremeDensity_le_23_div_250000000

/-- **Centered-Cube Upper Density Bound `23 / 250000000 = 0.000000092` in `ℝ²⁴`**. -/
@[open_question, search_keys "unit-distance-avoiding density R^24" "23/250000000" "eleven-rung Bessel ladder hypermetric 24D"]
def UnitDistanceAvoiding24DMeasurableSetBound23Div250000000 : Prop :=
  ∀ A : Set Space24, NullMeasurableSet A volume → IsUnitDistanceAvoiding A →
    upperCubeDensity A ≤ 23 / 250000000

theorem unitDistanceAvoiding24DMeasurableSetBound23Div250000000_proved :
    UnitDistanceAvoiding24DMeasurableSetBound23Div250000000 :=
  fun _ hA_meas hA_avoid => upperCubeDensity_le_23_div_250000000 hA_meas hA_avoid

/-- **Unconditional Measurable Chromatic Number Lower Bound `χ_m(ℝ²⁴) ≥ 10,869,566`**. -/
@[open_question, search_keys "measurable chromatic number of R^24" "chi_m(R^24) >= 10869566" "Hadwiger-Nelson 24D Leech"]
def MeasurableChromaticNumber24DAtLeast10869566 : Prop :=
  10869566 ≤ measurableChromaticNumber

theorem measurableChromaticNumber24DAtLeast10869566_proved :
    MeasurableChromaticNumber24DAtLeast10869566 :=
  measurableChromaticNumber_ge_10869566

/-! ## Open next questions in the vein -/

/-- **Crossing the `10,869,567`-Coloring Measurable Density Threshold `m₁(ℝ²⁴) < 1 / 10869566`**. -/
@[open_question, search_keys "measurable chromatic number of R^24" "m_1(R^24) < 1/10869566" "chi_m(R^24) >= 10869567"]
def UnitDistanceDensity24DStrictlyBelow1Div10869566 : Prop :=
  unitDistanceSupremeDensity < 1 / 10869566

/-- **Closing the Gap Toward the Leech Lattice `Λ₂₄` Sphere-Packing Lower Bound (`m₁(ℝ²⁴) ≤ 1 / 25000000`)**:
Cohn, Kumar, Miller, Radchenko, and Viazovska proved that the Leech lattice `Λ₂₄` achieves the optimal
sphere-packing center density `(1 / 2)²⁴ · π¹² / 12! ≈ 1.1535 × 10⁻⁸` for open radius-`1/2` balls in `ℝ²⁴`.
Does `m₁(ℝ²⁴) ≤ 1 / 25000000` hold? -/
@[open_question, search_keys "Leech lattice Lambda_24 sphere packing density R^24" "m_1(R^24) <= 1/25000000" "measurable independence ratio R^24"]
def UnitDistanceDensity24DAtMost1Div25000000 : Prop :=
  unitDistanceSupremeDensity ≤ 1 / 25000000

end TruthMines.UnitDistanceDensity24D
