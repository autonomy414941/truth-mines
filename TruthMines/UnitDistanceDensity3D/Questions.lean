import TruthMines.Frontier
import TruthMines.UnitDistanceDensity3D.MainBound

/-!
# Named Questions and Frontier for 3D Unit-Distance-Avoiding Upper Density

Registers the settled unconditional upper bounds `m₁(ℝ³) ≤ 185537 / 1250000` (`= 0.1484296`) and
`upperCubeDensity A ≤ 14843 / 100000` (`= 0.148430`) for Lebesgue-measurable unit-distance-avoiding
sets in `ℝ³`, together with open follow-up questions in `#frontier` (`m₁(ℝ³) < 1 / 7`, which would
imply the measurable chromatic lower bound `χ_m(ℝ³) ≥ 8`, and `m₁(ℝ³) ≤ 1 / 10` toward Croft's
tortoise lower bound `≈ 0.07257`).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity3D

open MeasureTheory

/-! ## Settled questions -/

/-- **Unconditional `185537 / 1250000 = 0.1484296` Upper Bound on `m₁(ℝ³)`**:
The supremum `unitDistanceSupremeDensity` of centered-cube upper densities over all
Lebesgue-measurable unit-distance-avoiding subsets of `ℝ³` is at most `185537 / 1250000`
(`< 14843 / 100000 = 0.148430`). -/
@[open_question, search_keys "unit-distance-avoiding sets R^3 upper density" "m_1(R^3)" "185537/1250000"]
def UnitDistanceDensity3DBound185537Div1250000 : Prop :=
  unitDistanceSupremeDensity ≤ 185537 / 1250000

theorem unitDistanceDensity3DBound185537Div1250000_proved :
    UnitDistanceDensity3DBound185537Div1250000 :=
  unitDistanceSupremeDensity_le_185537_div_1250000

/-- **Centered-Cube Upper Density Bound `14843 / 100000 = 0.148430` in `ℝ³`**:
Every Lebesgue-measurable (`NullMeasurableSet · volume`) subset `A ⊆ ℝ³` avoiding Euclidean
distance `1` has centered-cube upper density at most `14843 / 100000`. -/
@[open_question, search_keys "unit-distance-avoiding density R^3" "14843/100000" "radial derivative Fourier constraint"]
def UnitDistanceAvoidingMeasurableSetBound14843Div100000 : Prop :=
  ∀ A : Set Space3, NullMeasurableSet A volume → IsUnitDistanceAvoiding A →
    upperCubeDensity A ≤ 14843 / 100000

theorem unitDistanceAvoidingMeasurableSetBound14843Div100000_proved :
    UnitDistanceAvoidingMeasurableSetBound14843Div100000 :=
  fun _ hA_meas hA_avoid => upperCubeDensity_le_14843_div_100000 hA_meas hA_avoid

/-! ## Open next questions in the vein -/

/-- **Crossing the Eight-Coloring Measurable Density Threshold `m₁(ℝ³) < 1 / 7`**:
Does the supreme centered-cube upper density of Lebesgue-measurable unit-distance-avoiding sets in
`ℝ³` satisfy `m₁(ℝ³) < 1 / 7` (`≈ 0.142857`), which would establish that the measurable chromatic
number of three-dimensional Euclidean space satisfies `χ_m(ℝ³) ≥ 8`? -/
@[open_question, search_keys "measurable chromatic number of R^3" "m_1(R^3) < 1/7" "unit-distance-avoiding density R^3"]
def UnitDistanceDensity3DStrictlyBelowOneSeventh : Prop :=
  unitDistanceSupremeDensity < 1 / 7

/-- **Closing the Gap Toward Croft's Tortoise Lower Bound (`m₁(ℝ³) ≤ 1 / 10`)**:
Croft's 1967 truncated-sphere ("tortoise") construction on the body-centered cubic lattice achieves
unit-distance-avoiding density `≈ 0.07257` in `ℝ³`. Does `m₁(ℝ³) ≤ 1 / 10` hold? -/
@[open_question, search_keys "Croft tortoise R^3 unit-distance density" "m_1(R^3) <= 0.1" "measurable independence ratio R^3"]
def UnitDistanceDensity3DAtMostOneTenth : Prop :=
  unitDistanceSupremeDensity ≤ 1 / 10

end TruthMines.UnitDistanceDensity3D
