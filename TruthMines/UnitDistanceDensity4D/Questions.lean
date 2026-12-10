import TruthMines.Frontier
import TruthMines.UnitDistanceDensity4D.MainBound

/-!
# Named Questions and Frontier for 4D Unit-Distance-Avoiding Upper Density

Registers the settled unconditional upper bounds `m₁(ℝ⁴) ≤ 447209 / 5000000` (`= 0.0894418`),
`upperCubeDensity A ≤ 44721 / 500000` (`= 0.0894420`), and the twelve-color measurable chromatic
lower bound `χ_m(ℝ⁴) ≥ 12` for Lebesgue-measurable unit-distance-avoiding sets in `ℝ⁴`, together
with open follow-up questions in `#frontier` (`m₁(ℝ⁴) < 1 / 12`, which would imply `χ(ℝ⁴) ≥ 13`,
and `m₁(ℝ⁴) ≤ 1 / 16` toward `D₄`-lattice packing/tortoise lower bounds).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity4D

/-! ## Settled questions -/

/-- **Unconditional `447209 / 5000000 = 0.0894418` Upper Bound on `m₁(ℝ⁴)`**:
The supremum `unitDistanceSupremeDensity` of centered-cube upper densities over all
Lebesgue-measurable unit-distance-avoiding subsets of `ℝ⁴` is at most `447209 / 5000000`
(`< 44721 / 500000 = 0.0894420 < 8964961832167 / 100000000000000`). -/
@[open_question, search_keys "unit-distance-avoiding sets R^4 upper density" "m_1(R^4)" "447209/5000000" "44721/500000"]
def UnitDistanceDensity4DBound447209Div5000000 : Prop :=
  unitDistanceSupremeDensity ≤ 447209 / 5000000

theorem unitDistanceDensity4DBound447209Div5000000_proved :
    UnitDistanceDensity4DBound447209Div5000000 :=
  unitDistanceSupremeDensity_le_447209_div_5000000

/-- **Centered-Cube Upper Density Bound `44721 / 500000 = 0.089442` in `ℝ⁴`**:
Every Lebesgue-measurable subset `A ⊆ ℝ⁴` avoiding Euclidean distance `1` has centered-cube upper
density at most `44721 / 500000`. -/
@[open_question, search_keys "unit-distance-avoiding density R^4" "44721/500000" "Bessel J_2 radial derivative Fourier constraint"]
def UnitDistanceAvoiding4DMeasurableSetBound44721Div500000 : Prop :=
  ∀ A : Set Space4, MeasureTheory.NullMeasurableSet A MeasureTheory.volume → IsUnitDistanceAvoiding A →
    upperCubeDensity A ≤ 44721 / 500000

theorem unitDistanceAvoiding4DMeasurableSetBound44721Div500000_proved :
    UnitDistanceAvoiding4DMeasurableSetBound44721Div500000 :=
  fun _ hA_meas hA_avoid => upperCubeDensity_le_44721_div_500000 hA_meas hA_avoid

/-- **Twelve-Color Measurable Chromatic Number of `ℝ⁴` (`χ_m(ℝ⁴) ≥ 12`)**:
Every finite cover of `ℝ⁴` by `k` Lebesgue-measurable unit-distance-avoiding sets satisfies
`12 ≤ k`. -/
@[open_question, search_keys "measurable chromatic number of R^4" "chi_m(R^4) >= 12" "chromatic number of R^4 at least 12"]
def MeasurableChromaticNumber4DAtLeastTwelve : Prop :=
  ∀ (k : Nat) (C : Fin k → Set Space4),
    (∀ i : Fin k, MeasureTheory.NullMeasurableSet (C i) MeasureTheory.volume) →
    (∀ i : Fin k, IsUnitDistanceAvoiding (C i)) →
    (⋃ i : Fin k, C i) = Set.univ →
    12 ≤ k

theorem measurableChromaticNumber4DAtLeastTwelve_proved :
    MeasurableChromaticNumber4DAtLeastTwelve :=
  fun _ C hC_meas hC_avoid hC_cover =>
    measurable_unitDistanceAvoiding_cover_twelve_le C hC_meas hC_avoid hC_cover

/-! ## Open next questions in the vein -/

/-- **Crossing the Thirteen-Coloring Density Threshold `m₁(ℝ⁴) < 1 / 12`**:
Does the supreme centered-cube upper density of Lebesgue-measurable unit-distance-avoiding sets in
`ℝ⁴` satisfy `m₁(ℝ⁴) < 1 / 12` (`≈ 0.083333`), which by Davies's measurable chromatic equality
(`χ(ℝ⁴) = χ_m(ℝ⁴)`, `arXiv:2610.12301`) would establish that the chromatic number of
four-dimensional Euclidean space is at least `13`? -/
@[open_question, search_keys "chromatic number of R^4" "m_1(R^4) < 1/12" "chi(R^4) >= 13"]
def UnitDistanceDensity4DStrictlyBelowOneTwelfth : Prop :=
  unitDistanceSupremeDensity < 1 / 12

/-- **Closing the Gap Toward Four-Dimensional Tortoise Lower Bounds (`m₁(ℝ⁴) ≤ 1 / 16`)**:
`D₄`-lattice truncated-ball constructions in `ℝ⁴` achieve unit-distance-avoiding density above
`0.04`. Does `m₁(ℝ⁴) ≤ 1 / 16` (`= 0.0625`) hold? -/
@[open_question, search_keys "unit-distance-avoiding density R^4" "m_1(R^4) <= 1/16" "measurable independence ratio R^4"]
def UnitDistanceDensity4DAtMostOneSixteenth : Prop :=
  unitDistanceSupremeDensity ≤ 1 / 16

end TruthMines.UnitDistanceDensity4D
