import TruthMines.Frontier
import TruthMines.UnitDistanceDensity19D.MainBound

/-!
# Named Questions and Frontier for 19D Unit-Distance-Avoiding Density and Chromatic Number

Registers the settled unconditional upper bounds `m₁(ℝ¹⁹) ≤ 349 / 125000000`
(`= 0.000002792 < 1 / 358166`) and `upperCubeDensity A ≤ 349 / 125000000` together with the
measurable chromatic lower bound `358167 ≤ measurableChromaticNumber` (`χ_m(ℝ¹⁹) ≥ 358167`),
alongside open follow-up questions in `#frontier` (`m₁(ℝ¹⁹) < 1 / 358167` for `χ_m(ℝ¹⁹) ≥ 358168`,
and `m₁(ℝ¹⁹) ≤ 1 / 1000000` toward the laminated lattice `Λ₁₉` sphere-packing lower bound
`2⁻¹⁹ Δ₁₉(Λ₁₉) = √2 π⁹ / 5363540582400 ≈ 7.85981 × 10⁻⁹`).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity19D

open MeasureTheory

/-! ## Settled questions -/

/-- **Unconditional `349 / 125000000 = 0.000002792` Upper Bound on `m₁(ℝ¹⁹)`**:
The supremum `unitDistanceSupremeDensity` of centered-cube upper densities over all
Lebesgue-measurable unit-distance-avoiding subsets of `ℝ¹⁹` is at most `349 / 125000000`
(`< 1 / 358166 ≈ 0.00000279200147`). -/
@[open_question, search_keys "unit-distance-avoiding sets R^19 upper density" "m_1(R^19)" "349/125000000" "1/358166"]
def UnitDistanceDensity19DBound349Div125000000 : Prop :=
  unitDistanceSupremeDensity ≤ 349 / 125000000

theorem unitDistanceDensity19DBound349Div125000000_proved :
    UnitDistanceDensity19DBound349Div125000000 :=
  unitDistanceSupremeDensity_le_349_div_125000000

/-- **Centered-Cube Upper Density Bound `349 / 125000000 = 0.000002792` in `ℝ¹⁹`**:
Every Lebesgue-measurable (`NullMeasurableSet · volume`) subset `A ⊆ ℝ¹⁹` avoiding Euclidean
distance `1` has centered-cube upper density at most `349 / 125000000`. -/
@[open_question, search_keys "unit-distance-avoiding density R^19" "349/125000000" "nine-rung odd spherical ladder hypermetric 19D"]
def UnitDistanceAvoiding19DMeasurableSetBound349Div125000000 : Prop :=
  ∀ A : Set Space19, NullMeasurableSet A volume → IsUnitDistanceAvoiding A →
    upperCubeDensity A ≤ 349 / 125000000

theorem unitDistanceAvoiding19DMeasurableSetBound349Div125000000_proved :
    UnitDistanceAvoiding19DMeasurableSetBound349Div125000000 :=
  fun _ hA_meas hA_avoid => upperCubeDensity_le_349_div_125000000 hA_meas hA_avoid

/-- **Unconditional Measurable Chromatic Number Lower Bound `χ_m(ℝ¹⁹) ≥ 358167`**:
Every Lebesgue-measurable unit-distance-avoiding coloring of nineteen-dimensional Euclidean space
requires at least `358167` colors. -/
@[open_question, search_keys "measurable chromatic number of R^19" "chi_m(R^19) >= 358167" "Hadwiger-Nelson 19D"]
def MeasurableChromaticNumber19DAtLeast358167 : Prop :=
  358167 ≤ measurableChromaticNumber

theorem measurableChromaticNumber19DAtLeast358167_proved :
    MeasurableChromaticNumber19DAtLeast358167 :=
  measurableChromaticNumber_ge_358167

/-! ## Open next questions in the vein -/

/-- **Crossing the 358168-Coloring Measurable Density Threshold `m₁(ℝ¹⁹) < 1 / 358167`**:
Does the supreme centered-cube upper density of Lebesgue-measurable unit-distance-avoiding sets in
`ℝ¹⁹` satisfy `m₁(ℝ¹⁹) < 1 / 358167` (`≈ 0.00000279199368`), which would establish
`χ_m(ℝ¹⁹) ≥ 358168`? -/
@[open_question, search_keys "measurable chromatic number of R^19" "m_1(R^19) < 1/358167" "chi_m(R^19) >= 358168"]
def UnitDistanceDensity19DStrictlyBelowOneDiv358167 : Prop :=
  unitDistanceSupremeDensity < 1 / 358167

/-- **Closing the Gap Toward the Laminated Lattice `Λ₁₉` Sphere-Packing Lower Bound (`m₁(ℝ¹⁹) ≤ 1 / 1000000`)**:
Placing open balls of radius `1 / 2` at the centers of the 19D laminated lattice sphere packing
`Λ₁₉` (`Δ₁₉(Λ₁₉) = 64 √2 π⁹ / 654729075 ≈ 0.00412081`) achieves unit-distance-avoiding density
`2⁻¹⁹ Δ₁₉(Λ₁₉) = √2 π⁹ / 5363540582400 ≈ 7.85981 × 10⁻⁹` (and Bierbrauer–Edel's 6-coset
non-lattice sphere packing achieves `2⁻¹⁹ Δ₁₉ ≈ 7.91048 × 10⁻⁹`). Does `m₁(ℝ¹⁹) ≤ 1 / 1000000`
(`= 10⁻⁶`) hold? -/
@[open_question, search_keys "laminated lattice Lambda_19 sphere packing density R^19" "m_1(R^19) <= 1/1000000" "measurable independence ratio R^19"]
def UnitDistanceDensity19DAtMostOneDiv1000000 : Prop :=
  unitDistanceSupremeDensity ≤ 1 / 1000000

end TruthMines.UnitDistanceDensity19D
