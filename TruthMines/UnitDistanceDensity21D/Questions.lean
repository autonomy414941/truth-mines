import TruthMines.Frontier
import TruthMines.UnitDistanceDensity21D.MainBound

/-!
# Named Questions and Frontier for 21D Unit-Distance-Avoiding Density and Chromatic Number

Registers the settled unconditional upper bounds `m₁(ℝ²¹) ≤ 33658301 / 50000000000000`
(`= 0.00000067316602 < 1 / 1485517 ≈ 0.0000006731663118`) and
`upperCubeDensity A ≤ 33658301 / 50000000000000` together with the measurable chromatic lower bound
`1485518 ≤ measurableChromaticNumber` (`χ_m(ℝ²¹) ≥ 1485518`), alongside open follow-up questions in
`#frontier` (`m₁(ℝ²¹) < 1 / 1485518` for `χ_m(ℝ²¹) ≥ 1485519`, and `m₁(ℝ²¹) ≤ 1 / 5000000` toward
the 21D laminated lattice `Λ₂₁` sphere-packing lower bound
`2⁻²¹ Δ₂₁(Λ₂₁) = √2 π¹⁰ / 112634352230400 ≈ 1.175825 × 10⁻⁹`).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity21D

open MeasureTheory

/-! ## Settled questions -/

/-- **Unconditional `33658301 / 50000000000000 = 0.00000067316602` Upper Bound on `m₁(ℝ²¹)`**:
The supremum `unitDistanceSupremeDensity` of centered-cube upper densities over all
Lebesgue-measurable unit-distance-avoiding subsets of `ℝ²¹` is at most
`33658301 / 50000000000000` (`< 1 / 1485517 ≈ 0.0000006731663118`). -/
@[open_question, search_keys "unit-distance-avoiding sets R^21 upper density" "m_1(R^21)" "33658301/50000000000000" "1/1485517"]
def UnitDistanceDensity21DBound33658301Div50000000000000 : Prop :=
  unitDistanceSupremeDensity ≤ 33658301 / 50000000000000

theorem unitDistanceDensity21DBound33658301Div50000000000000_proved :
    UnitDistanceDensity21DBound33658301Div50000000000000 :=
  unitDistanceSupremeDensity_le_33658301_div_50000000000000

/-- **Centered-Cube Upper Density Bound `33658301 / 50000000000000 = 0.00000067316602` in `ℝ²¹`**:
Every Lebesgue-measurable (`NullMeasurableSet · volume`) subset `A ⊆ ℝ²¹` avoiding Euclidean
distance `1` has centered-cube upper density at most `33658301 / 50000000000000`. -/
@[open_question, search_keys "unit-distance-avoiding density R^21" "33658301/50000000000000" "11-rung odd spherical ladder 21D"]
def UnitDistanceAvoiding21DMeasurableSetBound33658301Div50000000000000 : Prop :=
  ∀ A : Set Space21, NullMeasurableSet A volume → IsUnitDistanceAvoiding A →
    upperCubeDensity A ≤ 33658301 / 50000000000000

theorem unitDistanceAvoiding21DMeasurableSetBound33658301Div50000000000000_proved :
    UnitDistanceAvoiding21DMeasurableSetBound33658301Div50000000000000 :=
  fun _ hA_meas hA_avoid => upperCubeDensity_le_33658301_div_50000000000000 hA_meas hA_avoid

/-- **Unconditional Measurable Chromatic Number Lower Bound `χ_m(ℝ²¹) ≥ 1485518`**:
Every Lebesgue-measurable unit-distance-avoiding coloring of twenty-one-dimensional Euclidean space
requires at least `1485518` colors. -/
@[open_question, search_keys "measurable chromatic number of R^21" "chi_m(R^21) >= 1485518" "Hadwiger-Nelson 21D"]
def MeasurableChromaticNumber21DAtLeast1485518 : Prop :=
  1485518 ≤ measurableChromaticNumber

theorem measurableChromaticNumber21DAtLeast1485518_proved :
    MeasurableChromaticNumber21DAtLeast1485518 :=
  measurableChromaticNumber_ge_1485518

/-! ## Open next questions in the vein -/

/-- **Crossing the 1485519-Coloring Measurable Density Threshold `m₁(ℝ²¹) < 1 / 1485518`**:
Does the supreme centered-cube upper density of Lebesgue-measurable unit-distance-avoiding sets in
`ℝ²¹` satisfy `m₁(ℝ²¹) < 1 / 1485518` (`≈ 0.0000006731658586`), which would establish
`χ_m(ℝ²¹) ≥ 1485519` (beyond the numerically estimated `≈ 6.731660085 × 10⁻⁷` value of our
11-rung Bessel dual LP search)? -/
@[open_question, search_keys "measurable chromatic number of R^21" "m_1(R^21) < 1/1485518" "chi_m(R^21) >= 1485519"]
def UnitDistanceDensity21DStrictlyBelowOneDiv1485518 : Prop :=
  unitDistanceSupremeDensity < 1 / 1485518

/-- **Closing the Gap Toward the Laminated Lattice `Λ₂₁` Sphere-Packing Lower Bound (`m₁(ℝ²¹) ≤ 1 / 5000000`)**:
Placing open balls of radius `1 / 2` at the centers of the 21D laminated lattice sphere packing
`Λ₂₁` (center density `δ(Λ₂₁) = 2⁻⁵/²`, packing density `Δ₂₁(Λ₂₁) = 256 √2 π¹⁰ / 13749310575 ≈ 0.002465885`)
achieves unit-distance-avoiding density
`2⁻²¹ Δ₂₁(Λ₂₁) = √2 π¹⁰ / 112634352230400 ≈ 1.175825 × 10⁻⁹` (and Chen–Hu–Li–Wang–Wu's 4-coset
antipode sphere packing achieves `2⁻²¹ Δ₂₁ ≈ 1.397051 × 10⁻⁹`). Does `m₁(ℝ²¹) ≤ 1 / 5000000`
(`= 2 × 10⁻⁷`) hold? -/
@[open_question, search_keys "laminated lattice Lambda_21 sphere packing density R^21" "m_1(R^21) <= 1/5000000" "measurable independence ratio R^21"]
def UnitDistanceDensity21DAtMostOneDiv5000000 : Prop :=
  unitDistanceSupremeDensity ≤ 1 / 5000000

end TruthMines.UnitDistanceDensity21D
