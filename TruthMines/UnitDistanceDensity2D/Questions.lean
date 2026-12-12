import TruthMines.Frontier
import TruthMines.UnitDistanceDensity2D.MainBound

/-!
# Named Questions and Frontier for Planar Unit-Distance-Avoiding Density and Hadwiger–Nelson

Registers:
1. Settled results and non-weakening reductions for Erdős Problem #232 (`m₁(ℝ²)`):
   - Falconer's measurable Hadwiger–Nelson density-to-coloring lower bound
     (`1 ≤ k * m₁(ℝ²)` for every `k`-coloring of `ℝ²` by Lebesgue-measurable unit-distance-avoiding
     sets),
   - The full `O(2) ⋉ 𝕋²` Ambrus–Csiszárik–Matolcsi–Varga–Zsámboki congruence + external integer
     Boolean quadric cut spectral dual reduction (`unitDistanceSupremeDensity_le_of_ambrusBooleanCert`),
     including the planar finite isometry extension theorem (`exists_planar_isometry_of_sqDist_eq`)
     and `O(2)` joint moment invariance (`o2TorusExpectation_congruent_eq`), and
   - The pure-kernel certified bound `m₁(ℝ²) ≤ 3044 / 12500 = 761 / 3125 = 0.24352`
     (`unitDistanceDensity2DBound3044Div12500_proved`), strictly improving Sergi Galán's October
     2026 published certificate `267758145789 / 1099511627776 ≈ 0.243524615`.
2. Headline open conjectures and record-improvement targets in `#frontier`:
   - Matching or beating the Rényi group's uncertified December 2023 announcement
     (`m₁(ℝ²) ≤ 483 / 2000 = 0.2415`),
   - Erdős Problem #232 toward Croft's 1967 tortoise lower bound `0.229365…` (`m₁(ℝ²) ≤ 23 / 100`),
   - The seven-color Hadwiger–Nelson chromatic lower bound conjecture (`7 ≤ k` for finite covers of
     `ℝ²` by unit-distance-avoiding sets, open above the September 2026 six-color lower bound).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity2D

/-! ## Settled reductions and certified bounds -/

/-- **Falconer's Measurable Hadwiger–Nelson Density-to-Coloring Lower Bound**:
Every finite cover of `ℝ²` by `k` Lebesgue-measurable unit-distance-avoiding sets satisfies
`1 ≤ (k : ℝ) * m₁(ℝ²)`. -/
@[open_question, search_keys "Hadwiger-Nelson measurable chromatic number" "Falconer density inequality" "chi_m(R^2) * m_1(R^2) >= 1"]
def FalconerMeasurableChromaticDensityBound : Prop :=
  ∀ (k : ℕ) (C : Fin k → Set Space2),
    (∀ i : Fin k, MeasureTheory.NullMeasurableSet (C i) MeasureTheory.volume) →
    (∀ i : Fin k, IsUnitDistanceAvoiding (C i)) →
    (⋃ i : Fin k, C i) = Set.univ →
    (1 : ℝ) ≤ (k : ℝ) * unitDistanceSupremeDensity

theorem falconerMeasurableChromaticDensityBound_proved :
    FalconerMeasurableChromaticDensityBound :=
  fun _ C hC_meas hC_avoid hC_cover =>
    one_le_card_mul_unitDistanceSupremeDensity_of_cover C hC_meas hC_avoid hC_cover

/-- **Non-Weakening `O(2) ⋉ 𝕋²` Congruence + Boolean-Cut Spectral Dual Reduction for `m₁(ℝ²)`**:
Any finite planar point configuration, off-unit pair weights, congruent subset corrections, and
external integer Boolean quadric cuts whose independent-set polynomial is nonnegative and whose
Bessel `J₀` Fourier profile satisfies `1 ≤ Φ(t)` for all `t ≥ 0` bounds `m₁(ℝ²) ≤ B`. -/
@[open_question, search_keys "Erdos Problem 232 spectral dual reduction" "m_1(R^2) Ambrus congruence Boolean cut" "planar unit-distance density Bessel J_0"]
def PlanarUnitDistanceAmbrusBooleanDualReduction : Prop :=
  ∀ (cert : AmbrusBooleanCert),
    (∀ t : ℝ, 0 ≤ t → 1 ≤ cert.profile t) →
    unitDistanceSupremeDensity ≤ cert.bound

theorem planarUnitDistanceAmbrusBooleanDualReduction_proved :
    PlanarUnitDistanceAmbrusBooleanDualReduction :=
  fun cert h_prof => unitDistanceSupremeDensity_le_of_ambrusBooleanCert cert h_prof

/-- **Certified Planar Unit-Distance-Avoiding Density Bound `m₁(ℝ²) ≤ 3044 / 12500 = 0.24352`**:
The supreme centered-square upper density of Lebesgue-measurable unit-distance-avoiding sets in
`ℝ²` satisfies `m₁(ℝ²) ≤ 3044 / 12500 = 761 / 3125 = 0.24352`
(`< 267758145789 / 1099511627776 ≈ 0.243524615`), strictly improving Sergi Galán's October 2026
published certificate. -/
@[open_question, search_keys "chromatic-number-of-the-plane" "Erdos Problem 232" "m_1(R^2) <= 3044/12500" "planar unit-distance-avoiding density"]
def UnitDistanceDensity2DBound3044Div12500 : Prop :=
  unitDistanceSupremeDensity ≤ 3044 / 12500

theorem unitDistanceDensity2DBound3044Div12500_proved :
    UnitDistanceDensity2DBound3044Div12500 :=
  unitDistanceSupremeDensity_le_3044_div_12500

/-! ## Open targets and landmark conjectures -/

/-- **Certifying the Announced `0.2415` Planar Density Threshold (`m₁(ℝ²) ≤ 483 / 2000`)**:
Can a machine-checked certificate establish `m₁(ℝ²) ≤ 483 / 2000 = 0.2415`, matching the uncertified
value announced by Dániel Varga for the Rényi Institute group in December 2023? -/
@[open_question, search_keys "Erdos Problem 232" "Renyi 0.2415 planar unit-distance density" "m_1(R^2) <= 483/2000"]
def Erdos232PlanarDensityAtMost483Div2000 : Prop :=
  unitDistanceSupremeDensity ≤ 483 / 2000

/-- **Erdős Problem #232 Toward Croft's Tortoise Lower Bound (`m₁(ℝ²) ≤ 23 / 100`)**:
Croft's 1967 hexagonal tortoise construction achieves a unit-distance-avoiding planar density of
`0.229365…`. Does `m₁(ℝ²) ≤ 23 / 100` hold? -/
@[open_question, search_keys "Erdos Problem 232" "Croft tortoise density 0.22936" "m_1(R^2) <= 23/100"]
def Erdos232PlanarDensityAtMost23Div100 : Prop :=
  unitDistanceSupremeDensity ≤ 23 / 100

/-- **Seven-Color Hadwiger–Nelson Conjecture (`χ(ℝ²) = 7`)**:
Does every finite cover of the Euclidean plane `ℝ²` by `k` unit-distance-avoiding sets require at
least `7` sets (`7 ≤ k`, matching the `7`-coloring of hexagonal tilings)? -/
@[open_question, search_keys "Hadwiger-Nelson problem" "chromatic-number-of-the-plane" "chromatic number of the plane equals 7" "chi(R^2) >= 7"]
def ChromaticNumberPlaneAtLeastSeven : Prop :=
  ∀ (k : ℕ) (C : Fin k → Set Space2),
    (∀ i : Fin k, IsUnitDistanceAvoiding (C i)) →
    (⋃ i : Fin k, C i) = Set.univ →
    7 ≤ k

end TruthMines.UnitDistanceDensity2D
