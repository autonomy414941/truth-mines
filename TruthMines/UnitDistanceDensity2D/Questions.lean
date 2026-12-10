import TruthMines.Frontier
import TruthMines.UnitDistanceDensity2D.SpectralDual

/-!
# Named Questions and Frontier for Planar Unit-Distance-Avoiding Density and Hadwiger–Nelson

Registers:
1. Settled non-weakening reductions for Erdős Problem #232 (`m₁(ℝ²)`):
   - Falconer's measurable Hadwiger–Nelson density-to-coloring lower bound
     (`1 ≤ k * m₁(ℝ²)` for every `k`-coloring of `ℝ²` by Lebesgue-measurable unit-distance-avoiding
     sets), and
   - The full `O(2) ⋉ 𝕋²` Ambrus–Csiszárik–Matolcsi–Varga–Zsámboki congruence + external integer
     Boolean quadric cut spectral dual reduction (`unitDistanceSupremeDensity_le_of_ambrusBooleanCert`),
     including the planar finite isometry extension theorem (`exists_planar_isometry_of_sqDist_eq`)
     and `O(2)` joint moment invariance (`o2TorusExpectation_congruent_eq`).
2. Headline open conjectures and record-improvement targets in `#frontier`:
   - Sub-`3044 / 12500 = 0.24352` pure-kernel upper bound on `m₁(ℝ²)` (improving Sergi Galán's
     October 2026 certificate `267758145789 / 1099511627776 ≈ 0.243524615`),
   - Erdős Problem #232 / Croft tortoise upper bound conjecture (`m₁(ℝ²) ≤ 23 / 100`), and
   - Six-color measurable Hadwiger–Nelson lower bound conjecture (`χ_m(ℝ²) ≥ 6`).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity2D

/-! ## Settled reductions -/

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

/-! ## Open targets and landmark conjectures -/

/-- **World-Record Planar Unit-Distance-Avoiding Density Target `m₁(ℝ²) ≤ 3044 / 12500 = 0.24352`**:
Does the supreme centered-square upper density of Lebesgue-measurable unit-distance-avoiding sets in
`ℝ²` satisfy `m₁(ℝ²) ≤ 3044 / 12500 = 0.24352` (`< 267758145789 / 1099511627776 ≈ 0.243524615`),
strictly improving the best known planar density bound via `ℚ(√3, √11)` configuration congruences
combined with external integer Boolean quadric cuts? -/
@[open_question, search_keys "chromatic-number-of-the-plane" "Erdos Problem 232" "m_1(R^2) <= 3044/12500" "planar unit-distance-avoiding density"]
def UnitDistanceDensity2DBound3044Div12500 : Prop :=
  unitDistanceSupremeDensity ≤ 3044 / 12500

/-- **Erdős Problem #232 Toward Croft's Tortoise Lower Bound (`m₁(ℝ²) ≤ 23 / 100`)**:
Croft's 1967 hexagonal tortoise construction achieves a unit-distance-avoiding planar density of
`0.229365…`. Does `m₁(ℝ²) ≤ 23 / 100` hold? -/
@[open_question, search_keys "Erdos Problem 232" "Croft tortoise density 0.22936" "m_1(R^2) <= 23/100"]
def Erdos232PlanarDensityAtMost23Div100 : Prop :=
  unitDistanceSupremeDensity ≤ 23 / 100

/-- **Measurable Hadwiger–Nelson Six-Color Conjecture (`χ_m(ℝ²) ≥ 6`)**:
Does every finite cover of the Euclidean plane `ℝ²` by `k` Lebesgue-measurable
unit-distance-avoiding sets require at least `6` colors (`6 ≤ k`)? -/
@[open_question, search_keys "Hadwiger-Nelson problem" "chromatic-number-of-the-plane" "measurable chromatic number of the plane at least 6" "chi_m(R^2) >= 6"]
def MeasurableChromaticNumberPlaneAtLeastSix : Prop :=
  ∀ (k : ℕ) (C : Fin k → Set Space2),
    (∀ i : Fin k, MeasureTheory.NullMeasurableSet (C i) MeasureTheory.volume) →
    (∀ i : Fin k, IsUnitDistanceAvoiding (C i)) →
    (⋃ i : Fin k, C i) = Set.univ →
    6 ≤ k

end TruthMines.UnitDistanceDensity2D
