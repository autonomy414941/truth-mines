import TruthMines.Frontier
import TruthMines.UnitDistanceDensity5D.MainBound

/-!
# Named Questions and Frontier for 5D Unit-Distance-Avoiding Upper Density

Registers the settled closed-form Bessel-extremal upper bound `m₁(ℝ⁵) ≤ besselDualOpt`,
the 11-digit rational bound `m₁(ℝ⁵) < 2111724251 / 50000000000` (`= 0.04223448502`, strictly
improving James Davies's October 2026 bound `m₁(ℝ⁵) ≤ 0.042234949`), the 24-color measurable
chromatic number lower bound `χ_m(ℝ⁵) ≥ 24`, and the exact minimax barrier `IsLeast ... besselDualOpt`
across all radial-derivative, `DNN` SDP, `m ≤ 4` integer hypermetric, odd alternating-chain,
3-point avoiding `BQP₃`, and centered 5D regular-polytope shell duals, together with open
follow-up questions in `#frontier`.
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity5D

/-! ## Settled questions -/

/-- **Closed-Form Bessel-Extremal Upper Bound on `m₁(ℝ⁵)` (`unitDistanceSupremeDensity ≤ B₅*`)**:
The supreme centered-cube upper density of Lebesgue-measurable unit-distance-avoiding subsets of
`ℝ⁵` is at most `besselDualOpt = 3 cos y₀ / (y₀² - 3 + (y₀² + 3) cos y₀) ≈ 0.0422344850146194`,
where `y₀ ∈ (3π/2, 2π)` is the unique first positive zero of `Ω₇(y₀) = 0`. -/
@[open_question, search_keys "unit-distance-avoiding sets R^5 upper density" "m_1(R^5)" "0.042234485" "3 cos y_0 / (y_0^2 - 3 + (y_0^2 + 3) cos y_0)"]
def UnitDistanceDensity5DBesselOptimumBound : Prop :=
  unitDistanceSupremeDensity ≤ besselDualOpt

theorem unitDistanceDensity5DBesselOptimumBound_proved :
    UnitDistanceDensity5DBesselOptimumBound :=
  unitDistanceSupremeDensity_le_besselDualOpt

/-- **Strict 11-Digit Rational Upper Bound `m₁(ℝ⁵) < 2111724251 / 50000000000 = 0.04223448502`**:
The supreme centered-cube upper density of Lebesgue-measurable unit-distance-avoiding subsets of
`ℝ⁵` is strictly below `2111724251 / 50000000000` (`< 42234949 / 1000000000 = 0.042234949`,
strictly improving Davies's October 2026 bound). -/
@[open_question, search_keys "unit-distance-avoiding density R^5" "2111724251/50000000000" "0.042234949" "Davies 2610.12301"]
def UnitDistanceDensity5DBelow2111724251Div50000000000 : Prop :=
  unitDistanceSupremeDensity < 2111724251 / 50000000000

theorem unitDistanceDensity5DBelow2111724251Div50000000000_proved :
    UnitDistanceDensity5DBelow2111724251Div50000000000 :=
  unitDistanceSupremeDensity_lt_2111724251_div_50000000000

/-- **Twenty-Four-Color Measurable Chromatic Number of `ℝ⁵` (`χ_m(ℝ⁵) ≥ 24`)**:
Every finite cover of `ℝ⁵` by `k` Lebesgue-measurable unit-distance-avoiding sets satisfies
`24 ≤ k` (and `24 ≤ measurableChromaticNumber`). -/
@[open_question, search_keys "measurable chromatic number of R^5" "chi_m(R^5) >= 24" "chromatic number of R^5 at least 24"]
def MeasurableChromaticNumber5DAtLeastTwentyFour : Prop :=
  ∀ (k : ℕ) (C : Fin k → Set Space5),
    (∀ i : Fin k, MeasureTheory.NullMeasurableSet (C i) MeasureTheory.volume) →
    (∀ i : Fin k, IsUnitDistanceAvoiding (C i)) →
    (⋃ i : Fin k, C i) = Set.univ →
    24 ≤ k

theorem measurableChromaticNumber5DAtLeastTwentyFour_proved :
    MeasurableChromaticNumber5DAtLeastTwentyFour :=
  fun _ C hC_meas hC_avoid hC_cover =>
    measurable_unitDistanceAvoiding_cover_twentyFour_le C hC_meas hC_avoid hC_cover

/-- **Exact Minimax Bessel Barrier for 5D Radial-Derivative and Cut-Augmented Spectral Duals**:
`besselDualOpt` (`> 4223448501 / 100000000000 > 1 / 24`) is the exact minimum objective value across
all cut-augmented 5D spectral dual certificates whose cuts have nonnegative expectation under the
positive-semidefinite correlation kernel `dualCorrKernel` (encompassing all arbitrary-arity `DNN`
SDP cuts, all `m ≤ 4` integer hypermetric cuts, all odd alternating chains, all 3-point avoiding
Boolean quadric polytope cuts, and all centered 5D regular-polytope spherical shells). -/
@[open_question, search_keys "Bessel dual barrier unit-distance-avoiding R^5" "Bachoc Passuello Thiery hypermetric barrier R^5" "DeCorte Oliveira Vallentin DNN barrier"]
def CutAugmentedSpectralDual5DBarrierAtBesselOptimum : Prop :=
  IsLeast
    {B : ℝ | ∃ (c5 c3 cCos : ℝ) (cuts : List AvoidingCut5D),
      (∀ C ∈ cuts, 0 ≤ C.dualExpectation) ∧
      1 ≤ B + c5 + c3 + cCos - (cuts.map fun C => C.weight * C.response 0).sum ∧
      ∀ t : ℝ, 0 < t →
        0 ≤ B + c5 * omega5 t + c3 * Real.sinc t + cCos * Real.cos t -
          (cuts.map fun C => C.weight * C.response t).sum}
    besselDualOpt

theorem cutAugmentedSpectralDual5DBarrierAtBesselOptimum_proved :
    CutAugmentedSpectralDual5DBarrierAtBesselOptimum :=
  isLeast_generalCutDual_besselDualOpt

/-! ## Open next questions in the vein -/

/-- **Crossing the Twenty-Five-Coloring Density Threshold `m₁(ℝ⁵) < 1 / 24`**:
Does the supreme centered-cube upper density of Lebesgue-measurable unit-distance-avoiding sets in
`ℝ⁵` satisfy `m₁(ℝ⁵) < 1 / 24` (`≈ 0.0416667`), which by Davies's measurable chromatic theorem
(`χ(ℚ⁵) = χ(ℝ⁵) = χ_m(ℝ⁵)`, `arXiv:2610.12301`) would prove `χ(ℝ⁵) ≥ 25`? Note that by
`CutAugmentedSpectralDual5DBarrierAtBesselOptimum`, crossing `B₅* ≈ 0.042234485` requires `m ≥ 5`
polyhedral facets violating `dualCorrKernel` (such as off-origin `5`-point or `6`-point unit-simplex
cliques) or higher-order tensor constraints beyond `DNN` + `BQP₃` + `4`-hypermetrics. -/
@[open_question, search_keys "chromatic number of R^5" "m_1(R^5) < 1/24" "chi(R^5) >= 25"]
def UnitDistanceDensity5DStrictlyBelowOneTwentyFourth : Prop :=
  unitDistanceSupremeDensity < 1 / 24

/-- **Closing the Gap Toward Five-Dimensional `D₅`-Lattice Packing Lower Bounds (`m₁(ℝ⁵) ≤ 1 / 32`)**:
Half-radius open balls centered at the `D₅` checkerboard lattice achieve unit-distance-avoiding
density `π² / (480 √2) ≈ 0.0145393`, and tortoise-shell / periodic modifications slightly exceed
this value. Does `m₁(ℝ⁵) ≤ 1 / 32` (`= 0.03125`) hold? -/
@[open_question, search_keys "unit-distance-avoiding density R^5" "m_1(R^5) <= 1/32" "D_5 lattice unit-distance avoiding density"]
def UnitDistanceDensity5DAtMostOneThirtySecond : Prop :=
  unitDistanceSupremeDensity ≤ 1 / 32

end TruthMines.UnitDistanceDensity5D
