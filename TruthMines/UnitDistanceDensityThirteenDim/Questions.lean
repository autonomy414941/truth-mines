import TruthMines.Frontier
import TruthMines.UnitDistanceDensityThirteenDim.BesselDualBarrier

/-!
# Named Questions and Frontier for 13D Unit-Distance-Avoiding Density, Chromatic Number, and Hypermetrics

Registers in `#frontier`:
1. The exact closed-form non-consecutive three-Bessel-root upper bound
   `unitDistanceSupremeDensity ≤ besselDualOpt`
   (`m₁(ℝ¹³) ≤ B₁₃* = 0.0001780847125519510278...`, governed by the non-consecutive root triple
   `(z₁, z₂, z₅)` of `Ω₁₅`),
2. The certified rational world-record upper bound
   `unitDistanceSupremeDensity < 890424 / 5000000000`
   (`= 0.0001780848 < 178119 / 1000178119 ≈ 0.00017808727927`, strictly improving James Davies's
   October 8, 2026 bound, `arXiv:2610.12301v1`, Table 1),
3. The first formal proof of the measurable chromatic number lower bound
   `5616 ≤ measurableChromaticNumber` (`χ_m(ℝ¹³) ≥ 5616`),
4. The unconditional resolution of Carson Crocker's October 2026 `d = 13` hypermetric-insensitivity
   problem (`doi:10.5281/zenodo.23452776`, `LIMITATIONS.md` §6): `besselDualOpt` is the exact
   minimum objective across all radial + arbitrary-arity pure planar integer hypermetric duals,
together with open follow-up questions (`m₁(ℝ¹³) < 1 / 5616` for `χ_m(ℝ¹³) ≥ 5617`, and
`m₁(ℝ¹³) ≤ 1 / 20000` toward the `P₁₃ₐ` / `Λ₁₃` half-radius ball-packing lower bound).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensityThirteenDim

/-! ## Settled questions -/

/-- **Closed-Form Non-Consecutive Three-Bessel-Root Upper Bound on `m₁(ℝ¹³)` (`unitDistanceSupremeDensity ≤ B₁₃*`)**:
The supreme centered-cube upper density of Lebesgue-measurable unit-distance-avoiding subsets of
`ℝ¹³` is at most `besselDualOpt` (`B₁₃* ≈ 0.00017808471255`), governed by the non-consecutive
positive zeros `firstBesselRoot`, `secondBesselRoot`, and `fifthBesselRoot` of `Ω₁₅` (skipping
`thirdBesselRoot` and `fourthBesselRoot`). -/
@[open_question, search_keys "unit-distance-avoiding sets R^13 upper density" "m_1(R^13)" "besselDualOpt" "0.0001780848"]
def UnitDistanceDensityThirteenDimBesselOptimumBound : Prop :=
  unitDistanceSupremeDensity ≤ besselDualOpt

theorem unitDistanceDensityThirteenDimBesselOptimumBound_proved :
    UnitDistanceDensityThirteenDimBesselOptimumBound :=
  unitDistanceSupremeDensity_le_besselDualOpt

/-- **Certified Rational World-Record Upper Bound `m₁(ℝ¹³) < 890424 / 5000000000 = 0.0001780848`**:
The supreme centered-cube upper density of Lebesgue-measurable unit-distance-avoiding subsets of
`ℝ¹³` is strictly below `890424 / 5000000000` (`< 178119 / 1000178119 ≈ 0.00017808727927`, strictly
improving James Davies's October 2026 bound, `arXiv:2610.12301v1`, Table 1). -/
@[open_question, search_keys "unit-distance-avoiding density R^13" "890424/5000000000" "178119/1000178119" "Davies 2610.12301"]
def UnitDistanceDensityThirteenDimBelowRationalRecord : Prop :=
  unitDistanceSupremeDensity < (890424 : ℝ) / 5000000000

theorem unitDistanceDensityThirteenDimBelowRationalRecord_proved :
    UnitDistanceDensityThirteenDimBelowRationalRecord :=
  unitDistanceSupremeDensity_lt_rational

/-- **Unconditional Measurable Chromatic Number Lower Bound `χ_m(ℝ¹³) ≥ 5616`**:
Every proper Lebesgue-measurable unit-distance-avoiding coloring of thirteen-dimensional Euclidean
space requires at least `5616` colors. -/
@[open_question, search_keys "measurable chromatic number of R^13" "chi_m(R^13) >= 5616" "Hadwiger-Nelson 13D"]
def MeasurableChromaticNumberThirteenDimAtLeastFiveThousandSixHundredSixteen : Prop :=
  5616 ≤ measurableChromaticNumber

theorem measurableChromaticNumberThirteenDimAtLeastFiveThousandSixHundredSixteen_proved :
    MeasurableChromaticNumberThirteenDimAtLeastFiveThousandSixHundredSixteen :=
  measurableChromaticNumber_ge_five_thousand_six_hundred_sixteen

/-- **All-Arity Pure Hypermetric Insensitivity at `d = 13` (Resolution of Crocker 2026)**:
`besselDualOpt` (`> 1780847 / 10¹⁰ > 1 / 5616`) is the exact minimum objective value across all
thirteen-dimensional radial-derivative dual profiles augmented by arbitrary finite lists of pure
planar integer hypermetric cuts (`∑ i, C.b i = 1`, of arbitrary arity `C.arity : ℕ`). -/
@[open_question, search_keys "Crocker 2026 hypermetric conjecture d=13" "Bessel dual barrier R^13" "Bachoc Passuello Thiery hypermetric R^13"]
def AllArityHypermetricInsensitivityThirteenDim : Prop :=
  IsLeast
    {B : ℝ | ∃ (cThirteen cEleven cNine cSeven cFive cThree cCos : ℝ)
        (cuts : List PlanarHypermetricCut),
      (∀ C ∈ cuts, (∑ i : Fin C.arity, C.b i) = 1) ∧
      1 ≤ dualProfile B cThirteen cEleven cNine cSeven cFive cThree cCos cuts 0 ∧
      ∀ t : ℝ, 0 < t →
        0 ≤ dualProfile B cThirteen cEleven cNine cSeven cFive cThree cCos cuts t}
    besselDualOpt

theorem allArityHypermetricInsensitivityThirteenDim_proved :
    AllArityHypermetricInsensitivityThirteenDim :=
  isLeast_pureHypermetricDual_besselDualOpt

/-! ## Open next questions in the vein -/

/-- **Crossing the `5617`-Coloring Measurable Density Threshold `m₁(ℝ¹³) < 1 / 5616`**:
Does the supreme centered-cube upper density of Lebesgue-measurable unit-distance-avoiding sets in
`ℝ¹³` satisfy `m₁(ℝ¹³) < 1 / 5616` (`≈ 0.00017806267806`), which by Davies's measurable chromatic
theorem (`χ(ℚ¹³) = χ(ℝ¹³) = χ_m(ℝ¹³)`, `arXiv:2610.12301`) would prove `χ(ℝ¹³) ≥ 5617`? By
`AllArityHypermetricInsensitivityThirteenDim` and the DNN / `BQP₃` / kissing-shell barriers in
`BesselDualBarrier.lean`, crossing `B₁₃* ≈ 0.00017808471255` requires non-pure-hypermetric `m ≥ 4`
polyhedral facets or higher-order tensor constraints violating `dualNormCorr`. -/
@[open_question, search_keys "measurable chromatic number of R^13" "m_1(R^13) < 1/5616" "chi(R^13) >= 5617"]
def UnitDistanceDensityThirteenDimStrictlyBelowOneDivFiveThousandSixHundredSixteen : Prop :=
  unitDistanceSupremeDensity < 1 / 5616

/-- **Closing the Gap Toward the `P₁₃ₐ` / `Λ₁₃` Half-Radius Ball-Packing Lower Bound (`m₁(ℝ¹³) ≤ 1 / 20000`)**:
Placing open balls of radius `1 / 2` at twice a minimal-distance-`1` copy of the thirteen-dimensional
Lee–Conway–Sloane packing `P₁₃ₐ` (center density `δ = 3 / 64`, slightly denser than the laminated
lattice `Λ₁₃` with `δ = √2 / 32`) achieves unit-distance-avoiding density
`2⁻¹³ Δ₁₃(P₁₃ₐ) = 3 π⁶ / 553512960 ≈ 0.0000052095`. Does `m₁(ℝ¹³) ≤ 1 / 20000` (`= 0.00005`) hold? -/
@[open_question, search_keys "P_13a Lambda_13 sphere packing R^13" "m_1(R^13) <= 1/20000" "measurable independence ratio R^13"]
def UnitDistanceDensityThirteenDimAtMostOneDivTwentyThousand : Prop :=
  unitDistanceSupremeDensity ≤ 1 / 20000

end TruthMines.UnitDistanceDensityThirteenDim
