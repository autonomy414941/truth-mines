module

public import TruthMines.Results.UnitDistanceDensity20D.IntervalSoundness
public import TruthMines.Results.UnitDistanceDensity20D.CertificateData
public import TruthMines.Results.UnitDistanceDensity20D.CertificateOriginBand
public import TruthMines.Results.UnitDistanceDensity20D.CertificateInitialSlopeBand
public import TruthMines.Results.UnitDistanceDensity20D.CertificatePrimaryTroughBand
public import TruthMines.Results.UnitDistanceDensity20D.CertificateSecondaryTroughBand
public import TruthMines.Results.UnitDistanceDensity20D.CertificateTertiaryTroughBand
public import TruthMines.Results.UnitDistanceDensity20D.CertificateQuaternaryTroughBand
public import TruthMines.Results.UnitDistanceDensity20D.CertificateLowerResonanceBand
public import TruthMines.Results.UnitDistanceDensity20D.CertificateLowerMidResonanceBand
public import TruthMines.Results.UnitDistanceDensity20D.CertificateCentralResonanceBand
public import TruthMines.Results.UnitDistanceDensity20D.CertificateUpperMidResonanceBand
public import TruthMines.Results.UnitDistanceDensity20D.CertificateUpperResonanceBand
public import TruthMines.Results.UnitDistanceDensity20D.CertificateLowerTransitionBand
public import TruthMines.Results.UnitDistanceDensity20D.CertificateCentralTransitionBand
public import TruthMines.Results.UnitDistanceDensity20D.CertificateUpperTransitionBand
public import TruthMines.Results.UnitDistanceDensity20D.CertificateNearAsymptoticBand
public import TruthMines.Results.UnitDistanceDensity20D.CertificateFarAsymptoticBand

/-!
# Unconditional `1433 / 1000000000 = 0.000001433` Upper Bound on `m₁(ℝ²⁰)` and `χ_m(ℝ²⁰) ≥ 697837`

Combines the 20D torus Parseval identity, nine-rung even-dimensional radial-derivative ladder
(`omega20 → omega18 → omega16 → omega14 → omega12 → omega10 → omega8 → omega6 → omega4 → besselJ 2`),
planar integer hypermetric positivity (`unitDistanceSupremeDensity_le_of_dualProfile`), `2^37`-scale
fixed-point positive-Horner and Hankel `M = 3` soundness (`IntervalSoundness.unitDistanceSupremeDensity_le_of_covered`),
and the kernel-checked rational hypermetric certificate (`cert20DGlobal_valid` and the sixteen
frequency-band chain theorems covering `[1, 1600]`) to prove unconditionally:

* `unitDistanceSupremeDensity ≤ 1433 / 1000000000` (`= 0.000001433`),
* `unitDistanceSupremeDensity < 1 / 697836` (`≈ 0.00000143300145`),
* `upperCubeDensity A ≤ 1433 / 1000000000` for every Lebesgue-measurable unit-distance-avoiding set
  `A ⊆ ℝ²⁰`,
* strict improvements over Carson Crocker's October 18, 2026 unformalized Zenodo bound
  `3589859 / 2500000000000 = 0.0000014359436` (`cert_R20.json`, verified only by heuristic checkers
  A and B) and James Davies's October 8, 2026 record `15393277 / 10000000000000 = 0.0000015393277`, and
* `697837 ≤ measurableChromaticNumber` (`χ_m(ℝ²⁰) ≥ 697837`, raising the measurable chromatic number
  lower bound in dimension `d = 20` by `+1430` colors over Crocker's `≥ 696407` and `+48202` colors
  over Davies's `≥ 649635`).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity20D

open MeasureTheory

private theorem cert20DGlobal_covered_nonneg :
    ∀ {t : ℝ}, (65536 : ℝ) / 65536 ≤ t →
      t < (((cert20DGlobal.sTail * cert20DGlobal.sTail) * 65536 : Nat) : ℝ) / 65536 →
        0 ≤ cert20DGlobal.toDualProfile t :=
  glue_band_nonneg
    (checkBandChain20D_sound cert20DGlobal_valid 65536 994118 certOriginBandSteps certOriginBand_valid)
    (glue_band_nonneg
    (checkBandChain20D_sound cert20DGlobal_valid 994118 1445552 certInitialSlopeBandSteps certInitialSlopeBand_valid)
    (glue_band_nonneg
    (checkBandChain20D_sound cert20DGlobal_valid 1445552 2288186 certPrimaryTroughBandSteps certPrimaryTroughBand_valid)
    (glue_band_nonneg
    (checkBandChain20D_sound cert20DGlobal_valid 2288186 4864444 certSecondaryTroughBandSteps certSecondaryTroughBand_valid)
    (glue_band_nonneg
    (checkBandChain20D_sound cert20DGlobal_valid 4864444 9624598 certTertiaryTroughBandSteps certTertiaryTroughBand_valid)
    (glue_band_nonneg
    (checkBandChain20D_sound cert20DGlobal_valid 9624598 15166746 certQuaternaryTroughBandSteps certQuaternaryTroughBand_valid)
    (glue_band_nonneg
    (checkBandChain20D_sound cert20DGlobal_valid 15166746 20751582 certLowerResonanceBandSteps certLowerResonanceBand_valid)
    (glue_band_nonneg
    (checkBandChain20D_sound cert20DGlobal_valid 20751582 29239782 certLowerMidResonanceBandSteps certLowerMidResonanceBand_valid)
    (glue_band_nonneg
    (checkBandChain20D_sound cert20DGlobal_valid 29239782 38622404 certCentralResonanceBandSteps certCentralResonanceBand_valid)
    (glue_band_nonneg
    (checkBandChain20D_sound cert20DGlobal_valid 38622404 47279206 certUpperMidResonanceBandSteps certUpperMidResonanceBand_valid)
    (glue_band_nonneg
    (checkBandChain20D_sound cert20DGlobal_valid 47279206 55192862 certUpperResonanceBandSteps certUpperResonanceBand_valid)
    (glue_band_nonneg
    (checkBandChain20D_sound cert20DGlobal_valid 55192862 63411758 certLowerTransitionBandSteps certLowerTransitionBand_valid)
    (glue_band_nonneg
    (checkBandChain20D_sound cert20DGlobal_valid 63411758 72352918 certCentralTransitionBandSteps certCentralTransitionBand_valid)
    (glue_band_nonneg
    (checkBandChain20D_sound cert20DGlobal_valid 72352918 81828260 certUpperTransitionBandSteps certUpperTransitionBand_valid)
    (glue_band_nonneg
    (checkBandChain20D_sound cert20DGlobal_valid 81828260 92343004 certNearAsymptoticBandSteps certNearAsymptoticBand_valid)
    ((checkBandChain20D_sound cert20DGlobal_valid 92343004 104857600 certFarAsymptoticBandSteps certFarAsymptoticBand_valid))))))))))))))))

/-- **Main Supreme Upper Density Theorem in `ℝ²⁰` (`m₁(ℝ²⁰) ≤ 1433 / 1000000000 = 0.000001433`)**:
The supremum `unitDistanceSupremeDensity` of centered-cube upper densities over all
Lebesgue-measurable unit-distance-avoiding subsets of `ℝ²⁰` is unconditionally at most
`1433 / 1000000000`. -/
theorem unitDistanceSupremeDensity_le_1433_div_1000000000 :
    unitDistanceSupremeDensity ≤ (1433 : ℝ) / 1000000000 := by
  have hraw := unitDistanceSupremeDensity_le_of_covered
    cert20DGlobal_valid cert20DGlobal_covered_nonneg
  have hval : ((cert20DGlobal.bBoundNum : ℝ) / (W_DEN : ℝ)) = (1433 : ℝ) / 1000000000 := by
    unfold cert20DGlobal W_DEN
    norm_num
  rwa [hval] at hraw

/-- **Strict `1 / 697836` Upper Bound on `m₁(ℝ²⁰)` (`m₁(ℝ²⁰) < 1 / 697836`)**. -/
theorem unitDistanceSupremeDensity_lt_one_div_697836 :
    unitDistanceSupremeDensity < (1 : ℝ) / 697836 :=
  lt_of_le_of_lt unitDistanceSupremeDensity_le_1433_div_1000000000 (by norm_num)

/-- **Strict Improvement over Carson Crocker's October 18, 2026 Bound (`0.0000014359436`)**. -/
theorem unitDistanceSupremeDensity_lt_crocker :
    unitDistanceSupremeDensity < (3589859 : ℝ) / 2500000000000 :=
  lt_of_le_of_lt unitDistanceSupremeDensity_le_1433_div_1000000000 (by norm_num)

/-- **Strict Improvement over James Davies's October 8, 2026 Record (`0.0000015393277`)**. -/
theorem unitDistanceSupremeDensity_lt_davies :
    unitDistanceSupremeDensity < (15393277 : ℝ) / 10000000000000 :=
  lt_of_le_of_lt unitDistanceSupremeDensity_le_1433_div_1000000000 (by norm_num)

/-- **Pointwise Measurable Set Upper Density Bound `1433 / 1000000000 = 0.000001433` in `ℝ²⁰`**:
Every Lebesgue-measurable (`NullMeasurableSet · volume`) subset `A ⊆ ℝ²⁰` avoiding Euclidean
distance `1` has centered-cube upper density at most `1433 / 1000000000`. -/
theorem upperCubeDensity_le_1433_div_1000000000 {A : Set Space20}
    (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ (1433 : ℝ) / 1000000000 := by
  have hraw := upperCubeDensity_le_of_covered
    cert20DGlobal_valid cert20DGlobal_covered_nonneg hA_meas hA_avoid
  have hval : ((cert20DGlobal.bBoundNum : ℝ) / (W_DEN : ℝ)) = (1433 : ℝ) / 1000000000 := by
    unfold cert20DGlobal W_DEN
    norm_num
  rwa [hval] at hraw

/-- **No Lebesgue-Measurable `k`-Coloring of `ℝ²⁰` Avoids Unit Distance for `k < 697837`**. -/
theorem not_exists_measurableUnitDistanceColoring_of_lt_697837 {k : ℕ} (hk : k < 697837) :
    ¬ ∃ c : Space20 → Fin k, IsMeasurableUnitDistanceColoring k c := by
  rintro ⟨c, hc⟩
  have hge := TruthMines.Core.Geometry.EuclideanPeriodization.card_ge_of_measurable_coloring (d := 20) (m := 697836) hc
    unitDistanceSupremeDensity_le_1433_div_1000000000
    (by norm_num : (0 : ℝ) ≤ (1433 : ℝ) / 1000000000)
    (by norm_num : ((697836 : ℕ) : ℝ) * ((1433 : ℝ) / 1000000000) < 1)
  omega

/-- **Main Measurable Chromatic Number Lower Bound (`χ_m(ℝ²⁰) ≥ 697837`)**:
Every Lebesgue-measurable unit-distance-avoiding coloring of `ℝ²⁰` requires at least `697837` colors. -/
theorem measurableChromaticNumber_ge_697837 :
    697837 ≤ measurableChromaticNumber := by
  exact TruthMines.Core.Geometry.EuclideanPeriodization.measurableChromaticNumber_ge_of_supreme_le (d := 20) (m := 697836)
    unitDistanceSupremeDensity_le_1433_div_1000000000
    (by norm_num : (0 : ℝ) ≤ (1433 : ℝ) / 1000000000)
    (by norm_num : ((697836 : ℕ) : ℝ) * ((1433 : ℝ) / 1000000000) < 1)

end TruthMines.UnitDistanceDensity20D
