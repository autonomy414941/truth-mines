module

public import TruthMines.Results.UnitDistanceDensity24D.IntervalSoundness
public import TruthMines.Results.UnitDistanceDensity24D.CertificateData
public import TruthMines.Results.UnitDistanceDensity24D.CertificateOriginBand
public import TruthMines.Results.UnitDistanceDensity24D.CertificateInitialSlopeBand
public import TruthMines.Results.UnitDistanceDensity24D.CertificatePrimaryTroughBand
public import TruthMines.Results.UnitDistanceDensity24D.CertificateSecondaryTroughBand
public import TruthMines.Results.UnitDistanceDensity24D.CertificateTertiaryTroughBand
public import TruthMines.Results.UnitDistanceDensity24D.CertificateQuaternaryTroughBand
public import TruthMines.Results.UnitDistanceDensity24D.CertificateLowerResonanceBand
public import TruthMines.Results.UnitDistanceDensity24D.CertificateLowerMidResonanceBand
public import TruthMines.Results.UnitDistanceDensity24D.CertificateCentralResonanceBand
public import TruthMines.Results.UnitDistanceDensity24D.CertificateUpperMidResonanceBand
public import TruthMines.Results.UnitDistanceDensity24D.CertificateUpperResonanceBand
public import TruthMines.Results.UnitDistanceDensity24D.CertificateLowerTransitionBand
public import TruthMines.Results.UnitDistanceDensity24D.CertificateCentralTransitionBand
public import TruthMines.Results.UnitDistanceDensity24D.CertificateUpperTransitionBand
public import TruthMines.Results.UnitDistanceDensity24D.CertificateNearAsymptoticBand
public import TruthMines.Results.UnitDistanceDensity24D.CertificateFarAsymptoticBand

/-!
# Unconditional `23 / 250000000 = 0.000000092` Upper Bound on `m₁(ℝ²⁴)` and `χ_m(ℝ²⁴) ≥ 10869566`

Establishes in pure-kernel Lean 4 (`decide +kernel`) for the 24-dimensional Leech lattice dimension:
* `unitDistanceSupremeDensity ≤ 23 / 250000000` (`= 0.000000092`),
* `unitDistanceSupremeDensity < 1 / 10869565`,
* strict improvement over James Davies's October 8, 2026 record `9.5102091 × 10⁻⁸` (`arXiv:2610.12301`),
* `10869566 ≤ measurableChromaticNumber` (`χ_m(ℝ²⁴) ≥ 10,869,566`, improving Davies's `≥ 10,515,016` by `+354,550` colors).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity24D

open MeasureTheory

private theorem cert24DGlobal_covered_nonneg :
    ∀ {t : ℝ}, (32768 : ℝ) / 65536 ≤ t →
      t < (((cert24DGlobal.sTail * cert24DGlobal.sTail) * 65536 : Nat) : ℝ) / 65536 →
        0 ≤ cert24DGlobal.toDualProfile t :=
  (glue_band_nonneg
    (checkBandChain24D_sound cert24DGlobal_valid 32768 1377314 certOriginBandSteps certOriginBand_valid)
    (glue_band_nonneg
    (checkBandChain24D_sound cert24DGlobal_valid 1377314 1606068 certInitialSlopeBandSteps certInitialSlopeBand_valid)
    (glue_band_nonneg
    (checkBandChain24D_sound cert24DGlobal_valid 1606068 1787786 certPrimaryTroughBandSteps certPrimaryTroughBand_valid)
    (glue_band_nonneg
    (checkBandChain24D_sound cert24DGlobal_valid 1787786 1888124 certSecondaryTroughBandSteps certSecondaryTroughBand_valid)
    (glue_band_nonneg
    (checkBandChain24D_sound cert24DGlobal_valid 1888124 2512420 certTertiaryTroughBandSteps certTertiaryTroughBand_valid)
    (glue_band_nonneg
    (checkBandChain24D_sound cert24DGlobal_valid 2512420 2978404 certQuaternaryTroughBandSteps certQuaternaryTroughBand_valid)
    (glue_band_nonneg
    (checkBandChain24D_sound cert24DGlobal_valid 2978404 4042774 certLowerResonanceBandSteps certLowerResonanceBand_valid)
    (glue_band_nonneg
    (checkBandChain24D_sound cert24DGlobal_valid 4042774 5388328 certLowerMidResonanceBandSteps certLowerMidResonanceBand_valid)
    (glue_band_nonneg
    (checkBandChain24D_sound cert24DGlobal_valid 5388328 6550538 certCentralResonanceBandSteps certCentralResonanceBand_valid)
    (glue_band_nonneg
    (checkBandChain24D_sound cert24DGlobal_valid 6550538 8049170 certUpperMidResonanceBandSteps certUpperMidResonanceBand_valid)
    (glue_band_nonneg
    (checkBandChain24D_sound cert24DGlobal_valid 8049170 10210684 certUpperResonanceBandSteps certUpperResonanceBand_valid)
    (glue_band_nonneg
    (checkBandChain24D_sound cert24DGlobal_valid 10210684 13238790 certLowerTransitionBandSteps certLowerTransitionBand_valid)
    (glue_band_nonneg
    (checkBandChain24D_sound cert24DGlobal_valid 13238790 16960562 certCentralTransitionBandSteps certCentralTransitionBand_valid)
    (glue_band_nonneg
    (checkBandChain24D_sound cert24DGlobal_valid 16960562 21204264 certUpperTransitionBandSteps certUpperTransitionBand_valid)
    (glue_band_nonneg
    (checkBandChain24D_sound cert24DGlobal_valid 21204264 25963484 certNearAsymptoticBandSteps certNearAsymptoticBand_valid)
    (checkBandChain24D_sound cert24DGlobal_valid 25963484 31719424 certFarAsymptoticBandSteps certFarAsymptoticBand_valid))))))))))))))))

/-- **Main Supreme Upper Density Theorem in `ℝ²⁴` (`m₁(ℝ²⁴) ≤ 23 / 250000000 = 0.000000092`)**. -/
theorem unitDistanceSupremeDensity_le_23_div_250000000 :
    unitDistanceSupremeDensity ≤ (23 : ℝ) / 250000000 := by
  have hraw := unitDistanceSupremeDensity_le_of_covered
    cert24DGlobal_valid cert24DGlobal_covered_nonneg
  have hval : ((cert24DGlobal.bBoundNum : ℝ) / (W_DEN : ℝ)) = (23 : ℝ) / 250000000 := by
    unfold cert24DGlobal W_DEN
    norm_num
  rwa [hval] at hraw

/-- **Strict `1 / 10869565` Upper Bound on `m₁(ℝ²⁴)` (`m₁(ℝ²⁴) < 1 / 10869565`)**. -/
theorem unitDistanceSupremeDensity_lt_one_div_10869565 :
    unitDistanceSupremeDensity < (1 : ℝ) / 10869565 :=
  lt_of_le_of_lt unitDistanceSupremeDensity_le_23_div_250000000 (by norm_num)

/-- **Strict Improvement over James Davies's October 8, 2026 Record (`9.5102091 × 10⁻⁸`)**. -/
theorem unitDistanceSupremeDensity_lt_davies :
    unitDistanceSupremeDensity < (95102091 : ℝ) / 1000000000000000 :=
  lt_of_le_of_lt unitDistanceSupremeDensity_le_23_div_250000000 (by norm_num)

/-- **Pointwise Measurable Set Upper Density Bound `23 / 250000000 = 0.000000092` in `ℝ²⁴`**. -/
theorem upperCubeDensity_le_23_div_250000000 {A : Set Space24}
    (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ (23 : ℝ) / 250000000 := by
  have hraw := upperCubeDensity_le_of_covered
    cert24DGlobal_valid cert24DGlobal_covered_nonneg hA_meas hA_avoid
  have hval : ((cert24DGlobal.bBoundNum : ℝ) / (W_DEN : ℝ)) = (23 : ℝ) / 250000000 := by
    unfold cert24DGlobal W_DEN
    norm_num
  rwa [hval] at hraw

/-- **No Lebesgue-Measurable `k`-Coloring of `ℝ²⁴` Avoids Unit Distance for `k < 10869566`**. -/
theorem not_exists_measurableUnitDistanceColoring_of_lt_10869566 {k : ℕ} (hk : k < 10869566) :
    ¬ ∃ c : Space24 → Fin k, IsMeasurableUnitDistanceColoring k c := by
  rintro ⟨c, hc⟩
  have hge := TruthMines.Core.Geometry.EuclideanPeriodization.card_ge_of_measurable_coloring (d := 24) (m := 10869565) hc
    unitDistanceSupremeDensity_le_23_div_250000000
    (by norm_num : (0 : ℝ) ≤ (23 : ℝ) / 250000000)
    (by norm_num : ((10869565 : ℕ) : ℝ) * ((23 : ℝ) / 250000000) < 1)
  omega

/-- **Main Measurable Chromatic Number Lower Bound (`χ_m(ℝ²⁴) ≥ 10,869,566`)**. -/
theorem measurableChromaticNumber_ge_10869566 :
    10869566 ≤ measurableChromaticNumber := by
  exact TruthMines.Core.Geometry.EuclideanPeriodization.measurableChromaticNumber_ge_of_supreme_le (d := 24) (m := 10869565)
    unitDistanceSupremeDensity_le_23_div_250000000
    (by norm_num : (0 : ℝ) ≤ (23 : ℝ) / 250000000)
    (by norm_num : ((10869565 : ℕ) : ℝ) * ((23 : ℝ) / 250000000) < 1)

end TruthMines.UnitDistanceDensity24D
