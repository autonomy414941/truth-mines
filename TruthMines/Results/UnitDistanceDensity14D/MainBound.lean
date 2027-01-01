module

public import TruthMines.Results.UnitDistanceDensity14D.IntervalSoundness
public import TruthMines.Results.UnitDistanceDensity14D.CertificateData
public import TruthMines.Results.UnitDistanceDensity14D.CertificateOriginBand
public import TruthMines.Results.UnitDistanceDensity14D.CertificateInitialSlopeBand
public import TruthMines.Results.UnitDistanceDensity14D.CertificatePrimaryTroughBand
public import TruthMines.Results.UnitDistanceDensity14D.CertificateSecondaryTroughBand
public import TruthMines.Results.UnitDistanceDensity14D.CertificateTertiaryTroughBand
public import TruthMines.Results.UnitDistanceDensity14D.CertificateLowerResonanceBand
public import TruthMines.Results.UnitDistanceDensity14D.CertificateCentralResonanceBand
public import TruthMines.Results.UnitDistanceDensity14D.CertificateUpperResonanceBand
public import TruthMines.Results.UnitDistanceDensity14D.CertificateLowerTransitionBand
public import TruthMines.Results.UnitDistanceDensity14D.CertificateUpperTransitionBand
public import TruthMines.Results.UnitDistanceDensity14D.CertificateNearAsymptoticBand
public import TruthMines.Results.UnitDistanceDensity14D.CertificateFarAsymptoticBand

/-!
# Unconditional `19 / 250000 = 0.000076` Upper Bound on `m₁(ℝ¹⁴)` and `χ_m(ℝ¹⁴) ≥ 13158`

Combines the 14D torus Parseval identity, six-rung even-dimensional radial-derivative ladder
(`omega14 → omega12 → omega10 → omega8 → omega6 → omega4 → besselJ 2`), planar integer hypermetric
positivity (`unitDistanceSupremeDensity_le_of_dualProfile`), fixed-point positive-Horner and
Hankel `M = 3` soundness (`IntervalSoundness.unitDistanceSupremeDensity_le_of_covered`), and the
kernel-checked rational hypermetric certificate (`cert14DGlobal_valid` and the twelve frequency-band
chain theorems covering `[1, 3136]`) to prove unconditionally:

* `unitDistanceSupremeDensity ≤ 19 / 250000` (`= 0.000076`),
* `unitDistanceSupremeDensity < 1 / 13157` (`≈ 0.000076005168`),
* `upperCubeDensity A ≤ 19 / 250000` for every Lebesgue-measurable unit-distance-avoiding set
  `A ⊆ ℝ¹⁴`,
* strict improvements over Carson Crocker's October 18, 2026 unformalized Arb/Zenodo record
  `190506553 / 2500000000000 = 0.0000762026212` and James Davies's October 8, 2026 record
  `78820187 / 1000000000000 = 0.000078820187`, and
* `13158 ≤ measurableChromaticNumber` (`χ_m(ℝ¹⁴) ≥ 13158`, raising the measurable chromatic number
  lower bound in dimension 14 by `+35` colors over Crocker's `≥ 13123`, `+470` colors over Davies's
  `≥ 12688`, and `+12583` colors over Bachoc–Passuello–Thiery's `≥ 575`).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity14D

open MeasureTheory

private theorem cert14DGlobal_covered_nonneg :
    ∀ {t : ℝ}, (16384 : ℝ) / 16384 ≤ t →
      t < (((cert14DGlobal.sTail * cert14DGlobal.sTail) * 16384 : Nat) : ℝ) / 16384 →
        0 ≤ cert14DGlobal.toDualProfile t :=
  glue_band_nonneg
    (checkBandChain14D_sound cert14DGlobal_valid 16384 207422 certOriginBandSteps certOriginBand_valid)
    (glue_band_nonneg
    (checkBandChain14D_sound cert14DGlobal_valid 207422 242888 certInitialSlopeBandSteps certInitialSlopeBand_valid)
    (glue_band_nonneg
    (checkBandChain14D_sound cert14DGlobal_valid 242888 250884 certPrimaryTroughBandSteps certPrimaryTroughBand_valid)
    (glue_band_nonneg
    (checkBandChain14D_sound cert14DGlobal_valid 250884 670190 certSecondaryTroughBandSteps certSecondaryTroughBand_valid)
    (glue_band_nonneg
    (checkBandChain14D_sound cert14DGlobal_valid 670190 2734286 certTertiaryTroughBandSteps certTertiaryTroughBand_valid)
    (glue_band_nonneg
    (checkBandChain14D_sound cert14DGlobal_valid 2734286 5859576 certLowerResonanceBandSteps certLowerResonanceBand_valid)
    (glue_band_nonneg
    (checkBandChain14D_sound cert14DGlobal_valid 5859576 10002360 certCentralResonanceBandSteps certCentralResonanceBand_valid)
    (glue_band_nonneg
    (checkBandChain14D_sound cert14DGlobal_valid 10002360 14686510 certUpperResonanceBandSteps certUpperResonanceBand_valid)
    (glue_band_nonneg
    (checkBandChain14D_sound cert14DGlobal_valid 14686510 19619204 certLowerTransitionBandSteps certLowerTransitionBand_valid)
    (glue_band_nonneg
    (checkBandChain14D_sound cert14DGlobal_valid 19619204 27558840 certUpperTransitionBandSteps certUpperTransitionBand_valid)
    (glue_band_nonneg
    (checkBandChain14D_sound cert14DGlobal_valid 27558840 38374800 certNearAsymptoticBandSteps certNearAsymptoticBand_valid)
    ((checkBandChain14D_sound cert14DGlobal_valid 38374800 51380224 certFarAsymptoticBandSteps certFarAsymptoticBand_valid))))))))))))

/-- **Main Supreme Upper Density Theorem in `ℝ¹⁴` (`m₁(ℝ¹⁴) ≤ 19 / 250000 = 0.000076`)**:
The supremum `unitDistanceSupremeDensity` of centered-cube upper densities over all
Lebesgue-measurable unit-distance-avoiding subsets of `ℝ¹⁴` is unconditionally at most
`19 / 250000`. -/
theorem unitDistanceSupremeDensity_le_19_div_250000 :
    unitDistanceSupremeDensity ≤ (19 : ℝ) / 250000 := by
  have hraw := unitDistanceSupremeDensity_le_of_covered
    cert14DGlobal_valid cert14DGlobal_covered_nonneg
  have hval : ((cert14DGlobal.bBoundNum : ℝ) / (W_DEN : ℝ)) = (19 : ℝ) / 250000 := by
    unfold cert14DGlobal W_DEN
    norm_num
  rwa [hval] at hraw

/-- **Strict `1 / 13157` Upper Bound on `m₁(ℝ¹⁴)` (`m₁(ℝ¹⁴) < 1 / 13157`)**. -/
theorem unitDistanceSupremeDensity_lt_one_div_13157 :
    unitDistanceSupremeDensity < (1 : ℝ) / 13157 :=
  lt_of_le_of_lt unitDistanceSupremeDensity_le_19_div_250000 (by norm_num)

/-- **Strict Improvement over Carson Crocker's October 18, 2026 Record (`0.0000762026212`)**. -/
theorem unitDistanceSupremeDensity_lt_crocker :
    unitDistanceSupremeDensity < (190506553 : ℝ) / 2500000000000 :=
  lt_of_le_of_lt unitDistanceSupremeDensity_le_19_div_250000 (by norm_num)

/-- **Strict Improvement over James Davies's October 8, 2026 Record (`0.000078820187`)**. -/
theorem unitDistanceSupremeDensity_lt_davies :
    unitDistanceSupremeDensity < (78820187 : ℝ) / 1000000000000 :=
  lt_of_le_of_lt unitDistanceSupremeDensity_le_19_div_250000 (by norm_num)

/-- **Pointwise Measurable Set Upper Density Bound `19 / 250000 = 0.000076` in `ℝ¹⁴`**:
Every Lebesgue-measurable (`NullMeasurableSet · volume`) subset `A ⊆ ℝ¹⁴` avoiding Euclidean
distance `1` has centered-cube upper density at most `19 / 250000`. -/
theorem upperCubeDensity_le_19_div_250000 {A : Set Space14}
    (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ (19 : ℝ) / 250000 := by
  have hraw := upperCubeDensity_le_of_covered
    cert14DGlobal_valid cert14DGlobal_covered_nonneg hA_meas hA_avoid
  have hval : ((cert14DGlobal.bBoundNum : ℝ) / (W_DEN : ℝ)) = (19 : ℝ) / 250000 := by
    unfold cert14DGlobal W_DEN
    norm_num
  rwa [hval] at hraw

/-- **No Lebesgue-Measurable `k`-Coloring of `ℝ¹⁴` Avoids Unit Distance for `k < 13158`**. -/
theorem not_exists_measurableUnitDistanceColoring_of_lt_13158 {k : ℕ} (hk : k < 13158) :
    ¬ ∃ c : Space14 → Fin k, IsMeasurableUnitDistanceColoring k c := by
  rintro ⟨c, hc⟩
  have hge := TruthMines.Core.Geometry.EuclideanPeriodization.card_ge_of_measurable_coloring (d := 14) (m := 13157) hc
    unitDistanceSupremeDensity_le_19_div_250000
    (by norm_num : (0 : ℝ) ≤ (19 : ℝ) / 250000)
    (by norm_num : ((13157 : ℕ) : ℝ) * ((19 : ℝ) / 250000) < 1)
  omega

/-- **Main Measurable Chromatic Number Lower Bound (`χ_m(ℝ¹⁴) ≥ 13158`)**:
Every Lebesgue-measurable unit-distance-avoiding coloring of `ℝ¹⁴` requires at least `13158` colors. -/
theorem measurableChromaticNumber_ge_13158 :
    13158 ≤ measurableChromaticNumber := by
  exact TruthMines.Core.Geometry.EuclideanPeriodization.measurableChromaticNumber_ge_of_supreme_le (d := 14) (m := 13157)
    unitDistanceSupremeDensity_le_19_div_250000
    (by norm_num : (0 : ℝ) ≤ (19 : ℝ) / 250000)
    (by norm_num : ((13157 : ℕ) : ℝ) * ((19 : ℝ) / 250000) < 1)

end TruthMines.UnitDistanceDensity14D
