module

public import TruthMines.Results.UnitDistanceDensity16D.IntervalSoundness
public import TruthMines.Results.UnitDistanceDensity16D.CertificateData
public import TruthMines.Results.UnitDistanceDensity16D.CertificateOriginBand
public import TruthMines.Results.UnitDistanceDensity16D.CertificateInitialSlopeBand
public import TruthMines.Results.UnitDistanceDensity16D.CertificatePrimaryTroughBand
public import TruthMines.Results.UnitDistanceDensity16D.CertificateSecondaryTroughBand
public import TruthMines.Results.UnitDistanceDensity16D.CertificateTertiaryTroughBand
public import TruthMines.Results.UnitDistanceDensity16D.CertificateLowerResonanceBand
public import TruthMines.Results.UnitDistanceDensity16D.CertificateCentralResonanceBand
public import TruthMines.Results.UnitDistanceDensity16D.CertificateUpperResonanceBand
public import TruthMines.Results.UnitDistanceDensity16D.CertificateLowerTransitionBand
public import TruthMines.Results.UnitDistanceDensity16D.CertificateUpperTransitionBand
public import TruthMines.Results.UnitDistanceDensity16D.CertificateNearAsymptoticBand
public import TruthMines.Results.UnitDistanceDensity16D.CertificateFarAsymptoticBand

/-!
# Unconditional `111 / 5000000 = 0.0000222` Upper Bound on `m₁(ℝ¹⁶)` and `χ_m(ℝ¹⁶) ≥ 45046`

Combines the 16D torus Parseval identity, seven-rung even-dimensional radial-derivative ladder
(`omega16 → omega14 → omega12 → omega10 → omega8 → omega6 → omega4 → besselJ 2`), planar integer
hypermetric positivity (`unitDistanceSupremeDensity_le_of_dualProfile`), fixed-point positive-Horner
and Hankel `M = 3` soundness (`IntervalSoundness.unitDistanceSupremeDensity_le_of_covered`), and the
kernel-checked rational hypermetric certificate (`cert16DGlobal_valid` and the twelve frequency-band
chain theorems covering `[1, 1296]`) to prove unconditionally:

* `unitDistanceSupremeDensity ≤ 111 / 5000000` (`= 0.0000222`),
* `unitDistanceSupremeDensity < 1 / 45045` (`≈ 0.000022200022`),
* `upperCubeDensity A ≤ 111 / 5000000` for every Lebesgue-measurable unit-distance-avoiding set
  `A ⊆ ℝ¹⁶`,
* strict improvements over Carson Crocker's October 18, 2026 unformalized Arb/Zenodo record
  `223081451 / 10000000000000 = 0.0000223081451` (`cert_R16.json`, Section 4) and James Davies's
  October 8, 2026 record `24066521 / 1000000000000 = 0.000024066521`, and
* `45046 ≤ measurableChromaticNumber` (`χ_m(ℝ¹⁶) ≥ 45046`, crossing the `45000` threshold and
  raising the measurable chromatic number lower bound in the Barnes–Wall lattice dimension `d = 16`
  by `+219` colors over Crocker's `≥ 44827` and `+3494` colors over Davies's `≥ 41552`).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity16D

open MeasureTheory

private theorem cert16DGlobal_covered_nonneg :
    ∀ {t : ℝ}, (16384 : ℝ) / 16384 ≤ t →
      t < (((cert16DGlobal.sTail * cert16DGlobal.sTail) * 16384 : Nat) : ℝ) / 16384 →
        0 ≤ cert16DGlobal.toDualProfile t :=
  glue_band_nonneg
    (checkBandChain16D_sound cert16DGlobal_valid 16384 204052 certOriginBandSteps certOriginBand_valid)
    (glue_band_nonneg
    (checkBandChain16D_sound cert16DGlobal_valid 204052 258910 certInitialSlopeBandSteps certInitialSlopeBand_valid)
    (glue_band_nonneg
    (checkBandChain16D_sound cert16DGlobal_valid 258910 262132 certPrimaryTroughBandSteps certPrimaryTroughBand_valid)
    (glue_band_nonneg
    (checkBandChain16D_sound cert16DGlobal_valid 262132 581946 certSecondaryTroughBandSteps certSecondaryTroughBand_valid)
    (glue_band_nonneg
    (checkBandChain16D_sound cert16DGlobal_valid 581946 1737606 certTertiaryTroughBandSteps certTertiaryTroughBand_valid)
    (glue_band_nonneg
    (checkBandChain16D_sound cert16DGlobal_valid 1737606 3214098 certLowerResonanceBandSteps certLowerResonanceBand_valid)
    (glue_band_nonneg
    (checkBandChain16D_sound cert16DGlobal_valid 3214098 4930542 certCentralResonanceBandSteps certCentralResonanceBand_valid)
    (glue_band_nonneg
    (checkBandChain16D_sound cert16DGlobal_valid 4930542 6958454 certUpperResonanceBandSteps certUpperResonanceBand_valid)
    (glue_band_nonneg
    (checkBandChain16D_sound cert16DGlobal_valid 6958454 9248580 certLowerTransitionBandSteps certLowerTransitionBand_valid)
    (glue_band_nonneg
    (checkBandChain16D_sound cert16DGlobal_valid 9248580 11928034 certUpperTransitionBandSteps certUpperTransitionBand_valid)
    (glue_band_nonneg
    (checkBandChain16D_sound cert16DGlobal_valid 11928034 15720970 certNearAsymptoticBandSteps certNearAsymptoticBand_valid)
    ((checkBandChain16D_sound cert16DGlobal_valid 15720970 21233664 certFarAsymptoticBandSteps certFarAsymptoticBand_valid))))))))))))

/-- **Main Supreme Upper Density Theorem in `ℝ¹⁶` (`m₁(ℝ¹⁶) ≤ 111 / 5000000 = 0.0000222`)**:
The supremum `unitDistanceSupremeDensity` of centered-cube upper densities over all
Lebesgue-measurable unit-distance-avoiding subsets of `ℝ¹⁶` is unconditionally at most
`111 / 5000000`. -/
theorem unitDistanceSupremeDensity_le_111_div_5000000 :
    unitDistanceSupremeDensity ≤ (111 : ℝ) / 5000000 := by
  have hraw := unitDistanceSupremeDensity_le_of_covered
    cert16DGlobal_valid cert16DGlobal_covered_nonneg
  have hval : ((cert16DGlobal.bBoundNum : ℝ) / (W_DEN : ℝ)) = (111 : ℝ) / 5000000 := by
    unfold cert16DGlobal W_DEN
    norm_num
  rwa [hval] at hraw

/-- **Strict `1 / 45045` Upper Bound on `m₁(ℝ¹⁶)` (`m₁(ℝ¹⁶) < 1 / 45045`)**. -/
theorem unitDistanceSupremeDensity_lt_one_div_45045 :
    unitDistanceSupremeDensity < (1 : ℝ) / 45045 :=
  lt_of_le_of_lt unitDistanceSupremeDensity_le_111_div_5000000 (by norm_num)

/-- **Strict Improvement over Carson Crocker's October 18, 2026 Record (`0.0000223081451`)**. -/
theorem unitDistanceSupremeDensity_lt_crocker :
    unitDistanceSupremeDensity < (223081451 : ℝ) / 10000000000000 :=
  lt_of_le_of_lt unitDistanceSupremeDensity_le_111_div_5000000 (by norm_num)

/-- **Strict Improvement over James Davies's October 8, 2026 Record (`0.000024066521`)**. -/
theorem unitDistanceSupremeDensity_lt_davies :
    unitDistanceSupremeDensity < (24066521 : ℝ) / 1000000000000 :=
  lt_of_le_of_lt unitDistanceSupremeDensity_le_111_div_5000000 (by norm_num)

/-- **Pointwise Measurable Set Upper Density Bound `111 / 5000000 = 0.0000222` in `ℝ¹⁶`**:
Every Lebesgue-measurable (`NullMeasurableSet · volume`) subset `A ⊆ ℝ¹⁶` avoiding Euclidean
distance `1` has centered-cube upper density at most `111 / 5000000`. -/
theorem upperCubeDensity_le_111_div_5000000 {A : Set Space16}
    (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ (111 : ℝ) / 5000000 := by
  have hraw := upperCubeDensity_le_of_covered
    cert16DGlobal_valid cert16DGlobal_covered_nonneg hA_meas hA_avoid
  have hval : ((cert16DGlobal.bBoundNum : ℝ) / (W_DEN : ℝ)) = (111 : ℝ) / 5000000 := by
    unfold cert16DGlobal W_DEN
    norm_num
  rwa [hval] at hraw

/-- **No Lebesgue-Measurable `k`-Coloring of `ℝ¹⁶` Avoids Unit Distance for `k < 45046`**. -/
theorem not_exists_measurableUnitDistanceColoring_of_lt_45046 {k : ℕ} (hk : k < 45046) :
    ¬ ∃ c : Space16 → Fin k, IsMeasurableUnitDistanceColoring k c := by
  rintro ⟨c, hc⟩
  have hge := TruthMines.Core.Geometry.EuclideanPeriodization.card_ge_of_measurable_coloring (d := 16) (m := 45045) hc
    unitDistanceSupremeDensity_le_111_div_5000000
    (by norm_num : (0 : ℝ) ≤ (111 : ℝ) / 5000000)
    (by norm_num : ((45045 : ℕ) : ℝ) * ((111 : ℝ) / 5000000) < 1)
  omega

/-- **Main Measurable Chromatic Number Lower Bound (`χ_m(ℝ¹⁶) ≥ 45046`)**:
Every Lebesgue-measurable unit-distance-avoiding coloring of `ℝ¹⁶` requires at least `45046` colors. -/
theorem measurableChromaticNumber_ge_45046 :
    45046 ≤ measurableChromaticNumber := by
  exact TruthMines.Core.Geometry.EuclideanPeriodization.measurableChromaticNumber_ge_of_supreme_le (d := 16) (m := 45045)
    unitDistanceSupremeDensity_le_111_div_5000000
    (by norm_num : (0 : ℝ) ≤ (111 : ℝ) / 5000000)
    (by norm_num : ((45045 : ℕ) : ℝ) * ((111 : ℝ) / 5000000) < 1)

end TruthMines.UnitDistanceDensity16D
