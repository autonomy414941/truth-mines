module

public import TruthMines.Results.UnitDistanceDensity10D.IntervalSoundness
public import TruthMines.Results.UnitDistanceDensity10D.CertificateData
public import TruthMines.Results.UnitDistanceDensity10D.CertificateOriginBand
public import TruthMines.Results.UnitDistanceDensity10D.CertificatePrimaryTroughBand
public import TruthMines.Results.UnitDistanceDensity10D.CertificateSecondaryTroughBand
public import TruthMines.Results.UnitDistanceDensity10D.CertificateLowerResonanceBand
public import TruthMines.Results.UnitDistanceDensity10D.CertificateCentralResonanceBand
public import TruthMines.Results.UnitDistanceDensity10D.CertificateUpperResonanceBand
public import TruthMines.Results.UnitDistanceDensity10D.CertificateLowerTransitionBand
public import TruthMines.Results.UnitDistanceDensity10D.CertificateUpperTransitionBand
public import TruthMines.Results.UnitDistanceDensity10D.CertificateNearAsymptoticBand
public import TruthMines.Results.UnitDistanceDensity10D.CertificateFarAsymptoticBand

/-!
# Unconditional `527 / 400000 = 0.0013175` Upper Bound on `m₁(ℝ¹⁰)` and `χ_m(ℝ¹⁰) ≥ 760`

Combines the 10D torus Parseval identity, four-rung even-dimensional radial-derivative ladder
(`omega10 → omega8 → omega6 → omega4 → besselJ 2`), planar integer hypermetric positivity
(`unitDistanceSupremeDensity_le_of_dualProfile`), fixed-point positive-Horner and Hankel `M = 3`
soundness (`IntervalSoundness.unitDistanceSupremeDensity_le_of_covered`), and the kernel-checked
rational hypermetric certificate (`cert10DGlobal_valid` and the ten frequency-band chain
theorems covering `[1, 4096]`) to prove unconditionally:

* `unitDistanceSupremeDensity ≤ 527 / 400000` (`= 0.0013175`),
* `unitDistanceSupremeDensity < 1 / 759` (`≈ 0.00131752305665`),
* `upperCubeDensity A ≤ 527 / 400000` for every Lebesgue-measurable unit-distance-avoiding set
  `A ⊆ ℝ¹⁰`,
* strict improvements over Carson Crocker's October 18, 2026 unformalized Arb/Zenodo record
  `6619951203 / 5000000000000 = 0.0013239902406` and James Davies's October 8, 2026 record
  `13718654 / 10000000000 = 0.0013718654`, and
* `760 ≤ measurableChromaticNumber` (`χ_m(ℝ¹⁰) ≥ 760`, raising the measurable chromatic number
  lower bound in dimension 10 by `+4` colors over Crocker's `≥ 756`, `+31` colors over Davies's
  `≥ 729`, and `+677` colors over Bachoc–Passuello–Thiery's `≥ 83`).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity10D

open MeasureTheory

private theorem cert10DGlobal_covered_nonneg :
    ∀ {t : ℝ}, (16384 : ℝ) / 16384 ≤ t →
      t < (((cert10DGlobal.sTail * cert10DGlobal.sTail) * 16384 : Nat) : ℝ) / 16384 →
        0 ≤ cert10DGlobal.toDualProfile t :=
  glue_band_nonneg
    (checkBandChain10D_sound cert10DGlobal_valid 16384 243776 certOriginBandSteps certOriginBand_valid)
    (glue_band_nonneg
    (checkBandChain10D_sound cert10DGlobal_valid 243776 3461956 certPrimaryTroughBandSteps certPrimaryTroughBand_valid)
    (glue_band_nonneg
    (checkBandChain10D_sound cert10DGlobal_valid 3461956 6569988 certSecondaryTroughBandSteps certSecondaryTroughBand_valid)
    (glue_band_nonneg
    (checkBandChain10D_sound cert10DGlobal_valid 6569988 10467050 certLowerResonanceBandSteps certLowerResonanceBand_valid)
    (glue_band_nonneg
    (checkBandChain10D_sound cert10DGlobal_valid 10467050 14070792 certCentralResonanceBandSteps certCentralResonanceBand_valid)
    (glue_band_nonneg
    (checkBandChain10D_sound cert10DGlobal_valid 14070792 20038478 certUpperResonanceBandSteps certUpperResonanceBand_valid)
    (glue_band_nonneg
    (checkBandChain10D_sound cert10DGlobal_valid 20038478 28891898 certLowerTransitionBandSteps certLowerTransitionBand_valid)
    (glue_band_nonneg
    (checkBandChain10D_sound cert10DGlobal_valid 28891898 39780432 certUpperTransitionBandSteps certUpperTransitionBand_valid)
    (glue_band_nonneg
    (checkBandChain10D_sound cert10DGlobal_valid 39780432 52275562 certNearAsymptoticBandSteps certNearAsymptoticBand_valid)
    ((checkBandChain10D_sound cert10DGlobal_valid 52275562 67108864 certFarAsymptoticBandSteps certFarAsymptoticBand_valid))))))))))

/-- **Main Supreme Upper Density Theorem in `ℝ¹⁰` (`m₁(ℝ¹⁰) ≤ 527 / 400000 = 0.0013175`)**:
The supremum `unitDistanceSupremeDensity` of centered-cube upper densities over all
Lebesgue-measurable unit-distance-avoiding subsets of `ℝ¹⁰` is unconditionally at most
`527 / 400000`. -/
theorem unitDistanceSupremeDensity_le_527_div_400000 :
    unitDistanceSupremeDensity ≤ (527 : ℝ) / 400000 := by
  have hraw := unitDistanceSupremeDensity_le_of_covered
    cert10DGlobal_valid cert10DGlobal_covered_nonneg
  have hval : ((cert10DGlobal.bBoundNum : ℝ) / (W_DEN : ℝ)) = (527 : ℝ) / 400000 := by
    unfold cert10DGlobal W_DEN
    norm_num
  rwa [hval] at hraw

/-- **Strict `1 / 759` Upper Bound on `m₁(ℝ¹⁰)` (`m₁(ℝ¹⁰) < 1 / 759`)**. -/
theorem unitDistanceSupremeDensity_lt_one_div_759 :
    unitDistanceSupremeDensity < (1 : ℝ) / 759 :=
  lt_of_le_of_lt unitDistanceSupremeDensity_le_527_div_400000 (by norm_num)

/-- **Strict Improvement over Carson Crocker's October 18, 2026 Record (`0.0013239902406`)**. -/
theorem unitDistanceSupremeDensity_lt_crocker :
    unitDistanceSupremeDensity < (6619951203 : ℝ) / 5000000000000 :=
  lt_of_le_of_lt unitDistanceSupremeDensity_le_527_div_400000 (by norm_num)

/-- **Strict Improvement over James Davies's October 8, 2026 Record (`0.0013718654`)**. -/
theorem unitDistanceSupremeDensity_lt_davies :
    unitDistanceSupremeDensity < (13718654 : ℝ) / 10000000000 :=
  lt_of_le_of_lt unitDistanceSupremeDensity_le_527_div_400000 (by norm_num)

/-- **Pointwise Measurable Set Upper Density Bound `527 / 400000 = 0.0013175` in `ℝ¹⁰`**:
Every Lebesgue-measurable (`NullMeasurableSet · volume`) subset `A ⊆ ℝ¹⁰` avoiding Euclidean
distance `1` has centered-cube upper density at most `527 / 400000`. -/
theorem upperCubeDensity_le_527_div_400000 {A : Set Space10}
    (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ (527 : ℝ) / 400000 := by
  have hraw := upperCubeDensity_le_of_covered
    cert10DGlobal_valid cert10DGlobal_covered_nonneg hA_meas hA_avoid
  have hval : ((cert10DGlobal.bBoundNum : ℝ) / (W_DEN : ℝ)) = (527 : ℝ) / 400000 := by
    unfold cert10DGlobal W_DEN
    norm_num
  rwa [hval] at hraw

/-- **No Lebesgue-Measurable `k`-Coloring of `ℝ¹⁰` Avoids Unit Distance for `k < 760`**. -/
theorem not_exists_measurableUnitDistanceColoring_of_lt_760 {k : ℕ} (hk : k < 760) :
    ¬ ∃ c : Space10 → Fin k, IsMeasurableUnitDistanceColoring k c := by
  rintro ⟨c, hc⟩
  have hge := TruthMines.Core.Geometry.EuclideanPeriodization.card_ge_of_measurable_coloring (d := 10) (m := 759) hc
    unitDistanceSupremeDensity_le_527_div_400000
    (by norm_num : (0 : ℝ) ≤ (527 : ℝ) / 400000)
    (by norm_num : ((759 : ℕ) : ℝ) * ((527 : ℝ) / 400000) < 1)
  omega

/-- **Main Measurable Chromatic Number Lower Bound (`χ_m(ℝ¹⁰) ≥ 760`)**:
Every Lebesgue-measurable unit-distance-avoiding coloring of `ℝ¹⁰` requires at least `760` colors. -/
theorem measurableChromaticNumber_ge_760 :
    760 ≤ measurableChromaticNumber := by
  exact TruthMines.Core.Geometry.EuclideanPeriodization.measurableChromaticNumber_ge_of_supreme_le (d := 10) (m := 759)
    unitDistanceSupremeDensity_le_527_div_400000
    (by norm_num : (0 : ℝ) ≤ (527 : ℝ) / 400000)
    (by norm_num : ((759 : ℕ) : ℝ) * ((527 : ℝ) / 400000) < 1)

end TruthMines.UnitDistanceDensity10D
