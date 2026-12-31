module

public import TruthMines.Results.UnitDistanceDensity8D.IntervalSoundness
public import TruthMines.Results.UnitDistanceDensity8D.CertificateData
public import TruthMines.Results.UnitDistanceDensity8D.CertificateOriginBand
public import TruthMines.Results.UnitDistanceDensity8D.CertificatePrimaryTroughBand
public import TruthMines.Results.UnitDistanceDensity8D.CertificateSecondaryTroughBand
public import TruthMines.Results.UnitDistanceDensity8D.CertificateLowerResonanceBand
public import TruthMines.Results.UnitDistanceDensity8D.CertificateCentralResonanceBand
public import TruthMines.Results.UnitDistanceDensity8D.CertificateUpperResonanceBand
public import TruthMines.Results.UnitDistanceDensity8D.CertificateLowerTransitionBand
public import TruthMines.Results.UnitDistanceDensity8D.CertificateUpperTransitionBand
public import TruthMines.Results.UnitDistanceDensity8D.CertificateNearAsymptoticBand
public import TruthMines.Results.UnitDistanceDensity8D.CertificateFarAsymptoticBand

/-!
# Unconditional `10149 / 2000000 = 0.0050745` Upper Bound on `m₁(ℝ⁸)` and `χ_m(ℝ⁸) ≥ 198`

Combines the 8D torus Parseval identity, two-rung even-dimensional radial-derivative ladder
(`omega8 → omega6 → omega4`), planar integer hypermetric positivity
(`unitDistanceSupremeDensity_le_of_dualProfile`), fixed-point positive-Horner and Hankel `M = 3`
soundness (`IntervalSoundness.unitDistanceSupremeDensity_le_of_covered`), and the kernel-checked
rational planar-hypermetric certificate (`cert8DGlobal_valid` and the ten frequency-band chain
theorems covering `[1, 1225]`) to prove unconditionally:

* `unitDistanceSupremeDensity ≤ 10149 / 2000000` (`= 0.0050745`),
* `unitDistanceSupremeDensity < 1 / 197` (`≈ 0.00507614`),
* `upperCubeDensity A ≤ 10149 / 2000000` for every Lebesgue-measurable unit-distance-avoiding set
  `A ⊆ ℝ⁸`,
* strict improvements over Carson Crocker's October 18, 2026 unformalized Arb/Zenodo record
  `5575404229 / 1000000000000 = 0.005575404229` and James Davies's October 8, 2026 record
  `57762907 / 10000000000 = 0.0057762907`, and
* `198 ≤ measurableChromaticNumber` (`χ_m(ℝ⁸) ≥ 198`, raising the measurable chromatic number
  lower bound in dimension 8 by `+18` colors over Crocker's `≥ 180` and `+24` colors over
  Davies's `≥ 174`).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity8D

open TruthMines.Core.Analysis.BesselKernels

open MeasureTheory
open TruthMines.Core.Verification.KernelFixedPoint

private theorem cert8DGlobal_covered_nonneg :
    ∀ {t : ℝ}, (1024 : ℝ) / 1024 ≤ t →
      t < (((cert8DGlobal.sTail * cert8DGlobal.sTail) * 1024 : Nat) : ℝ) / 1024 →
        0 ≤ cert8DGlobal.toDualProfile t :=
  glue_band_nonneg
    (checkBandChain8D_sound cert8DGlobal_valid 1024 27038 certOriginBandSteps certOriginBand_valid)
    (glue_band_nonneg
    (checkBandChain8D_sound cert8DGlobal_valid 27038 82926 certPrimaryTroughBandSteps certPrimaryTroughBand_valid)
    (glue_band_nonneg
    (checkBandChain8D_sound cert8DGlobal_valid 82926 178926 certSecondaryTroughBandSteps certSecondaryTroughBand_valid)
    (glue_band_nonneg
    (checkBandChain8D_sound cert8DGlobal_valid 178926 288494 certLowerResonanceBandSteps certLowerResonanceBand_valid)
    (glue_band_nonneg
    (checkBandChain8D_sound cert8DGlobal_valid 288494 395374 certCentralResonanceBandSteps certCentralResonanceBand_valid)
    (glue_band_nonneg
    (checkBandChain8D_sound cert8DGlobal_valid 395374 565614 certUpperResonanceBandSteps certUpperResonanceBand_valid)
    (glue_band_nonneg
    (checkBandChain8D_sound cert8DGlobal_valid 565614 734830 certLowerTransitionBandSteps certLowerTransitionBand_valid)
    (glue_band_nonneg
    (checkBandChain8D_sound cert8DGlobal_valid 734830 866414 certUpperTransitionBandSteps certUpperTransitionBand_valid)
    (glue_band_nonneg
    (checkBandChain8D_sound cert8DGlobal_valid 866414 1027438 certNearAsymptoticBandSteps certNearAsymptoticBand_valid)
    (checkBandChain8D_sound cert8DGlobal_valid 1027438 1254400 certFarAsymptoticBandSteps certFarAsymptoticBand_valid)))))))))

/-- **Main Supreme Upper Density Theorem in `ℝ⁸` (`m₁(ℝ⁸) ≤ 10149 / 2000000 = 0.0050745`)**:
The supremum `unitDistanceSupremeDensity` of centered-cube upper densities over all
Lebesgue-measurable unit-distance-avoiding subsets of `ℝ⁸` is unconditionally at most
`10149 / 2000000`. -/
theorem unitDistanceSupremeDensity_le_10149_div_2000000 :
    unitDistanceSupremeDensity ≤ (10149 : ℝ) / 2000000 := by
  have hraw := unitDistanceSupremeDensity_le_of_covered
    cert8DGlobal_valid cert8DGlobal_covered_nonneg
  have hval : ((cert8DGlobal.bBoundNum : ℝ) / (W_DEN : ℝ)) = (10149 : ℝ) / 2000000 := by
    unfold cert8DGlobal W_DEN
    norm_num
  rwa [hval] at hraw

/-- **Strict `1 / 197` Upper Bound on `m₁(ℝ⁸)` (`m₁(ℝ⁸) < 1 / 197`)**. -/
theorem unitDistanceSupremeDensity_lt_one_div_197 :
    unitDistanceSupremeDensity < (1 : ℝ) / 197 :=
  lt_of_le_of_lt unitDistanceSupremeDensity_le_10149_div_2000000 (by norm_num)

/-- **Strict Improvement over Carson Crocker's October 18, 2026 Record (`0.005575404229`)**. -/
theorem unitDistanceSupremeDensity_lt_crocker :
    unitDistanceSupremeDensity < (5575404229 : ℝ) / 1000000000000 :=
  lt_of_le_of_lt unitDistanceSupremeDensity_le_10149_div_2000000 (by norm_num)

/-- **Strict Improvement over James Davies's October 8, 2026 Record (`0.0057762907`)**. -/
theorem unitDistanceSupremeDensity_lt_davies :
    unitDistanceSupremeDensity < (57762907 : ℝ) / 10000000000 :=
  lt_of_le_of_lt unitDistanceSupremeDensity_le_10149_div_2000000 (by norm_num)

/-- **Pointwise Measurable Set Upper Density Bound `10149 / 2000000 = 0.0050745` in `ℝ⁸`**:
Every Lebesgue-measurable (`NullMeasurableSet · volume`) subset `A ⊆ ℝ⁸` avoiding Euclidean
distance `1` has centered-cube upper density at most `10149 / 2000000`. -/
theorem upperCubeDensity_le_10149_div_2000000 {A : Set Space8}
    (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ (10149 : ℝ) / 2000000 := by
  have hraw := upperCubeDensity_le_of_covered
    cert8DGlobal_valid cert8DGlobal_covered_nonneg hA_meas hA_avoid
  have hval : ((cert8DGlobal.bBoundNum : ℝ) / (W_DEN : ℝ)) = (10149 : ℝ) / 2000000 := by
    unfold cert8DGlobal W_DEN
    norm_num
  rwa [hval] at hraw

/-- **No Lebesgue-Measurable `k`-Coloring of `ℝ⁸` Avoids Unit Distance for `k < 198`**. -/
theorem not_exists_measurableUnitDistanceColoring_of_lt_198 {k : ℕ} (hk : k < 198) :
    ¬ ∃ c : Space8 → Fin k, IsMeasurableUnitDistanceColoring k c := by
  rintro ⟨c, hc⟩
  have hge := TruthMines.Core.Geometry.EuclideanPeriodization.card_ge_of_measurable_coloring (d := 8) (m := 197) hc
    unitDistanceSupremeDensity_le_10149_div_2000000
    (by norm_num : (0 : ℝ) ≤ (10149 : ℝ) / 2000000)
    (by norm_num : ((197 : ℕ) : ℝ) * ((10149 : ℝ) / 2000000) < 1)
  omega

/-- **Main Measurable Chromatic Number Lower Bound (`χ_m(ℝ⁸) ≥ 198`)**:
Every Lebesgue-measurable unit-distance-avoiding coloring of `ℝ⁸` requires at least `198` colors. -/
theorem measurableChromaticNumber_ge_198 :
    198 ≤ measurableChromaticNumber := by
  exact TruthMines.Core.Geometry.EuclideanPeriodization.measurableChromaticNumber_ge_of_supreme_le (d := 8) (m := 197)
    unitDistanceSupremeDensity_le_10149_div_2000000
    (by norm_num : (0 : ℝ) ≤ (10149 : ℝ) / 2000000)
    (by norm_num : ((197 : ℕ) : ℝ) * ((10149 : ℝ) / 2000000) < 1)

end TruthMines.Results.UnitDistanceDensity8D
