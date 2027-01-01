module

public import TruthMines.Results.UnitDistanceDensity6D.IntervalSoundness
public import TruthMines.Results.UnitDistanceDensity6D.CertificateData
public import TruthMines.Results.UnitDistanceDensity6D.CertificateOriginBand
public import TruthMines.Results.UnitDistanceDensity6D.CertificatePrimaryTroughBand
public import TruthMines.Results.UnitDistanceDensity6D.CertificateResonanceBand
public import TruthMines.Results.UnitDistanceDensity6D.CertificateTransitionBand
public import TruthMines.Results.UnitDistanceDensity6D.CertificateNearAsymptoticBand
public import TruthMines.Results.UnitDistanceDensity6D.CertificateFarAsymptoticBand

/-!
# Unconditional `911 / 50000 = 0.01822` Upper Bound on `m₁(ℝ⁶)` and `χ_m(ℝ⁶) ≥ 55`

Combines the 6D torus Parseval identity, two-rung even-dimensional radial-derivative ladder
(`omega6 → omega4 → besselJ 2`), planar integer hypermetric positivity
(`unitDistanceSupremeDensity_le_of_dualProfile`), fixed-point positive-Horner and Hankel `M = 3`
soundness (`IntervalSoundness.unitDistanceSupremeDensity_le_of_covered`), and the kernel-checked
rational planar-hypermetric certificate (`cert6DGlobal_valid` and the six frequency-band chain
theorems covering `[1, 1024]`) to prove unconditionally:

* `unitDistanceSupremeDensity ≤ 911 / 50000` (`= 0.01822`),
* `unitDistanceSupremeDensity < 1 / 54` (`≈ 0.0185185185`),
* `upperCubeDensity A ≤ 911 / 50000` for every Lebesgue-measurable unit-distance-avoiding set
  `A ⊆ ℝ⁶`,
* strict improvements over Carson Crocker's October 18, 2026 unformalized Arb/Zenodo record
  `185945219961 / 10000000000000 = 0.0185945219961` and James Davies's October 8, 2026 record
  `19296807 / 1000000000 = 0.019296807`, and
* `55 ≤ measurableChromaticNumber` (`χ_m(ℝ⁶) ≥ 55`, raising the measurable chromatic number
  lower bound in dimension 6 by `+1` color over Crocker's `≥ 54`, `+3` colors over Davies's
  `≥ 52`, and `+32` colors over DeCorte–de Oliveira Filho–Vallentin's `≥ 23`).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity6D

open MeasureTheory

private theorem cert6DGlobal_covered_nonneg :
    ∀ {t : ℝ}, (1024 : ℝ) / 1024 ≤ t →
      t < (((cert6DGlobal.sTail * cert6DGlobal.sTail) * 1024 : Nat) : ℝ) / 1024 →
        0 ≤ cert6DGlobal.toDualProfile t :=
  glue_band_nonneg
    (checkBandChain6D_sound cert6DGlobal_valid 1024 183552 certOriginBandSteps certOriginBand_valid)
    (glue_band_nonneg
    (checkBandChain6D_sound cert6DGlobal_valid 183552 349520 certPrimaryTroughBandSteps certPrimaryTroughBand_valid)
    (glue_band_nonneg
    (checkBandChain6D_sound cert6DGlobal_valid 349520 484912 certResonanceBandSteps certResonanceBand_valid)
    (glue_band_nonneg
    (checkBandChain6D_sound cert6DGlobal_valid 484912 654064 certTransitionBandSteps certTransitionBand_valid)
    (glue_band_nonneg
    (checkBandChain6D_sound cert6DGlobal_valid 654064 846192 certNearAsymptoticBandSteps certNearAsymptoticBand_valid)
    ((checkBandChain6D_sound cert6DGlobal_valid 846192 1048576 certFarAsymptoticBandSteps certFarAsymptoticBand_valid))))))

/-- **Main Supreme Upper Density Theorem in `ℝ⁶` (`m₁(ℝ⁶) ≤ 911 / 50000 = 0.01822`)**:
The supremum `unitDistanceSupremeDensity` of centered-cube upper densities over all
Lebesgue-measurable unit-distance-avoiding subsets of `ℝ⁶` is unconditionally at most
`911 / 50000`. -/
theorem unitDistanceSupremeDensity_le_911_div_50000 :
    unitDistanceSupremeDensity ≤ (911 : ℝ) / 50000 := by
  have hraw := unitDistanceSupremeDensity_le_of_covered
    cert6DGlobal_valid cert6DGlobal_covered_nonneg
  have hval : ((cert6DGlobal.bBoundNum : ℝ) / (W_DEN : ℝ)) = (911 : ℝ) / 50000 := by
    unfold cert6DGlobal W_DEN
    norm_num
  rwa [hval] at hraw

/-- **Strict `1 / 54` Upper Bound on `m₁(ℝ⁶)` (`m₁(ℝ⁶) < 1 / 54`)**. -/
theorem unitDistanceSupremeDensity_lt_one_div_54 :
    unitDistanceSupremeDensity < (1 : ℝ) / 54 :=
  lt_of_le_of_lt unitDistanceSupremeDensity_le_911_div_50000 (by norm_num)

/-- **Strict Improvement over Carson Crocker's October 18, 2026 Record (`0.0185945219961`)**. -/
theorem unitDistanceSupremeDensity_lt_crocker :
    unitDistanceSupremeDensity < (185945219961 : ℝ) / 10000000000000 :=
  lt_of_le_of_lt unitDistanceSupremeDensity_le_911_div_50000 (by norm_num)

/-- **Strict Improvement over James Davies's October 8, 2026 Record (`0.019296807`)**. -/
theorem unitDistanceSupremeDensity_lt_davies :
    unitDistanceSupremeDensity < (19296807 : ℝ) / 1000000000 :=
  lt_of_le_of_lt unitDistanceSupremeDensity_le_911_div_50000 (by norm_num)

/-- **Pointwise Measurable Set Upper Density Bound `911 / 50000 = 0.01822` in `ℝ⁶`**:
Every Lebesgue-measurable (`NullMeasurableSet · volume`) subset `A ⊆ ℝ⁶` avoiding Euclidean
distance `1` has centered-cube upper density at most `911 / 50000`. -/
theorem upperCubeDensity_le_911_div_50000 {A : Set Space6}
    (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ (911 : ℝ) / 50000 := by
  have hraw := upperCubeDensity_le_of_covered
    cert6DGlobal_valid cert6DGlobal_covered_nonneg hA_meas hA_avoid
  have hval : ((cert6DGlobal.bBoundNum : ℝ) / (W_DEN : ℝ)) = (911 : ℝ) / 50000 := by
    unfold cert6DGlobal W_DEN
    norm_num
  rwa [hval] at hraw

/-- **No Lebesgue-Measurable `k`-Coloring of `ℝ⁶` Avoids Unit Distance for `k < 55`**. -/
theorem not_exists_measurableUnitDistanceColoring_of_lt_55 {k : ℕ} (hk : k < 55) :
    ¬ ∃ c : Space6 → Fin k, IsMeasurableUnitDistanceColoring k c := by
  rintro ⟨c, hc⟩
  have hge := TruthMines.Core.Geometry.EuclideanPeriodization.card_ge_of_measurable_coloring (d := 6) (m := 54) hc
    unitDistanceSupremeDensity_le_911_div_50000
    (by norm_num : (0 : ℝ) ≤ (911 : ℝ) / 50000)
    (by norm_num : ((54 : ℕ) : ℝ) * ((911 : ℝ) / 50000) < 1)
  omega

/-- **Main Measurable Chromatic Number Lower Bound (`χ_m(ℝ⁶) ≥ 55`)**:
Every Lebesgue-measurable unit-distance-avoiding coloring of `ℝ⁶` requires at least `55` colors. -/
theorem measurableChromaticNumber_ge_55 :
    55 ≤ measurableChromaticNumber := by
  exact TruthMines.Core.Geometry.EuclideanPeriodization.measurableChromaticNumber_ge_of_supreme_le (d := 6) (m := 54)
    unitDistanceSupremeDensity_le_911_div_50000
    (by norm_num : (0 : ℝ) ≤ (911 : ℝ) / 50000)
    (by norm_num : ((54 : ℕ) : ℝ) * ((911 : ℝ) / 50000) < 1)

end TruthMines.UnitDistanceDensity6D
