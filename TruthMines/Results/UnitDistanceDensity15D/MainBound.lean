module

public import TruthMines.Results.UnitDistanceDensity15D.IntervalSoundness
public import TruthMines.Results.UnitDistanceDensity15D.CertificateData
public import TruthMines.Results.UnitDistanceDensity15D.CertificateBand1
public import TruthMines.Results.UnitDistanceDensity15D.CertificateBand2
public import TruthMines.Results.UnitDistanceDensity15D.CertificateBand3
public import TruthMines.Results.UnitDistanceDensity15D.CertificateBand4
public import TruthMines.Results.UnitDistanceDensity15D.CertificateBand5
public import TruthMines.Results.UnitDistanceDensity15D.CertificateBand6
public import TruthMines.Results.UnitDistanceDensity15D.CertificateBand7
public import TruthMines.Results.UnitDistanceDensity15D.CertificateBand8

/-!
# Unconditional `2023 / 50000000 = 0.00004046` Upper Bound on `m₁(ℝ¹⁵)` and `χ_m(ℝ¹⁵) ≥ 24716`

Combines the 15D torus Parseval identity, six-rung odd-dimensional radial-derivative ladder
(`Ω₁₅ → Ω₁₃ → Ω₁₁ → Ω₉ → Ω₇ → Ω₅ → Ω₃`), nine collinear rational hypermetric cuts across `22`
reduced rational radii (`SpectralDual.lean`), fixed-point positive-Horner and closed-form
trigonometric evaluation soundness (`IntervalSoundness.lean`), and the pure-kernel rational
hypermetric certificate (`cert15D_global_ok` and `band1_ok` through `band8_ok` covering `[1, 2800]`
across `3,773` midpoint Taylor intervals at grid resolution `1 / 65536`) to prove unconditionally:

* `unitDistanceSupremeDensity ≤ 2023 / 50000000` (`= 0.00004046`),
* `unitDistanceSupremeDensity < 1 / 24715` (`≈ 0.000040461258`),
* `upperCubeDensity A ≤ 2023 / 50000000` for every Lebesgue-measurable unit-distance-avoiding set
  `A ⊆ ℝ¹⁵`,
* strict improvements over Carson Crocker's October 18, 2026 unformalized Arb/Zenodo record
  `407397247 / 10000000000000 = 0.0000407397247` (`doi:10.5281/zenodo.23452776`, Table 2) and
  James Davies's October 8, 2026 record `42750273 / 1000000000000 = 0.000042750273`
  (`arXiv:2610.12301`, Table 1), and
* `24716 ≤ measurableChromaticNumber` (`χ_m(ℝ¹⁵) ≥ 24716`, raising the measurable chromatic number
  lower bound in dimension 15 by `+169` colors over Crocker's `≥ 24547`, `+1324` colors over
  Davies's `≥ 23392`, and `+24303` colors over Bachoc–Passuello–Thiery's `≥ 413`).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity15D

open MeasureTheory
open TruthMines.Core.Verification.BesselIntervalSoundness

private theorem cert15D_covered_nonneg :
    ∀ {t : ℝ}, (T_GRID : ℝ) / (T_GRID : ℝ) ≤ t →
      t < ((cert15D.tTail * T_GRID : Nat) : ℝ) / (T_GRID : ℝ) →
        0 ≤ realG cert15D t :=
  glue_band_nonneg (T_GRID : ℝ)
    (checkBandChain15D_sound cert15D_global_ok band1Start band1End band1Widths band1_ok)
    (glue_band_nonneg (T_GRID : ℝ)
    (checkBandChain15D_sound cert15D_global_ok band2Start band2End band2Widths band2_ok)
    (glue_band_nonneg (T_GRID : ℝ)
    (checkBandChain15D_sound cert15D_global_ok band3Start band3End band3Widths band3_ok)
    (glue_band_nonneg (T_GRID : ℝ)
    (checkBandChain15D_sound cert15D_global_ok band4Start band4End band4Widths band4_ok)
    (glue_band_nonneg (T_GRID : ℝ)
    (checkBandChain15D_sound cert15D_global_ok band5Start band5End band5Widths band5_ok)
    (glue_band_nonneg (T_GRID : ℝ)
    (checkBandChain15D_sound cert15D_global_ok band6Start band6End band6Widths band6_ok)
    (glue_band_nonneg (T_GRID : ℝ)
    (checkBandChain15D_sound cert15D_global_ok band7Start band7End band7Widths band7_ok)
    (checkBandChain15D_sound cert15D_global_ok band8Start band8End band8Widths band8_ok)))))))

/-- **Compact Unit-Distance-Avoiding Volume Bound in `ℝ¹⁵`**:
Every compact unit-distance-avoiding subset `K ⊆ [-L/2, L/2]¹⁵` (`L > 0`) satisfies
`(volume K).toReal ≤ (2023 / 50000000) * (L + 2)¹⁵`. -/
theorem compact_volume_le_2023_div_50000000 {L : ℝ} (hL : 0 < L) {K : Set Space15}
    (hK_comp : IsCompact K) (hK_cube : K ⊆ centeredCube L)
    (hK_avoid : IsUnitDistanceAvoiding K) :
    (volume K).toReal ≤ ((2023 : ℝ) / 50000000) * (L + 2) ^ 15 := by
  have hraw := compact_volume_le_of_covered15D
    cert15D_global_ok cert15D_covered_nonneg hL hK_comp hK_cube hK_avoid
  have hval : ((cert15D.bBoundNum : ℝ) / (W_DEN : ℝ)) = (2023 : ℝ) / 50000000 := by
    unfold cert15D W_DEN
    norm_num
  rwa [hval] at hraw

/-- **Pointwise Measurable Set Upper Density Bound `2023 / 50000000 = 0.00004046` in `ℝ¹⁵`**:
Every Lebesgue-measurable (`NullMeasurableSet · volume`) subset `A ⊆ ℝ¹⁵` avoiding Euclidean
distance `1` has centered-cube upper density at most `2023 / 50000000`. -/
theorem upperCubeDensity_le_2023_div_50000000 {A : Set Space15}
    (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ (2023 : ℝ) / 50000000 := by
  have hraw := upperCubeDensity_le_of_covered15D
    cert15D_global_ok cert15D_covered_nonneg hA_meas hA_avoid
  have hval : ((cert15D.bBoundNum : ℝ) / (W_DEN : ℝ)) = (2023 : ℝ) / 50000000 := by
    unfold cert15D W_DEN
    norm_num
  rwa [hval] at hraw

/-- **Main Supreme Upper Density Theorem in `ℝ¹⁵` (`m₁(ℝ¹⁵) ≤ 2023 / 50000000 = 0.00004046`)**:
The supremum `unitDistanceSupremeDensity` of centered-cube upper densities over all
Lebesgue-measurable unit-distance-avoiding subsets of `ℝ¹⁵` is unconditionally at most
`2023 / 50000000`. -/
theorem unitDistanceSupremeDensity_le_2023_div_50000000 :
    unitDistanceSupremeDensity ≤ (2023 : ℝ) / 50000000 := by
  have hraw := unitDistanceSupremeDensity_le_of_covered15D
    cert15D_global_ok cert15D_covered_nonneg
  have hval : ((cert15D.bBoundNum : ℝ) / (W_DEN : ℝ)) = (2023 : ℝ) / 50000000 := by
    unfold cert15D W_DEN
    norm_num
  rwa [hval] at hraw

/-- **Strict `1 / 24715` Upper Bound on `m₁(ℝ¹⁵)` (`m₁(ℝ¹⁵) < 1 / 24715`)**. -/
theorem unitDistanceSupremeDensity_lt_one_div_24715 :
    unitDistanceSupremeDensity < (1 : ℝ) / 24715 :=
  lt_of_le_of_lt unitDistanceSupremeDensity_le_2023_div_50000000 (by norm_num)

/-- **Strict Improvement over Carson Crocker's October 18, 2026 Record (`0.0000407397247`)**. -/
theorem unitDistanceSupremeDensity_lt_crocker :
    unitDistanceSupremeDensity < (407397247 : ℝ) / 10000000000000 :=
  lt_of_le_of_lt unitDistanceSupremeDensity_le_2023_div_50000000 (by norm_num)

/-- **Strict Improvement over James Davies's October 8, 2026 Record (`0.000042750273`)**. -/
theorem unitDistanceSupremeDensity_lt_davies :
    unitDistanceSupremeDensity < (42750273 : ℝ) / 1000000000000 :=
  lt_of_le_of_lt unitDistanceSupremeDensity_le_2023_div_50000000 (by norm_num)

/-- **No Lebesgue-Measurable `k`-Coloring of `ℝ¹⁵` Avoids Unit Distance for `k < 24716`**. -/
theorem not_exists_measurableUnitDistanceColoring_of_lt_24716 {k : ℕ} (hk : k < 24716) :
    ¬ ∃ c : Space15 → Fin k, IsMeasurableUnitDistanceColoring k c := by
  have hk_le : (k : ℝ) ≤ 24715 := by exact_mod_cast Nat.lt_succ_iff.mp hk
  refine TruthMines.Core.Geometry.EuclideanPeriodization.not_exists_measurable_coloring_of_lt (d := 15)
    unitDistanceSupremeDensity_le_2023_div_50000000 ?_
  calc (k : ℝ) * ((2023 : ℝ) / 50000000)
    _ ≤ 24715 * ((2023 : ℝ) / 50000000) := by linarith
    _ < 1 := by norm_num

/-- **Main Measurable Chromatic Number Lower Bound (`χ_m(ℝ¹⁵) ≥ 24716`)**:
Every Lebesgue-measurable unit-distance-avoiding coloring of `ℝ¹⁵` requires at least `24716`
colors. -/
theorem measurableChromaticNumber_ge_24716 :
    24716 ≤ measurableChromaticNumber :=
  TruthMines.Core.Geometry.EuclideanPeriodization.measurableChromaticNumber_ge_of_supreme_le
    (d := 15) (m := 24715)
    unitDistanceSupremeDensity_le_2023_div_50000000
    (by norm_num : (0 : ℝ) ≤ (2023 : ℝ) / 50000000)
    (by norm_num : ((24715 : ℕ) : ℝ) * ((2023 : ℝ) / 50000000) < 1)

end TruthMines.Results.UnitDistanceDensity15D
