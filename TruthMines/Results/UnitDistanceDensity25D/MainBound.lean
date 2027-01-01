module

public import TruthMines.Results.UnitDistanceDensity25D.IntervalSoundness
public import TruthMines.Results.UnitDistanceDensity25D.CertificateData
public import TruthMines.Results.UnitDistanceDensity25D.CertificateBand1
public import TruthMines.Results.UnitDistanceDensity25D.CertificateBand2
public import TruthMines.Results.UnitDistanceDensity25D.CertificateBand3
public import TruthMines.Results.UnitDistanceDensity25D.CertificateBand4
public import TruthMines.Results.UnitDistanceDensity25D.CertificateBand5
public import TruthMines.Results.UnitDistanceDensity25D.CertificateBand6
public import TruthMines.Results.UnitDistanceDensity25D.CertificateBand7
public import TruthMines.Results.UnitDistanceDensity25D.CertificateBand8
public import TruthMines.Results.UnitDistanceDensity25D.CertificateBand9
public import TruthMines.Results.UnitDistanceDensity25D.CertificateBand10

/-!
# Unconditional `99 / 2000000000 = 4.95 × 10⁻⁸` Upper Bound on `m₁(ℝ²⁵)` and `χ_m(ℝ²⁵) ≥ 20202021`

Combines the 25D torus Parseval identity, twelve-rung odd-dimensional radial-derivative ladder
(`Ω₂₅, Ω₂₃, Ω₂₁, Ω₁₉, Ω₁₇, Ω₁₅, Ω₁₃, Ω₁₁, Ω₉, Ω₇, Ω₅, Ω₃`), two dyadic collinear rational
hypermetric cuts across `5` reduced rational radii (`SpectralDual.lean`), fixed-point
70-term positive-Horner and range-reduced trigonometric Bessel recurrence evaluation soundness
(`IntervalSoundness.lean`), and the pure-kernel rational dual certificate (`cert25D_global_ok`
and `band1_ok` through `band10_ok` covering `[1/2, 550]` across `7,045` midpoint Taylor intervals
at grid resolution `1 / 65536`) to prove unconditionally:

* `unitDistanceSupremeDensity ≤ 99 / 2000000000` (`= 4.95 × 10⁻⁸`),
* `unitDistanceSupremeDensity < 1 / 20202020` (`≈ 4.95000005 × 10⁻⁸`),
* `upperCubeDensity A ≤ 99 / 2000000000` for every Lebesgue-measurable unit-distance-avoiding set
  `A ⊆ ℝ²⁵`,
* strict improvements over the 24D hyperplane-slicing bounds from James Davies's October 8, 2026
  record `95102091 / 1000000000000000 = 9.5102091 × 10⁻⁸` (`arXiv:2610.12301`, Table 1) and
  `TruthMines.UnitDistanceDensity24D` (`23 / 250000000 = 9.2 × 10⁻⁸`), and
* `20202021 ≤ measurableChromaticNumber` (`χ_m(ℝ²⁵) ≥ 20202021`, raising the measurable chromatic
  number lower bound in dimension 25 by `+9687005` colors over Davies's 24D slicing bound
  `≥ 10515016` and by `+9332455` colors over `χ_m(ℝ²⁴) ≥ 10869566`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity25D

open MeasureTheory
open TruthMines.Core.Verification.BesselIntervalSoundness (glue_band_nonneg)

private theorem cert25D_covered_nonneg :
    ∀ {t : ℝ}, (T_HALF : ℝ) / (T_GRID : ℝ) ≤ t →
      t < ((cert25D.tTail * T_GRID : Nat) : ℝ) / (T_GRID : ℝ) →
        0 ≤ realG cert25D t :=
  glue_band_nonneg (T_GRID : ℝ)
    (checkBandChain25D_sound cert25D_global_ok band1Start band1End band1Widths band1_ok)
    (glue_band_nonneg (T_GRID : ℝ)
    (checkBandChain25D_sound cert25D_global_ok band2Start band2End band2Widths band2_ok)
    (glue_band_nonneg (T_GRID : ℝ)
    (checkBandChain25D_sound cert25D_global_ok band3Start band3End band3Widths band3_ok)
    (glue_band_nonneg (T_GRID : ℝ)
    (checkBandChain25D_sound cert25D_global_ok band4Start band4End band4Widths band4_ok)
    (glue_band_nonneg (T_GRID : ℝ)
    (checkBandChain25D_sound cert25D_global_ok band5Start band5End band5Widths band5_ok)
    (glue_band_nonneg (T_GRID : ℝ)
    (checkBandChain25D_sound cert25D_global_ok band6Start band6End band6Widths band6_ok)
    (glue_band_nonneg (T_GRID : ℝ)
    (checkBandChain25D_sound cert25D_global_ok band7Start band7End band7Widths band7_ok)
    (glue_band_nonneg (T_GRID : ℝ)
    (checkBandChain25D_sound cert25D_global_ok band8Start band8End band8Widths band8_ok)
    (glue_band_nonneg (T_GRID : ℝ)
    (checkBandChain25D_sound cert25D_global_ok band9Start band9End band9Widths band9_ok)
    (checkBandChain25D_sound cert25D_global_ok band10Start band10End band10Widths band10_ok)))))))))

/-- **Compact Unit-Distance-Avoiding Volume Bound in `ℝ²⁵`**:
Every compact unit-distance-avoiding subset `K ⊆ [-L/2, L/2]²⁵` (`L > 0`) satisfies
`(volume K).toReal ≤ (99 / 2000000000) * (L + 2)²⁵`. -/
theorem compact_volume_le_99_div_2000000000 {L : ℝ} (hL : 0 < L) {K : Set Space25}
    (hK_comp : IsCompact K) (hK_cube : K ⊆ centeredCube L)
    (hK_avoid : IsUnitDistanceAvoiding K) :
    (volume K).toReal ≤ ((99 : ℝ) / 2000000000) * (L + 2) ^ 25 := by
  have hraw := compact_volume_le_of_covered25D
    cert25D_global_ok cert25D_covered_nonneg hL hK_comp hK_cube hK_avoid
  have hval : ((cert25D.bBoundNum : ℝ) / (W_DEN : ℝ)) = (99 : ℝ) / 2000000000 := by
    unfold cert25D W_DEN
    norm_num
  rwa [hval] at hraw

/-- **Pointwise Measurable Set Upper Density Bound `99 / 2000000000 = 4.95 × 10⁻⁸` in `ℝ²⁵`**:
Every Lebesgue-measurable (`NullMeasurableSet · volume`) subset `A ⊆ ℝ²⁵` avoiding Euclidean
distance `1` has centered-cube upper density at most `99 / 2000000000`. -/
theorem upperCubeDensity_le_99_div_2000000000 {A : Set Space25}
    (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ (99 : ℝ) / 2000000000 := by
  have hraw := upperCubeDensity_le_of_covered25D
    cert25D_global_ok cert25D_covered_nonneg hA_meas hA_avoid
  have hval : ((cert25D.bBoundNum : ℝ) / (W_DEN : ℝ)) = (99 : ℝ) / 2000000000 := by
    unfold cert25D W_DEN
    norm_num
  rwa [hval] at hraw

/-- **Main Supreme Upper Density Theorem in `ℝ²⁵` (`m₁(ℝ²⁵) ≤ 99 / 2000000000 = 4.95 × 10⁻⁸`)**:
The supremum `unitDistanceSupremeDensity` of centered-cube upper densities over all
Lebesgue-measurable unit-distance-avoiding subsets of `ℝ²⁵` is unconditionally at most
`99 / 2000000000`. -/
theorem unitDistanceSupremeDensity_le_99_div_2000000000 :
    unitDistanceSupremeDensity ≤ (99 : ℝ) / 2000000000 := by
  have hraw := unitDistanceSupremeDensity_le_of_covered25D
    cert25D_global_ok cert25D_covered_nonneg
  have hval : ((cert25D.bBoundNum : ℝ) / (W_DEN : ℝ)) = (99 : ℝ) / 2000000000 := by
    unfold cert25D W_DEN
    norm_num
  rwa [hval] at hraw

/-- **Strict `1 / 20202020` Upper Bound on `m₁(ℝ²⁵)` (`m₁(ℝ²⁵) < 1 / 20202020`)**. -/
theorem unitDistanceSupremeDensity_lt_one_div_20202020 :
    unitDistanceSupremeDensity < (1 : ℝ) / 20202020 :=
  lt_of_le_of_lt unitDistanceSupremeDensity_le_99_div_2000000000 (by norm_num)

/-- **Strict Improvement over James Davies's October 8, 2026 24D Slicing Bound (`9.5102091 × 10⁻⁸`)**. -/
theorem unitDistanceSupremeDensity_lt_davies_24d :
    unitDistanceSupremeDensity < (95102091 : ℝ) / 1000000000000000 :=
  lt_of_le_of_lt unitDistanceSupremeDensity_le_99_div_2000000000 (by norm_num)

/-- **Strict Improvement over the 24D Record `23 / 250000000 = 9.2 × 10⁻⁸`**. -/
theorem unitDistanceSupremeDensity_lt_24d_bound :
    unitDistanceSupremeDensity < (23 : ℝ) / 250000000 :=
  lt_of_le_of_lt unitDistanceSupremeDensity_le_99_div_2000000000 (by norm_num)

/-- **No Lebesgue-Measurable `k`-Coloring of `ℝ²⁵` Avoids Unit Distance for `k < 20202021`**. -/
theorem not_exists_measurableUnitDistanceColoring_of_lt_20202021 {k : ℕ} (hk : k < 20202021) :
    ¬ ∃ c : Space25 → Fin k, IsMeasurableUnitDistanceColoring k c := by
  have hk_le : (k : ℝ) ≤ 20202020 := by exact_mod_cast Nat.lt_succ_iff.mp hk
  refine TruthMines.Core.Geometry.EuclideanPeriodization.not_exists_measurable_coloring_of_lt (d := 25)
    unitDistanceSupremeDensity_le_99_div_2000000000 ?_
  calc (k : ℝ) * ((99 : ℝ) / 2000000000)
    _ ≤ 20202020 * ((99 : ℝ) / 2000000000) := by linarith
    _ < 1 := by norm_num

/-- **Main Measurable Chromatic Number Lower Bound (`χ_m(ℝ²⁵) ≥ 20202021`)**:
Every Lebesgue-measurable unit-distance-avoiding coloring of `ℝ²⁵` requires at least `20202021`
colors. -/
theorem measurableChromaticNumber_ge_20202021 :
    20202021 ≤ measurableChromaticNumber :=
  TruthMines.Core.Geometry.EuclideanPeriodization.measurableChromaticNumber_ge_of_supreme_le
    (d := 25) (m := 20202020)
    unitDistanceSupremeDensity_le_99_div_2000000000
    (by norm_num : (0 : ℝ) ≤ (99 : ℝ) / 2000000000)
    (by norm_num : ((20202020 : ℕ) : ℝ) * ((99 : ℝ) / 2000000000) < 1)

end TruthMines.UnitDistanceDensity25D
