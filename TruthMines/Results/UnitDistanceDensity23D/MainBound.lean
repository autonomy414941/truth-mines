module

public import TruthMines.Results.UnitDistanceDensity23D.IntervalSoundness
public import TruthMines.Results.UnitDistanceDensity23D.CertificateData
public import TruthMines.Results.UnitDistanceDensity23D.CertificateBand1
public import TruthMines.Results.UnitDistanceDensity23D.CertificateBand2
public import TruthMines.Results.UnitDistanceDensity23D.CertificateBand3
public import TruthMines.Results.UnitDistanceDensity23D.CertificateBand4
public import TruthMines.Results.UnitDistanceDensity23D.CertificateBand5
public import TruthMines.Results.UnitDistanceDensity23D.CertificateBand6
public import TruthMines.Results.UnitDistanceDensity23D.CertificateBand7
public import TruthMines.Results.UnitDistanceDensity23D.CertificateBand8
public import TruthMines.Results.UnitDistanceDensity23D.CertificateBand9
public import TruthMines.Results.UnitDistanceDensity23D.CertificateBand10

/-!
# Unconditional `17 / 100000000 = 0.00000017` Upper Bound on `m₁(ℝ²³)` and `χ_m(ℝ²³) ≥ 5882353`

Combines the 23D torus Parseval identity, ten-step odd-dimensional radial-derivative ladder
(`Ω₂₃ → Ω₂₁ → Ω₁₉ → Ω₁₇ → Ω₁₅ → Ω₁₃ → Ω₁₁ → Ω₉ → Ω₇ → Ω₅ → Ω₃`), six collinear rational
hypermetric cuts across `15` reduced rational radii (`SpectralDual.lean`), fixed-point
positive-Horner and closed-form trigonometric evaluation soundness (`IntervalSoundness.lean`),
and the pure-kernel rational hypermetric certificate (`cert23D_global_ok` and `band1_ok` through
`band10_ok` covering `[1/2, 3700]` across `8,490` midpoint Taylor intervals at grid resolution
`1 / 65536`) to prove unconditionally:

* `unitDistanceSupremeDensity ≤ 17 / 100000000` (`= 1.7 × 10⁻⁷`),
* `unitDistanceSupremeDensity < 1 / 5882352` (`≈ 1.70000027 × 10⁻⁷`),
* `upperCubeDensity A ≤ 17 / 100000000` for every Lebesgue-measurable unit-distance-avoiding set
  `A ⊆ ℝ²³`,
* strict improvements over both James Davies's October 8, 2026 record
  `17655897 / 100000000000000 = 1.7655897 × 10⁻⁷` (`arXiv:2610.12301`, Table 1) and Carson
  Crocker's October 18, 2026 record `1726823 / 10000000000000 = 1.726823 × 10⁻⁷`
  (`doi:10.5281/zenodo.23452776`, Table 2), and
* `5882353 ≤ measurableChromaticNumber` (`χ_m(ℝ²³) ≥ 5882353`, raising the measurable chromatic
  number lower bound in dimension 23 by `+91371` colors over Crocker's `≥ 5790982`, `+218522`
  colors over Davies's `≥ 5663831`, and `+5877641` colors over Bachoc–Passuello–Thiery's `≥ 4712`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity23D

open MeasureTheory
open TruthMines.Core.Verification.BesselIntervalSoundness

private theorem cert23D_covered_nonneg :
    ∀ {t : ℝ}, (T_HALF : ℝ) / (T_GRID : ℝ) ≤ t →
      t < ((cert23D.tTail * T_GRID : Nat) : ℝ) / (T_GRID : ℝ) →
        0 ≤ realG cert23D t :=
  glue_band_nonneg (T_GRID : ℝ)
    (checkBandChain23D_sound cert23D_global_ok band1Start band1End band1Widths band1_ok)
    (glue_band_nonneg (T_GRID : ℝ)
    (checkBandChain23D_sound cert23D_global_ok band2Start band2End band2Widths band2_ok)
    (glue_band_nonneg (T_GRID : ℝ)
    (checkBandChain23D_sound cert23D_global_ok band3Start band3End band3Widths band3_ok)
    (glue_band_nonneg (T_GRID : ℝ)
    (checkBandChain23D_sound cert23D_global_ok band4Start band4End band4Widths band4_ok)
    (glue_band_nonneg (T_GRID : ℝ)
    (checkBandChain23D_sound cert23D_global_ok band5Start band5End band5Widths band5_ok)
    (glue_band_nonneg (T_GRID : ℝ)
    (checkBandChain23D_sound cert23D_global_ok band6Start band6End band6Widths band6_ok)
    (glue_band_nonneg (T_GRID : ℝ)
    (checkBandChain23D_sound cert23D_global_ok band7Start band7End band7Widths band7_ok)
    (glue_band_nonneg (T_GRID : ℝ)
    (checkBandChain23D_sound cert23D_global_ok band8Start band8End band8Widths band8_ok)
    (glue_band_nonneg (T_GRID : ℝ)
    (checkBandChain23D_sound cert23D_global_ok band9Start band9End band9Widths band9_ok)
    (checkBandChain23D_sound cert23D_global_ok band10Start band10End band10Widths band10_ok)))))))))

/-- **Compact Unit-Distance-Avoiding Volume Bound in `ℝ²³`**:
Every compact unit-distance-avoiding subset `K ⊆ [-L/2, L/2]²³` (`L > 0`) satisfies
`(volume K).toReal ≤ (17 / 100000000) * (L + 2)²³`. -/
theorem compact_volume_le_17_div_100000000 {L : ℝ} (hL : 0 < L) {K : Set Space23}
    (hK_comp : IsCompact K) (hK_cube : K ⊆ centeredCube L)
    (hK_avoid : IsUnitDistanceAvoiding K) :
    (volume K).toReal ≤ ((17 : ℝ) / 100000000) * (L + 2) ^ 23 := by
  have hraw := compact_volume_le_of_covered23D
    cert23D_global_ok cert23D_covered_nonneg hL hK_comp hK_cube hK_avoid
  have hval : ((cert23D.bBoundNum : ℝ) / (W_DEN : ℝ)) = (17 : ℝ) / 100000000 := by
    unfold cert23D W_DEN
    norm_num
  rwa [hval] at hraw

/-- **Pointwise Measurable Set Upper Density Bound `17 / 100000000 = 0.00000017` in `ℝ²³`**:
Every Lebesgue-measurable (`NullMeasurableSet · volume`) subset `A ⊆ ℝ²³` avoiding Euclidean
distance `1` has centered-cube upper density at most `17 / 100000000`. -/
theorem upperCubeDensity_le_17_div_100000000 {A : Set Space23}
    (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ (17 : ℝ) / 100000000 := by
  have hraw := upperCubeDensity_le_of_covered23D
    cert23D_global_ok cert23D_covered_nonneg hA_meas hA_avoid
  have hval : ((cert23D.bBoundNum : ℝ) / (W_DEN : ℝ)) = (17 : ℝ) / 100000000 := by
    unfold cert23D W_DEN
    norm_num
  rwa [hval] at hraw

/-- **Main Supreme Upper Density Theorem in `ℝ²³` (`m₁(ℝ²³) ≤ 17 / 100000000 = 0.00000017`)**:
The supremum `unitDistanceSupremeDensity` of centered-cube upper densities over all
Lebesgue-measurable unit-distance-avoiding subsets of `ℝ²³` is unconditionally at most
`17 / 100000000`. -/
theorem unitDistanceSupremeDensity_le_17_div_100000000 :
    unitDistanceSupremeDensity ≤ (17 : ℝ) / 100000000 := by
  have hraw := unitDistanceSupremeDensity_le_of_covered23D
    cert23D_global_ok cert23D_covered_nonneg
  have hval : ((cert23D.bBoundNum : ℝ) / (W_DEN : ℝ)) = (17 : ℝ) / 100000000 := by
    unfold cert23D W_DEN
    norm_num
  rwa [hval] at hraw

/-- **Strict `1 / 5882352` Upper Bound on `m₁(ℝ²³)` (`m₁(ℝ²³) < 1 / 5882352`)**. -/
theorem unitDistanceSupremeDensity_lt_one_div_5882352 :
    unitDistanceSupremeDensity < (1 : ℝ) / 5882352 :=
  lt_of_le_of_lt unitDistanceSupremeDensity_le_17_div_100000000 (by norm_num)

/-- **Strict Improvement over James Davies's October 8, 2026 Record (`1.7655897 × 10⁻⁷`)**. -/
theorem unitDistanceSupremeDensity_lt_davies :
    unitDistanceSupremeDensity < (17655897 : ℝ) / 100000000000000 :=
  lt_of_le_of_lt unitDistanceSupremeDensity_le_17_div_100000000 (by norm_num)

/-- **Strict Improvement over Carson Crocker's October 18, 2026 Record (`1.726823 × 10⁻⁷`)**. -/
theorem unitDistanceSupremeDensity_lt_crocker :
    unitDistanceSupremeDensity < (1726823 : ℝ) / 10000000000000 :=
  lt_of_le_of_lt unitDistanceSupremeDensity_le_17_div_100000000 (by norm_num)

/-- **No Lebesgue-Measurable `k`-Coloring of `ℝ²³` Avoids Unit Distance for `k < 5882353`**. -/
theorem not_exists_measurableUnitDistanceColoring_of_lt_5882353 {k : ℕ} (hk : k < 5882353) :
    ¬ ∃ c : Space23 → Fin k, IsMeasurableUnitDistanceColoring k c := by
  have hk_le : (k : ℝ) ≤ 5882352 := by exact_mod_cast Nat.lt_succ_iff.mp hk
  refine TruthMines.Core.Geometry.EuclideanPeriodization.not_exists_measurable_coloring_of_lt (d := 23)
    unitDistanceSupremeDensity_le_17_div_100000000 ?_
  calc (k : ℝ) * ((17 : ℝ) / 100000000)
    _ ≤ 5882352 * ((17 : ℝ) / 100000000) := by linarith
    _ < 1 := by norm_num

/-- **Main Measurable Chromatic Number Lower Bound (`χ_m(ℝ²³) ≥ 5882353`)**:
Every Lebesgue-measurable unit-distance-avoiding coloring of `ℝ²³` requires at least `5882353`
colors. -/
theorem measurableChromaticNumber_ge_5882353 :
    5882353 ≤ measurableChromaticNumber :=
  TruthMines.Core.Geometry.EuclideanPeriodization.measurableChromaticNumber_ge_of_supreme_le
    (d := 23) (m := 5882352)
    unitDistanceSupremeDensity_le_17_div_100000000
    (by norm_num : (0 : ℝ) ≤ (17 : ℝ) / 100000000)
    (by norm_num : ((5882352 : ℕ) : ℝ) * ((17 : ℝ) / 100000000) < 1)

end TruthMines.UnitDistanceDensity23D
