module

public import TruthMines.Results.UnitDistanceDensity19D.IntervalSoundness
public import TruthMines.Results.UnitDistanceDensity19D.CertificateData
public import TruthMines.Results.UnitDistanceDensity19D.CertificateBand1
public import TruthMines.Results.UnitDistanceDensity19D.CertificateBand2
public import TruthMines.Results.UnitDistanceDensity19D.CertificateBand3
public import TruthMines.Results.UnitDistanceDensity19D.CertificateBand4
public import TruthMines.Results.UnitDistanceDensity19D.CertificateBand5
public import TruthMines.Results.UnitDistanceDensity19D.CertificateBand6
public import TruthMines.Results.UnitDistanceDensity19D.CertificateBand7
public import TruthMines.Results.UnitDistanceDensity19D.CertificateBand8

/-!
# Unconditional `349 / 125000000 = 0.000002792` Upper Bound on `m₁(ℝ¹⁹)` and `χ_m(ℝ¹⁹) ≥ 358167`

Combines the 19D torus Parseval identity, eight-step odd-dimensional radial-derivative ladder
(`Ω₁₉ → Ω₁₇ → Ω₁₅ → Ω₁₃ → Ω₁₁ → Ω₉ → Ω₇ → Ω₅ → Ω₃`), eight collinear rational hypermetric cuts
across `18` reduced rational radii (`SpectralDual.lean`), fixed-point positive-Horner and
closed-form trigonometric evaluation soundness (`IntervalSoundness.lean`), and the pure-kernel
rational hypermetric certificate (`cert19D_global_ok` and `band1_ok` through `band8_ok` covering
`[1, 3400]` across `4,710` midpoint Taylor intervals at grid resolution `1 / 65536`) to prove
unconditionally:

* `unitDistanceSupremeDensity ≤ 349 / 125000000` (`= 0.000002792`),
* `unitDistanceSupremeDensity < 1 / 358166` (`≈ 0.00000279200147`),
* `upperCubeDensity A ≤ 349 / 125000000` for every Lebesgue-measurable unit-distance-avoiding set
  `A ⊆ ℝ¹⁹`,
* strict improvement over James Davies's October 8, 2026 record
  `29406514 / 10000000000000 = 0.0000029406514` (`arXiv:2610.12301`, Table 1; Carson Crocker's
  October 18, 2026 note `doi:10.5281/zenodo.23452776`, §5 left `d = 19` without a checked
  certificate), and
* `358167 ≤ measurableChromaticNumber` (`χ_m(ℝ¹⁹) ≥ 358167`, raising the measurable chromatic
  number lower bound in dimension 19 by `+18106` colors over Davies's `≥ 340061` and `+356826`
  colors over Bachoc–Passuello–Thiery's `≥ 1341`).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity19D

open MeasureTheory
open TruthMines.Core.Verification.BesselIntervalSoundness

private theorem cert19D_covered_nonneg :
    ∀ {t : ℝ}, (T_GRID : ℝ) / (T_GRID : ℝ) ≤ t →
      t < ((cert19D.tTail * T_GRID : Nat) : ℝ) / (T_GRID : ℝ) →
        0 ≤ realG cert19D t :=
  glue_band_nonneg (T_GRID : ℝ)
    (checkBandChain19D_sound cert19D_global_ok band1Start band1End band1Widths band1_ok)
    (glue_band_nonneg (T_GRID : ℝ)
    (checkBandChain19D_sound cert19D_global_ok band2Start band2End band2Widths band2_ok)
    (glue_band_nonneg (T_GRID : ℝ)
    (checkBandChain19D_sound cert19D_global_ok band3Start band3End band3Widths band3_ok)
    (glue_band_nonneg (T_GRID : ℝ)
    (checkBandChain19D_sound cert19D_global_ok band4Start band4End band4Widths band4_ok)
    (glue_band_nonneg (T_GRID : ℝ)
    (checkBandChain19D_sound cert19D_global_ok band5Start band5End band5Widths band5_ok)
    (glue_band_nonneg (T_GRID : ℝ)
    (checkBandChain19D_sound cert19D_global_ok band6Start band6End band6Widths band6_ok)
    (glue_band_nonneg (T_GRID : ℝ)
    (checkBandChain19D_sound cert19D_global_ok band7Start band7End band7Widths band7_ok)
    (checkBandChain19D_sound cert19D_global_ok band8Start band8End band8Widths band8_ok)))))))

/-- **Compact Unit-Distance-Avoiding Volume Bound in `ℝ¹⁹`**:
Every compact unit-distance-avoiding subset `K ⊆ [-L/2, L/2]¹⁹` (`L > 0`) satisfies
`(volume K).toReal ≤ (349 / 125000000) * (L + 2)¹⁹`. -/
theorem compact_volume_le_349_div_125000000 {L : ℝ} (hL : 0 < L) {K : Set Space19}
    (hK_comp : IsCompact K) (hK_cube : K ⊆ centeredCube L)
    (hK_avoid : IsUnitDistanceAvoiding K) :
    (volume K).toReal ≤ ((349 : ℝ) / 125000000) * (L + 2) ^ 19 := by
  have hraw := compact_volume_le_of_covered19D
    cert19D_global_ok cert19D_covered_nonneg hL hK_comp hK_cube hK_avoid
  have hval : ((cert19D.bBoundNum : ℝ) / (W_DEN : ℝ)) = (349 : ℝ) / 125000000 := by
    unfold cert19D W_DEN
    norm_num
  rwa [hval] at hraw

/-- **Pointwise Measurable Set Upper Density Bound `349 / 125000000 = 0.000002792` in `ℝ¹⁹`**:
Every Lebesgue-measurable (`NullMeasurableSet · volume`) subset `A ⊆ ℝ¹⁹` avoiding Euclidean
distance `1` has centered-cube upper density at most `349 / 125000000`. -/
theorem upperCubeDensity_le_349_div_125000000 {A : Set Space19}
    (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ (349 : ℝ) / 125000000 := by
  have hraw := upperCubeDensity_le_of_covered19D
    cert19D_global_ok cert19D_covered_nonneg hA_meas hA_avoid
  have hval : ((cert19D.bBoundNum : ℝ) / (W_DEN : ℝ)) = (349 : ℝ) / 125000000 := by
    unfold cert19D W_DEN
    norm_num
  rwa [hval] at hraw

/-- **Main Supreme Upper Density Theorem in `ℝ¹⁹` (`m₁(ℝ¹⁹) ≤ 349 / 125000000 = 0.000002792`)**:
The supremum `unitDistanceSupremeDensity` of centered-cube upper densities over all
Lebesgue-measurable unit-distance-avoiding subsets of `ℝ¹⁹` is unconditionally at most
`349 / 125000000`. -/
theorem unitDistanceSupremeDensity_le_349_div_125000000 :
    unitDistanceSupremeDensity ≤ (349 : ℝ) / 125000000 := by
  have hraw := unitDistanceSupremeDensity_le_of_covered19D
    cert19D_global_ok cert19D_covered_nonneg
  have hval : ((cert19D.bBoundNum : ℝ) / (W_DEN : ℝ)) = (349 : ℝ) / 125000000 := by
    unfold cert19D W_DEN
    norm_num
  rwa [hval] at hraw

/-- **Strict `1 / 358166` Upper Bound on `m₁(ℝ¹⁹)` (`m₁(ℝ¹⁹) < 1 / 358166`)**. -/
theorem unitDistanceSupremeDensity_lt_one_div_358166 :
    unitDistanceSupremeDensity < (1 : ℝ) / 358166 :=
  lt_of_le_of_lt unitDistanceSupremeDensity_le_349_div_125000000 (by norm_num)

/-- **Strict Improvement over James Davies's October 8, 2026 Record (`0.0000029406514`)**. -/
theorem unitDistanceSupremeDensity_lt_davies :
    unitDistanceSupremeDensity < (29406514 : ℝ) / 10000000000000 :=
  lt_of_le_of_lt unitDistanceSupremeDensity_le_349_div_125000000 (by norm_num)

/-- **No Lebesgue-Measurable `k`-Coloring of `ℝ¹⁹` Avoids Unit Distance for `k < 358167`**. -/
theorem not_exists_measurableUnitDistanceColoring_of_lt_358167 {k : ℕ} (hk : k < 358167) :
    ¬ ∃ c : Space19 → Fin k, IsMeasurableUnitDistanceColoring k c := by
  have hk_le : (k : ℝ) ≤ 358166 := by exact_mod_cast Nat.lt_succ_iff.mp hk
  refine TruthMines.Core.Geometry.EuclideanPeriodization.not_exists_measurable_coloring_of_lt (d := 19)
    unitDistanceSupremeDensity_le_349_div_125000000 ?_
  calc (k : ℝ) * ((349 : ℝ) / 125000000)
    _ ≤ 358166 * ((349 : ℝ) / 125000000) := by linarith
    _ < 1 := by norm_num

/-- **Main Measurable Chromatic Number Lower Bound (`χ_m(ℝ¹⁹) ≥ 358167`)**:
Every Lebesgue-measurable unit-distance-avoiding coloring of `ℝ¹⁹` requires at least `358167`
colors. -/
theorem measurableChromaticNumber_ge_358167 :
    358167 ≤ measurableChromaticNumber :=
  TruthMines.Core.Geometry.EuclideanPeriodization.measurableChromaticNumber_ge_of_supreme_le
    (d := 19) (m := 358166)
    unitDistanceSupremeDensity_le_349_div_125000000
    (by norm_num : (0 : ℝ) ≤ (349 : ℝ) / 125000000)
    (by norm_num : ((358166 : ℕ) : ℝ) * ((349 : ℝ) / 125000000) < 1)

end TruthMines.Results.UnitDistanceDensity19D
