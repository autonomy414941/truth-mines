module

public import TruthMines.Results.UnitDistanceDensity13D.BesselExtremalProfile

/-!
# Closed-Form World-Record Upper Bound on `m₁(ℝ¹³)` and Measurable Chromatic Bound `χ_m(ℝ¹³) ≥ 5616`

Combines the thirteen-dimensional torus spectral dual theorem (`SpectralDual.lean`) with the exact
non-consecutive `(z₁, z₂, z₅)` Bessel extremal dual profile `H₁₃*` (`BesselExtremalProfile.lean`)
to prove:

1. `unitDistanceSupremeDensity ≤ besselDualOpt` (`m₁(ℝ¹³) ≤ B₁₃* = 0.00017808471255195103...`),
2. `unitDistanceSupremeDensity < 890424 / 5000000000 = 0.0001780848`,
3. `unitDistanceSupremeDensity < 178119 / 1000178119` (`≈ 0.00017808727927`, strictly improving the
   October 8, 2026 world-record upper bound of James Davies, `arXiv:2610.12301v1`, Table 1),
4. `5616 ≤ measurableChromaticNumber` (`χ_m(ℝ¹³) ≥ 5616`), establishing the first formal Lean 4
   proof of `χ_m(ℝ¹³) ≥ 5616`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.UnitDistanceDensity13D

open MeasureTheory

/-- **Compact Unit-Distance-Avoiding Volume Bound in `ℝ¹³`**:
Every compact unit-distance-avoiding subset `K ⊆ [-L/2, L/2]¹³` (`L > 0`) satisfies
`(volume K).toReal ≤ besselDualOpt * (L + 2)¹³`. -/
theorem compact_volume_le_besselDualOpt {L : ℝ} (hL : 0 < L) {K : Set Space13}
    (hK_comp : IsCompact K) (hK_cube : K ⊆ centeredCube L) (hK_avoid : IsUnitDistanceAvoiding K) :
    (volume K).toReal ≤ besselDualOpt * (L + 2) ^ 13 :=
  compact_volume_le_of_dualProfile besselDualOpt_pos.le
    c13Opt c11Opt c9Opt c7Opt c5Opt c3Opt besselDualOpt []
    (by simpa [extremalProfile] using extremalProfile_zero.ge)
    (fun t ht => extremalProfile_nonneg ht.le)
    hL hK_comp hK_cube hK_avoid

/-- **Measurable Set Upper Density Bound in `ℝ¹³`**:
Every Lebesgue-measurable unit-distance-avoiding set `A ⊆ ℝ¹³` satisfies
`upperCubeDensity A ≤ besselDualOpt`. -/
theorem upperCubeDensity_le_besselDualOpt {A : Set Space13}
    (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ besselDualOpt :=
  upperCubeDensity_le_of_dualProfile besselDualOpt_pos.le
    c13Opt c11Opt c9Opt c7Opt c5Opt c3Opt besselDualOpt []
    (by simpa [extremalProfile] using extremalProfile_zero.ge)
    (fun t ht => extremalProfile_nonneg ht.le)
    hA_meas hA_avoid

/-- **Exact Three-Bessel-Root World-Record Upper Bound on `m₁(ℝ¹³)`**:
`unitDistanceSupremeDensity ≤ besselDualOpt`. -/
theorem unitDistanceSupremeDensity_le_besselDualOpt_aux :
    unitDistanceSupremeDensity ≤ besselDualOpt :=
  unitDistanceSupremeDensity_le_of_dualProfile besselDualOpt_pos.le
    c13Opt c11Opt c9Opt c7Opt c5Opt c3Opt besselDualOpt []
    (by simpa [extremalProfile] using extremalProfile_zero.ge)
    (fun t ht => extremalProfile_nonneg ht.le)

/-- **Certified Rational World-Record Upper Bound on `m₁(ℝ¹³)`**:
`unitDistanceSupremeDensity < 890424 / 5000000000 = 0.0001780848`. -/
theorem unitDistanceSupremeDensity_lt_rational_aux :
    unitDistanceSupremeDensity < (890424 : ℝ) / 5000000000 :=
  lt_of_le_of_lt unitDistanceSupremeDensity_le_besselDualOpt_aux besselDualOpt_lt

/-- **Strict Improvement over James Davies's October 8, 2026 World-Record Bound**:
`unitDistanceSupremeDensity < 178119 / 1000178119` (`≈ 0.00017808727927`, Table 1 of
`arXiv:2610.12301v1`). -/
theorem unitDistanceSupremeDensity_lt_davies_aux :
    unitDistanceSupremeDensity < (178119 : ℝ) / 1000178119 :=
  lt_trans unitDistanceSupremeDensity_lt_rational_aux (by norm_num)

/-- Every Lebesgue-measurable unit-distance-avoiding set `A ⊆ ℝ¹³` satisfies
`upperCubeDensity A < 890424 / 5000000000`. -/
theorem upperCubeDensity_lt_rational {A : Set Space13}
    (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A < (890424 : ℝ) / 5000000000 :=
  lt_of_le_of_lt (upperCubeDensity_le_besselDualOpt hA_meas hA_avoid) besselDualOpt_lt

/-- **No Proper Lebesgue-Measurable `5615`-Coloring of `ℝ¹³` Exists**. -/
theorem not_exists_measurable_coloring_5615 :
    ¬ ∃ c : Space13 → Fin 5615, IsMeasurableUnitDistanceColoring 5615 c :=
  TruthMines.Core.Geometry.EuclideanPeriodization.not_exists_measurable_coloring_of_lt (d := 13)
    unitDistanceSupremeDensity_lt_rational_aux.le (by norm_num)

/-- Every proper Lebesgue-measurable `k`-coloring of `ℝ¹³` requires at least `5616` colors. -/
theorem card_ge_5616_of_measurable_coloring
    {k : ℕ} {c : Space13 → Fin k}
    (hc : IsMeasurableUnitDistanceColoring k c) :
    5616 ≤ k :=
  TruthMines.Core.Geometry.EuclideanPeriodization.card_ge_of_measurable_coloring (d := 13) (m := 5615) hc
    unitDistanceSupremeDensity_lt_rational_aux.le (by norm_num) (by norm_num)

/-- **Measurable Chromatic Number Lower Bound for Thirteen-Dimensional Euclidean Space**:
`5616 ≤ measurableChromaticNumber` (`χ_m(ℝ¹³) ≥ 5616`). -/
theorem measurableChromaticNumber_ge_5616_aux :
    5616 ≤ measurableChromaticNumber :=
  TruthMines.Core.Geometry.EuclideanPeriodization.measurableChromaticNumber_ge_of_supreme_le
    (d := 13) (m := 5615)
    unitDistanceSupremeDensity_lt_rational_aux.le (by norm_num) (by norm_num)

end TruthMines.Results.UnitDistanceDensity13D
