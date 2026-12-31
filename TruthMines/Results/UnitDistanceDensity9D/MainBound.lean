module

public import TruthMines.Results.UnitDistanceDensity9D.BesselExtremalProfile

/-!
# Closed-Form World-Record Upper Bound on `m₁(ℝ⁹)` and Measurable Chromatic Bound `χ_m(ℝ⁹) ≥ 357`

Combines the nine-dimensional torus spectral dual theorem (`SpectralDual.lean`) with the exact
two-Bessel-root extremal dual profile `H₉*` (`BesselExtremalProfile.lean`) to prove:

1. `unitDistanceSupremeDensity ≤ besselDualOpt` (`m₁(ℝ⁹) ≤ B₉* = 0.0028018681354618317...`),
2. `unitDistanceSupremeDensity < 14009341 / 5000000000 = 0.0028018682`,
3. `unitDistanceSupremeDensity < 14009487 / 5000000000 = 0.0028018974` (strictly improving the
   October 8, 2026 world-record upper bound of James Davies, `arXiv:2610.12301v1`, Table 1),
4. `357 ≤ measurableChromaticNumber` (`χ_m(ℝ⁹) ≥ 357`), establishing the first formal Lean 4 lower
   bound matching the sharpest known chromatic bound for `ℝ⁹`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity9D

open MeasureTheory

/-- **Compact Unit-Distance-Avoiding Volume Bound in `ℝ⁹`**:
Every compact unit-distance-avoiding subset `K ⊆ [-L/2, L/2]⁹` (`L > 0`) satisfies
`(volume K).toReal ≤ besselDualOpt * (L + 2)⁹`. -/
theorem compact_volume_le_besselDualOpt {L : ℝ} (hL : 0 < L) {K : Set Space9}
    (hK_comp : IsCompact K) (hK_cube : K ⊆ centeredCube L) (hK_avoid : IsUnitDistanceAvoiding K) :
    (volume K).toReal ≤ besselDualOpt * (L + 2) ^ 9 :=
  compact_volume_le_of_dualProfile besselDualOpt_pos.le c9Opt c7Opt c5Opt c3Opt besselDualOpt []
    (by simpa [extremalProfile] using extremalProfile_zero.ge)
    (fun t ht => extremalProfile_nonneg ht.le)
    hL hK_comp hK_cube hK_avoid

/-- **Measurable Set Upper Density Bound in `ℝ⁹`**:
Every Lebesgue-measurable unit-distance-avoiding set `A ⊆ ℝ⁹` satisfies
`upperCubeDensity A ≤ besselDualOpt`. -/
theorem upperCubeDensity_le_besselDualOpt {A : Set Space9}
    (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ besselDualOpt :=
  upperCubeDensity_le_of_dualProfile besselDualOpt_pos.le c9Opt c7Opt c5Opt c3Opt besselDualOpt []
    (by simpa [extremalProfile] using extremalProfile_zero.ge)
    (fun t ht => extremalProfile_nonneg ht.le)
    hA_meas hA_avoid

/-- **Exact Two-Bessel-Root World-Record Upper Bound on `m₁(ℝ⁹)`**:
`unitDistanceSupremeDensity ≤ besselDualOpt`. -/
theorem unitDistanceSupremeDensity_le_besselDualOpt :
    unitDistanceSupremeDensity ≤ besselDualOpt :=
  unitDistanceSupremeDensity_le_of_dualProfile
    besselDualOpt_pos.le c9Opt c7Opt c5Opt c3Opt besselDualOpt []
    (by simpa [extremalProfile] using extremalProfile_zero.ge)
    (fun t ht => extremalProfile_nonneg ht.le)

/-- **Certified Rational World-Record Upper Bound on `m₁(ℝ⁹)`**:
`unitDistanceSupremeDensity < 14009341 / 5000000000 = 0.0028018682`. -/
theorem unitDistanceSupremeDensity_lt_rational :
    unitDistanceSupremeDensity < (14009341 : ℝ) / 5000000000 :=
  lt_of_le_of_lt unitDistanceSupremeDensity_le_besselDualOpt besselDualOpt_lt

/-- **Strict Improvement over James Davies' October 2026 World-Record Bound `0.0028018974`**:
`unitDistanceSupremeDensity < 14009487 / 5000000000 = 0.0028018974`. -/
theorem unitDistanceSupremeDensity_lt_davies :
    unitDistanceSupremeDensity < (14009487 : ℝ) / 5000000000 :=
  lt_trans unitDistanceSupremeDensity_lt_rational (by norm_num)

/-- Every Lebesgue-measurable unit-distance-avoiding set `A ⊆ ℝ⁹` satisfies
`upperCubeDensity A < 14009341 / 5000000000`. -/
theorem upperCubeDensity_lt_rational {A : Set Space9}
    (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A < (14009341 : ℝ) / 5000000000 :=
  lt_of_le_of_lt (upperCubeDensity_le_besselDualOpt hA_meas hA_avoid) besselDualOpt_lt

/-- **No Proper Lebesgue-Measurable `356`-Coloring of `ℝ⁹` Exists**. -/
theorem not_exists_measurable_coloring_356 :
    ¬ ∃ c : Space9 → Fin 356, IsMeasurableUnitDistanceColoring 356 c :=
  TruthMines.Core.Geometry.EuclideanPeriodization.not_exists_measurable_coloring_of_lt (d := 9)
    unitDistanceSupremeDensity_lt_rational.le (by norm_num)

/-- Every proper Lebesgue-measurable `k`-coloring of `ℝ⁹` requires at least `357` colors. -/
theorem card_ge_357_of_measurable_coloring {k : ℕ} {c : Space9 → Fin k}
    (hc : IsMeasurableUnitDistanceColoring k c) :
    357 ≤ k :=
  TruthMines.Core.Geometry.EuclideanPeriodization.card_ge_of_measurable_coloring (d := 9) (m := 356) hc
    unitDistanceSupremeDensity_lt_rational.le (by norm_num) (by norm_num)

/-- **Measurable Chromatic Number Lower Bound for Nine-Dimensional Euclidean Space**:
`357 ≤ measurableChromaticNumber` (`χ_m(ℝ⁹) ≥ 357`). -/
theorem measurableChromaticNumber_ge_357 :
    357 ≤ measurableChromaticNumber :=
  TruthMines.Core.Geometry.EuclideanPeriodization.measurableChromaticNumber_ge_of_supreme_le
    (d := 9) (m := 356)
    unitDistanceSupremeDensity_lt_rational.le (by norm_num) (by norm_num)

end TruthMines.Results.UnitDistanceDensity9D
