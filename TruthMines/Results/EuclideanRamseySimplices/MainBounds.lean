module

public import TruthMines.Results.EuclideanRamseySimplices.Defs

import TruthMines.Results.EuclideanRamseySimplices.BesselMinima
import TruthMines.Results.EuclideanRamseySimplices.LinkSphereE8
import TruthMines.Results.EuclideanRamseySimplices.LinkSphereLeech
import TruthMines.Results.EuclideanRamseySimplices.SpectralDual
import Mathlib.Tactic.NormNum

/-!
# Higher-Dimensional Euclidean Ramsey Simplex-Avoiding Density & Measurable Chromatic Bounds

Combines the isotropic `O(d)` rotational frame and spherical Bessel spectral dual master theorem
(`SpectralDual`), certified global spherical Bessel minima (`BesselMinima`), and spherical
clique-free certificates on the 8D `E₈` Gosset shell (`LinkSphereE8`) and the 24D Leech minimal
shell (`LinkSphereLeech`) to establish 8 unconditional density upper bounds on
`unitSimplexSupremeDensity d k` (`α(ℝ^d, k)`) and 4 unconditional lower bounds on
`measurableSimplexChromaticNumber d k` (`χ_m(ℝ^d, k)`):

* For `d = 8` (`k = 4..9`), every bound strictly improves the corresponding published entry in
  Table 1 (p. 3315) of Castro-Silva, de Oliveira Filho, Slot, and Vallentin (*Proc. Amer. Math.
  Soc.* **150** (2022), 3307–3322, `arXiv:2106.09360v2`), as well as the measurable chromatic lower
  bounds `⌈1 / ϑ(ℝ⁸, k)⌉` implied by `ϑ(ℝ⁸, k)` at `(8, 4)` and `(8, 7)`.
* For `d = 24` (`k ∈ {5, 6}`), which lies beyond Table 1's `2 ≤ d ≤ 10` tabulation, every bound
  strictly improves the exact evaluation of Castro-Silva et al.'s closed-form recursive Lovász
  theta formula (`Theorem 2.2`, Eqs. `(6)`–`(7)` with `M₂₄(1/2) = -1/230`, `M₂₃(1/3) = -1/99`,
  `M₂₂(1/4) = -1/56`, `M₂₁(1/5) = -13/625` giving `ϑ(S²³, 4, 1/2) = 3/95` and
  `ϑ(S²³, 5, 1/2) = 311/6061`, substituted into `Theorem 3.2` with
  `m₂₄ = min_{u ≥ 0} Ω₂₄(u) ≈ -0.000475353` to give `ϑ(ℝ²⁴, 5) ≈ 0.0320391` and
  `ϑ(ℝ²⁴, 6) ≈ 0.0517624`), together with the implied chromatic bounds
  `⌈1 / ϑ(ℝ²⁴, 5)⌉ = 32` and `⌈1 / ϑ(ℝ²⁴, 6)⌉ = 20`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.EuclideanRamseySimplices

open MeasureTheory
open TruthMines.Core.Geometry.EuclideanPeriodization

/-! ## 1. Eight-Dimensional `E₈` Regular `k`-Simplex Bounds (`d = 8, k = 4..9`) -/

/-- **Unconditional Upper Bound `α(ℝ⁸, 4) ≤ 791 / 5000 = 0.1582 < 1 / 6`**
(improving `0.18405` in Castro-Silva et al. (2022), Table 1). -/
theorem unitSimplexSupremeDensity_8D_k4_le :
    unitSimplexSupremeDensity 8 4 ≤ 791 / 5000 :=
  unitSimplexSupremeDensity_le_of_sphericalCode_and_omegaMin (by norm_num) (by norm_num)
    isSphericalCliqueFreeCode_e8_m3 (by norm_num) sphericalOmega_eight_ge (by norm_num)

theorem upperCubeDensity_8D_k4_le {E : Set (Space 8)}
    (hE_meas : NullMeasurableSet E volume) (hE_avoid : IsUnitSimplexAvoiding 4 E) :
    upperCubeDensity E ≤ 791 / 5000 :=
  upperCubeDensity_simplex_le_of_sphericalCode_and_omegaMin (by norm_num) (by norm_num)
    isSphericalCliqueFreeCode_e8_m3 (by norm_num) sphericalOmega_eight_ge (by norm_num)
    hE_meas hE_avoid

/-- **Unconditional Measurable Chromatic Lower Bound `χ_m(ℝ⁸, 4) ≥ 7`**
(improving the lower bound `⌈1 / 0.18405⌉ = 6` implied by Table 1 of Castro-Silva et al. (2022)). -/
theorem measurableSimplexChromaticNumber_8D_k4_ge_7 :
    7 ≤ measurableSimplexChromaticNumber 8 4 :=
  measurableSimplexChromaticNumber_ge_of_supreme_le (m := 6) (by norm_num)
    unitSimplexSupremeDensity_8D_k4_le (by norm_num) (by norm_num)

/-- **Unconditional Upper Bound `α(ℝ⁸, 5) ≤ 2553 / 10000 = 0.2553`**
(improving `0.27471` in Castro-Silva et al. (2022), Table 1). -/
theorem unitSimplexSupremeDensity_8D_k5_le :
    unitSimplexSupremeDensity 8 5 ≤ 2553 / 10000 :=
  unitSimplexSupremeDensity_le_of_sphericalCode_and_omegaMin (by norm_num) (by norm_num)
    isSphericalCliqueFreeCode_e8_m4 (by norm_num) sphericalOmega_eight_ge (by norm_num)

theorem upperCubeDensity_8D_k5_le {E : Set (Space 8)}
    (hE_meas : NullMeasurableSet E volume) (hE_avoid : IsUnitSimplexAvoiding 5 E) :
    upperCubeDensity E ≤ 2553 / 10000 :=
  upperCubeDensity_simplex_le_of_sphericalCode_and_omegaMin (by norm_num) (by norm_num)
    isSphericalCliqueFreeCode_e8_m4 (by norm_num) sphericalOmega_eight_ge (by norm_num)
    hE_meas hE_avoid

/-- **Unconditional Upper Bound `α(ℝ⁸, 6) ≤ 141 / 400 = 0.3525`**
(improving `0.39559` in Castro-Silva et al. (2022), Table 1). -/
theorem unitSimplexSupremeDensity_8D_k6_le :
    unitSimplexSupremeDensity 8 6 ≤ 141 / 400 :=
  unitSimplexSupremeDensity_le_of_sphericalCode_and_omegaMin (by norm_num) (by norm_num)
    isSphericalCliqueFreeCode_e8_m5 (by norm_num) sphericalOmega_eight_ge (by norm_num)

theorem upperCubeDensity_8D_k6_le {E : Set (Space 8)}
    (hE_meas : NullMeasurableSet E volume) (hE_avoid : IsUnitSimplexAvoiding 6 E) :
    upperCubeDensity E ≤ 141 / 400 :=
  upperCubeDensity_simplex_le_of_sphericalCode_and_omegaMin (by norm_num) (by norm_num)
    isSphericalCliqueFreeCode_e8_m5 (by norm_num) sphericalOmega_eight_ge (by norm_num)
    hE_meas hE_avoid

/-- **Unconditional Upper Bound `α(ℝ⁸, 7) ≤ 241 / 500 = 0.482 < 1 / 2`**
(improving `0.53374` in Castro-Silva et al. (2022), Table 1). -/
theorem unitSimplexSupremeDensity_8D_k7_le :
    unitSimplexSupremeDensity 8 7 ≤ 241 / 500 :=
  unitSimplexSupremeDensity_le_of_sphericalCode_and_omegaMin (by norm_num) (by norm_num)
    isSphericalCliqueFreeCode_e8_m6 (by norm_num) sphericalOmega_eight_ge (by norm_num)

theorem upperCubeDensity_8D_k7_le {E : Set (Space 8)}
    (hE_meas : NullMeasurableSet E volume) (hE_avoid : IsUnitSimplexAvoiding 7 E) :
    upperCubeDensity E ≤ 241 / 500 :=
  upperCubeDensity_simplex_le_of_sphericalCode_and_omegaMin (by norm_num) (by norm_num)
    isSphericalCliqueFreeCode_e8_m6 (by norm_num) sphericalOmega_eight_ge (by norm_num)
    hE_meas hE_avoid

/-- **Unconditional Measurable Chromatic Lower Bound `χ_m(ℝ⁸, 7) ≥ 3`** (breaking the `1 / 2`
barrier from `0.53374` in Table 1 of Castro-Silva et al. (2022) and ruling out Lebesgue-measurable
`2`-colorings). -/
theorem measurableSimplexChromaticNumber_8D_k7_ge_3 :
    3 ≤ measurableSimplexChromaticNumber 8 7 :=
  measurableSimplexChromaticNumber_ge_of_supreme_le (m := 2) (by norm_num)
    unitSimplexSupremeDensity_8D_k7_le (by norm_num) (by norm_num)

/-- **Unconditional Upper Bound `α(ℝ⁸, 8) ≤ 6601 / 10000 = 0.6601`**
(improving `0.68268` in Castro-Silva et al. (2022), Table 1). -/
theorem unitSimplexSupremeDensity_8D_k8_le :
    unitSimplexSupremeDensity 8 8 ≤ 6601 / 10000 :=
  unitSimplexSupremeDensity_le_of_sphericalCode_and_omegaMin (by norm_num) (by norm_num)
    isSphericalCliqueFreeCode_e8_m7 (by norm_num) sphericalOmega_eight_ge (by norm_num)

theorem upperCubeDensity_8D_k8_le {E : Set (Space 8)}
    (hE_meas : NullMeasurableSet E volume) (hE_avoid : IsUnitSimplexAvoiding 8 E) :
    upperCubeDensity E ≤ 6601 / 10000 :=
  upperCubeDensity_simplex_le_of_sphericalCode_and_omegaMin (by norm_num) (by norm_num)
    isSphericalCliqueFreeCode_e8_m7 (by norm_num) sphericalOmega_eight_ge (by norm_num)
    hE_meas hE_avoid

/-- **Unconditional Upper Bound `α(ℝ⁸, 9) ≤ 4029 / 5000 = 0.8058`**
(improving `0.83882` in Castro-Silva et al. (2022), Table 1). -/
theorem unitSimplexSupremeDensity_8D_k9_le :
    unitSimplexSupremeDensity 8 9 ≤ 4029 / 5000 :=
  unitSimplexSupremeDensity_le_of_sphericalCode_and_omegaMin (by norm_num) (by norm_num)
    isSphericalCliqueFreeCode_e8_m8 (by norm_num) sphericalOmega_eight_ge (by norm_num)

theorem upperCubeDensity_8D_k9_le {E : Set (Space 8)}
    (hE_meas : NullMeasurableSet E volume) (hE_avoid : IsUnitSimplexAvoiding 9 E) :
    upperCubeDensity E ≤ 4029 / 5000 :=
  upperCubeDensity_simplex_le_of_sphericalCode_and_omegaMin (by norm_num) (by norm_num)
    isSphericalCliqueFreeCode_e8_m8 (by norm_num) sphericalOmega_eight_ge (by norm_num)
    hE_meas hE_avoid

/-! ## 2. Twenty-Four-Dimensional Leech Regular `k`-Simplex Bounds (`d = 24, k ∈ {5, 6}`) -/

/-- **Unconditional Upper Bound `α(ℝ²⁴, 5) ≤ 2579 / 100000 = 0.02579 < 1 / 38`**
(improving `ϑ(ℝ²⁴, 5) = (3 / 95 - m₂₄) / (1 - m₂₄) ≈ 0.0320391` evaluated from Theorems 2.2 and
3.2 of Castro-Silva et al. (2022)). -/
theorem unitSimplexSupremeDensity_24D_k5_le :
    unitSimplexSupremeDensity 24 5 ≤ 2579 / 100000 :=
  unitSimplexSupremeDensity_le_of_sphericalCode_and_omegaMin (by norm_num) (by norm_num)
    isSphericalCliqueFreeCode_leech_m4 (by norm_num) sphericalOmega_twentyFour_ge (by norm_num)

theorem upperCubeDensity_24D_k5_le {E : Set (Space 24)}
    (hE_meas : NullMeasurableSet E volume) (hE_avoid : IsUnitSimplexAvoiding 5 E) :
    upperCubeDensity E ≤ 2579 / 100000 :=
  upperCubeDensity_simplex_le_of_sphericalCode_and_omegaMin (by norm_num) (by norm_num)
    isSphericalCliqueFreeCode_leech_m4 (by norm_num) sphericalOmega_twentyFour_ge (by norm_num)
    hE_meas hE_avoid

/-- **Unconditional Measurable Chromatic Lower Bound `χ_m(ℝ²⁴, 5) ≥ 39`**
(improving the lower bound `⌈1 / ϑ(ℝ²⁴, 5)⌉ = 32` implied by Theorems 2.2 and 3.2 of
Castro-Silva et al. (2022) by `+7` colors). -/
theorem measurableSimplexChromaticNumber_24D_k5_ge_39 :
    39 ≤ measurableSimplexChromaticNumber 24 5 :=
  measurableSimplexChromaticNumber_ge_of_supreme_le (m := 38) (by norm_num)
    unitSimplexSupremeDensity_24D_k5_le (by norm_num) (by norm_num)

/-- **Unconditional Upper Bound `α(ℝ²⁴, 6) ≤ 457 / 10000 = 0.0457 < 1 / 21`**
(improving `ϑ(ℝ²⁴, 6) = (311 / 6061 - m₂₄) / (1 - m₂₄) ≈ 0.0517624` evaluated from Theorems 2.2
and 3.2 of Castro-Silva et al. (2022)). -/
theorem unitSimplexSupremeDensity_24D_k6_le :
    unitSimplexSupremeDensity 24 6 ≤ 457 / 10000 :=
  unitSimplexSupremeDensity_le_of_sphericalCode_and_omegaMin (by norm_num) (by norm_num)
    isSphericalCliqueFreeCode_leech_m5 (by norm_num) sphericalOmega_twentyFour_ge (by norm_num)

theorem upperCubeDensity_24D_k6_le {E : Set (Space 24)}
    (hE_meas : NullMeasurableSet E volume) (hE_avoid : IsUnitSimplexAvoiding 6 E) :
    upperCubeDensity E ≤ 457 / 10000 :=
  upperCubeDensity_simplex_le_of_sphericalCode_and_omegaMin (by norm_num) (by norm_num)
    isSphericalCliqueFreeCode_leech_m5 (by norm_num) sphericalOmega_twentyFour_ge (by norm_num)
    hE_meas hE_avoid

/-- **Unconditional Measurable Chromatic Lower Bound `χ_m(ℝ²⁴, 6) ≥ 22`**
(improving the lower bound `⌈1 / ϑ(ℝ²⁴, 6)⌉ = 20` implied by Theorems 2.2 and 3.2 of
Castro-Silva et al. (2022) by `+2` colors). -/
theorem measurableSimplexChromaticNumber_24D_k6_ge_22 :
    22 ≤ measurableSimplexChromaticNumber 24 6 :=
  measurableSimplexChromaticNumber_ge_of_supreme_le (m := 21) (by norm_num)
    unitSimplexSupremeDensity_24D_k6_le (by norm_num) (by norm_num)

end TruthMines.Results.EuclideanRamseySimplices

end
