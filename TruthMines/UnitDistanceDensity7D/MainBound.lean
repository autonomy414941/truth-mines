import TruthMines.UnitDistanceDensity7D.IntervalSoundness
import TruthMines.UnitDistanceDensity7D.CertificateData
import TruthMines.UnitDistanceDensity7D.CertificateLowBand
import TruthMines.UnitDistanceDensity7D.CertificateMidLowerBand
import TruthMines.UnitDistanceDensity7D.CertificateMidUpperBand
import TruthMines.UnitDistanceDensity7D.CertificateHighBand

/-!
# Unconditional `1833 / 200000 = 0.009165` Upper Bound on `m₁(ℝ⁷)` and `χ_m(ℝ⁷) ≥ 110`

Combines the 7D torus Parseval identity, three-rung radial-derivative ladder
(`omega7 → omega5 → Real.sinc → Real.cos`), planar integer hypermetric positivity
(`unitDistanceSupremeDensity_le_of_dualProfile`), fixed-point Horner trigonometric and spherical
Bessel soundness (`IntervalSoundness.unitDistanceSupremeDensity_le_of_fourBands`), and the
kernel-checked rational planar-hypermetric certificate (`cert7DGlobal_valid` and the four band
chain theorems covering `[1, 336]`) to prove unconditionally:

* `unitDistanceSupremeDensity ≤ 1833 / 200000` (`= 0.009165`),
* `unitDistanceSupremeDensity < 917 / 100000` (`= 0.009170`, hence `≤ 917 / 100000`),
* `upperCubeDensity A ≤ 1833 / 200000` (and `≤ 917 / 100000`) for every Lebesgue-measurable
  unit-distance-avoiding set `A ⊆ ℝ⁷`,
* strict improvements over Carson Crocker's October 18, 2026 unformalized Arb/Zenodo record
  `46687388701 / 5000000000000 = 0.0093374777402` and James Davies's October 8, 2026 published
  record `0.010261216`, and
* `110 ≤ measurableChromaticNumber` (`χ_m(ℝ⁷) ≥ 110`, raising the measurable chromatic number
  lower bound in dimension 7 by `+2` colors over Crocker's `≥ 108` and `+12` colors over
  Davies's `≥ 98`).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity7D

open MeasureTheory

/-- **Main Supreme Upper Density Theorem in `ℝ⁷` (`m₁(ℝ⁷) ≤ 1833 / 200000 = 0.009165`)**:
The supremum `unitDistanceSupremeDensity` of centered-cube upper densities over all
Lebesgue-measurable unit-distance-avoiding subsets of `ℝ⁷` is unconditionally at most
`1833 / 200000`. -/
theorem unitDistanceSupremeDensity_le_1833_div_200000 :
    unitDistanceSupremeDensity ≤ (1833 : ℝ) / 200000 := by
  have hraw := unitDistanceSupremeDensity_le_of_fourBands
    cert7DGlobal_valid certLowBand_valid certMidLowerBand_valid
    certMidUpperBand_valid certHighBand_valid
  have hval : ((cert7DGlobal.bBoundNum : ℝ) / (W_DEN : ℝ)) = (1833 : ℝ) / 200000 := by
    unfold cert7DGlobal W_DEN
    norm_num
  rwa [hval] at hraw

/-- **Strict `917 / 100000 = 0.009170` Upper Bound on `m₁(ℝ⁷)`**. -/
theorem unitDistanceSupremeDensity_lt_917_div_100000 :
    unitDistanceSupremeDensity < (917 : ℝ) / 100000 :=
  lt_of_le_of_lt unitDistanceSupremeDensity_le_1833_div_200000 (by norm_num)

/-- **Upper Bound `m₁(ℝ⁷) ≤ 917 / 100000 = 0.009170`**. -/
theorem unitDistanceSupremeDensity_le_917_div_100000 :
    unitDistanceSupremeDensity ≤ (917 : ℝ) / 100000 :=
  unitDistanceSupremeDensity_lt_917_div_100000.le

/-- **Strict Improvement over Carson Crocker's October 18, 2026 Record (`0.0093374777402`)**. -/
theorem unitDistanceSupremeDensity_lt_crocker :
    unitDistanceSupremeDensity < (46687388701 : ℝ) / 5000000000000 :=
  lt_of_le_of_lt unitDistanceSupremeDensity_le_1833_div_200000 (by norm_num)

/-- **Strict Improvement over James Davies's October 8, 2026 Published Record (`0.010261216`)**. -/
theorem unitDistanceSupremeDensity_lt_davies :
    unitDistanceSupremeDensity < (10261216 : ℝ) / 1000000000 :=
  lt_of_le_of_lt unitDistanceSupremeDensity_le_1833_div_200000 (by norm_num)

/-- **Pointwise Measurable Set Upper Density Bound `1833 / 200000 = 0.009165` in `ℝ⁷`**:
Every Lebesgue-measurable (`NullMeasurableSet · volume`) subset `A ⊆ ℝ⁷` avoiding Euclidean
distance `1` has centered-cube upper density at most `1833 / 200000`. -/
theorem upperCubeDensity_le_1833_div_200000 {A : Set Space7}
    (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ (1833 : ℝ) / 200000 :=
  (upperCubeDensity_le_unitDistanceSupremeDensity hA_meas hA_avoid).trans
    unitDistanceSupremeDensity_le_1833_div_200000

/-- **Pointwise Measurable Set Upper Density Bound `917 / 100000 = 0.009170` in `ℝ⁷`**. -/
theorem upperCubeDensity_le_917_div_100000 {A : Set Space7}
    (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ (917 : ℝ) / 100000 :=
  (upperCubeDensity_le_1833_div_200000 hA_meas hA_avoid).trans (by norm_num)

/-- **No Lebesgue-Measurable `k`-Coloring of `ℝ⁷` Avoids Unit Distance for `k < 110`**. -/
theorem not_exists_measurableUnitDistanceColoring_of_lt_110 {k : ℕ} (hk : k < 110) :
    ¬ ∃ c : Space7 → Fin k, IsMeasurableUnitDistanceColoring k c := by
  have hk_le : k ≤ 109 := by omega
  have hkR : (k : ℝ) ≤ 109 := by exact_mod_cast hk_le
  have hkB : (k : ℝ) * ((1833 : ℝ) / 200000) < 1 := by linarith
  exact not_exists_measurable_coloring_of_lt unitDistanceSupremeDensity_le_1833_div_200000 hkB

/-- **Main Measurable Chromatic Number Lower Bound (`χ_m(ℝ⁷) ≥ 110`)**:
Every Lebesgue-measurable unit-distance-avoiding coloring of `ℝ⁷` requires at least `110` colors. -/
theorem measurableChromaticNumber_ge_110 :
    110 ≤ measurableChromaticNumber := by
  exact measurableChromaticNumber_ge_of_supreme_le (m := 109)
    unitDistanceSupremeDensity_le_1833_div_200000
    (by norm_num : (0 : ℝ) ≤ (1833 : ℝ) / 200000)
    (by norm_num : ((109 : ℕ) : ℝ) * ((1833 : ℝ) / 200000) < 1)

end TruthMines.UnitDistanceDensity7D
