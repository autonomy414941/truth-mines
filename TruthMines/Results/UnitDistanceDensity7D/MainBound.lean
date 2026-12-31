module

public import TruthMines.Results.UnitDistanceDensity7D.IntervalSoundness
public import TruthMines.Results.UnitDistanceDensity7D.CertificateData
public import TruthMines.Results.UnitDistanceDensity7D.CertificateLowBand
public import TruthMines.Results.UnitDistanceDensity7D.CertificateMidLowerBand
public import TruthMines.Results.UnitDistanceDensity7D.CertificateMidUpperBand
public import TruthMines.Results.UnitDistanceDensity7D.CertificateHighBand

/-!
# Upper density at most `1143 / 125000` for unit-distance-avoiding sets in `ℝ⁷`

Ten collinear triples give a dual profile that passes the global check and four
contiguous band checks on `[1, 512]`. This strengthens the previous density bound
`1833 / 200000` and still yields a lower bound of 110 colors for measurable colorings.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.UnitDistanceDensity7D

open MeasureTheory

/-- The supremum over all Lebesgue-measurable unit-distance-avoiding sets in `ℝ⁷`. -/
theorem unitDistanceSupremeDensity_le_1143_div_125000_aux :
    unitDistanceSupremeDensity ≤ (1143 : ℝ) / 125000 := by
  have hraw := unitDistanceSupremeDensity_le_of_fourBands
    cert7DGlobal_valid certLowBand_valid certMidLowerBand_valid
    certMidUpperBand_valid certHighBand_valid
  have hval : ((cert7DGlobal.bBoundNum : ℝ) / (W_DEN : ℝ)) = (1143 : ℝ) / 125000 := by
    unfold cert7DGlobal W_DEN
    norm_num
  rwa [hval] at hraw

/-- The same bound for the centered-cube upper density of each avoiding set. -/
theorem upperCubeDensity_le_1143_div_125000_aux {A : Set Space7}
    (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ (1143 : ℝ) / 125000 :=
  (TruthMines.Core.Geometry.EuclideanPeriodization.upperCubeDensity_le_unitDistanceSupremeDensity (d := 7) hA_meas hA_avoid).trans
    unitDistanceSupremeDensity_le_1143_div_125000_aux

/-! ## Previous bounds and comparisons -/

theorem unitDistanceSupremeDensity_le_1833_div_200000_aux :
    unitDistanceSupremeDensity ≤ (1833 : ℝ) / 200000 :=
  unitDistanceSupremeDensity_le_1143_div_125000_aux.trans (by norm_num)

/-- **Strict `917 / 100000 = 0.009170` Upper Bound on `m₁(ℝ⁷)`**. -/
theorem unitDistanceSupremeDensity_lt_917_div_100000_aux :
    unitDistanceSupremeDensity < (917 : ℝ) / 100000 :=
  lt_of_le_of_lt unitDistanceSupremeDensity_le_1833_div_200000_aux (by norm_num)

/-- **Upper Bound `m₁(ℝ⁷) ≤ 917 / 100000 = 0.009170`**. -/
theorem unitDistanceSupremeDensity_le_917_div_100000_aux :
    unitDistanceSupremeDensity ≤ (917 : ℝ) / 100000 :=
  unitDistanceSupremeDensity_lt_917_div_100000_aux.le

/-- **Strict Improvement over Carson Crocker's October 18, 2026 Record (`0.0093374777402`)**. -/
theorem unitDistanceSupremeDensity_lt_crocker_aux :
    unitDistanceSupremeDensity < (46687388701 : ℝ) / 5000000000000 :=
  lt_of_le_of_lt unitDistanceSupremeDensity_le_1833_div_200000_aux (by norm_num)

/-- **Strict Improvement over James Davies's October 8, 2026 Published Record (`0.010261216`)**. -/
theorem unitDistanceSupremeDensity_lt_davies_aux :
    unitDistanceSupremeDensity < (10261216 : ℝ) / 1000000000 :=
  lt_of_le_of_lt unitDistanceSupremeDensity_le_1833_div_200000_aux (by norm_num)

/-- **Pointwise Measurable Set Upper Density Bound `1833 / 200000 = 0.009165` in `ℝ⁷`**:
Every Lebesgue-measurable (`NullMeasurableSet · volume`) subset `A ⊆ ℝ⁷` avoiding Euclidean
distance `1` has centered-cube upper density at most `1833 / 200000`. -/
theorem upperCubeDensity_le_1833_div_200000_aux {A : Set Space7}
    (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ (1833 : ℝ) / 200000 :=
  (TruthMines.Core.Geometry.EuclideanPeriodization.upperCubeDensity_le_unitDistanceSupremeDensity (d := 7) hA_meas hA_avoid).trans
    unitDistanceSupremeDensity_le_1833_div_200000_aux

/-- **Pointwise Measurable Set Upper Density Bound `917 / 100000 = 0.009170` in `ℝ⁷`**. -/
theorem upperCubeDensity_le_917_div_100000_aux {A : Set Space7}
    (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ (917 : ℝ) / 100000 :=
  (upperCubeDensity_le_1833_div_200000_aux hA_meas hA_avoid).trans (by norm_num)

/-- **No Lebesgue-Measurable `k`-Coloring of `ℝ⁷` Avoids Unit Distance for `k < 110`**. -/
theorem not_exists_measurableUnitDistanceColoring_of_lt_110_aux {k : ℕ} (hk : k < 110) :
    ¬ ∃ c : Space7 → Fin k, IsMeasurableUnitDistanceColoring k c := by
  have hk_le : k ≤ 109 := by omega
  have hkR : (k : ℝ) ≤ 109 := by exact_mod_cast hk_le
  have hkB : (k : ℝ) * ((1833 : ℝ) / 200000) < 1 := by linarith
  exact TruthMines.Core.Geometry.EuclideanPeriodization.not_exists_measurable_coloring_of_lt (d := 7) unitDistanceSupremeDensity_le_1833_div_200000_aux hkB

/-- **Main Measurable Chromatic Number Lower Bound (`χ_m(ℝ⁷) ≥ 110`)**:
Every Lebesgue-measurable unit-distance-avoiding coloring of `ℝ⁷` requires at least `110` colors. -/
theorem measurableChromaticNumber_ge_110_aux :
    110 ≤ measurableChromaticNumber := by
  exact TruthMines.Core.Geometry.EuclideanPeriodization.measurableChromaticNumber_ge_of_supreme_le (d := 7) (m := 109)
    unitDistanceSupremeDensity_le_1833_div_200000_aux
    (by norm_num : (0 : ℝ) ≤ (1833 : ℝ) / 200000)
    (by norm_num : ((109 : ℕ) : ℝ) * ((1833 : ℝ) / 200000) < 1)

end TruthMines.Results.UnitDistanceDensity7D
