module

public import TruthMines.Results.UnitDistanceDensity11D.IntervalSoundness
public import TruthMines.Results.UnitDistanceDensity11D.CertificateData
public import TruthMines.Results.UnitDistanceDensity11D.CertificateOriginBand
public import TruthMines.Results.UnitDistanceDensity11D.CertificatePrimaryTroughBand
public import TruthMines.Results.UnitDistanceDensity11D.CertificateSecondaryTroughBand
public import TruthMines.Results.UnitDistanceDensity11D.CertificateLowerResonanceBand
public import TruthMines.Results.UnitDistanceDensity11D.CertificateCentralResonanceBand
public import TruthMines.Results.UnitDistanceDensity11D.CertificateUpperResonanceBand
public import TruthMines.Results.UnitDistanceDensity11D.CertificateLowerTransitionBand
public import TruthMines.Results.UnitDistanceDensity11D.CertificateUpperTransitionBand
public import TruthMines.Results.UnitDistanceDensity11D.CertificateNearAsymptoticBand
public import TruthMines.Results.UnitDistanceDensity11D.CertificateFarAsymptoticBand

/-!
# Upper density at most `2663 / 4000000` for unit-distance-avoiding sets in `ℝ¹¹`

Eight collinear triples give a dual profile that passes the global check and ten
contiguous band checks on `[1, 1146]`. The resulting upper bound is strictly below
`1 / 1502`, so every measurable proper coloring uses at least 1503 colors.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity11D

open MeasureTheory

private theorem cert11DGlobal_covered_nonneg :
    ∀ {t : ℝ}, (1024 : ℝ) / 1024 ≤ t →
      t < ((cert11DGlobal.tTail * 1024 : Nat) : ℝ) / 1024 →
        0 ≤ cert11DGlobal.toDualProfile t :=
  glue_band_nonneg
    (checkBandChain_sound cert11DGlobal_valid 1024 39566 certOriginBandWidths certOriginBand_valid)
    (glue_band_nonneg
    (checkBandChain_sound cert11DGlobal_valid 39566 91860 certPrimaryTroughBandWidths certPrimaryTroughBand_valid)
    (glue_band_nonneg
    (checkBandChain_sound cert11DGlobal_valid 91860 159210 certSecondaryTroughBandWidths certSecondaryTroughBand_valid)
    (glue_band_nonneg
    (checkBandChain_sound cert11DGlobal_valid 159210 236608 certLowerResonanceBandWidths certLowerResonanceBand_valid)
    (glue_band_nonneg
    (checkBandChain_sound cert11DGlobal_valid 236608 332370 certCentralResonanceBandWidths certCentralResonanceBand_valid)
    (glue_band_nonneg
    (checkBandChain_sound cert11DGlobal_valid 332370 447646 certUpperResonanceBandWidths certUpperResonanceBand_valid)
    (glue_band_nonneg
    (checkBandChain_sound cert11DGlobal_valid 447646 577938 certLowerTransitionBandWidths certLowerTransitionBand_valid)
    (glue_band_nonneg
    (checkBandChain_sound cert11DGlobal_valid 577938 733880 certUpperTransitionBandWidths certUpperTransitionBand_valid)
    (glue_band_nonneg
    (checkBandChain_sound cert11DGlobal_valid 733880 916306 certNearAsymptoticBandWidths certNearAsymptoticBand_valid)
    (checkBandChain_sound cert11DGlobal_valid 916306 1173504 certFarAsymptoticBandWidths certFarAsymptoticBand_valid)))))))))

/-- The supremum over all Lebesgue-measurable unit-distance-avoiding sets in `ℝ¹¹`. -/
theorem unitDistanceSupremeDensity_le_2663_div_4000000_proof :
    unitDistanceSupremeDensity ≤ (2663 : ℝ) / 4000000 := by
  have hraw := unitDistanceSupremeDensity_le_of_covered
    cert11DGlobal_valid cert11DGlobal_covered_nonneg
  have hval : ((cert11DGlobal.bBoundNum : ℝ) / (W_DEN : ℝ)) = (2663 : ℝ) / 4000000 := by
    unfold cert11DGlobal W_DEN
    norm_num
  rwa [hval] at hraw

/-- The same bound for the centered-cube upper density of each avoiding set. -/
theorem upperCubeDensity_le_2663_div_4000000_proof {A : Set Space11}
    (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ (2663 : ℝ) / 4000000 :=
  (TruthMines.Core.Geometry.EuclideanPeriodization.upperCubeDensity_le_unitDistanceSupremeDensity (d := 11) hA_meas hA_avoid).trans
    unitDistanceSupremeDensity_le_2663_div_4000000_proof

theorem unitDistanceSupremeDensity_lt_one_div_1502_proof :
    unitDistanceSupremeDensity < (1 : ℝ) / 1502 :=
  lt_of_le_of_lt unitDistanceSupremeDensity_le_2663_div_4000000_proof (by norm_num)

theorem unitDistanceSupremeDensity_lt_one_div_1501_proof :
    unitDistanceSupremeDensity < (1 : ℝ) / 1501 :=
  lt_trans unitDistanceSupremeDensity_lt_one_div_1502_proof (by norm_num)

/-- A measurable coloring with at most 1502 colors would have total density below one. -/
theorem not_exists_measurableUnitDistanceColoring_of_lt_1503_proof {k : ℕ} (hk : k < 1503) :
    ¬ ∃ c : Space11 → Fin k, IsMeasurableUnitDistanceColoring k c := by
  rintro ⟨c, hc⟩
  have hge := TruthMines.Core.Geometry.EuclideanPeriodization.card_ge_of_measurable_coloring (d := 11) (m := 1502) hc
    unitDistanceSupremeDensity_le_2663_div_4000000_proof (by norm_num) (by norm_num)
  exact (Nat.not_le_of_lt hk) hge

/-- Every measurable proper coloring of the unit-distance graph of `ℝ¹¹` needs 1503 colors
or more. -/
theorem measurableChromaticNumber_ge_1503_proof :
    1503 ≤ measurableChromaticNumber :=
  TruthMines.Core.Geometry.EuclideanPeriodization.measurableChromaticNumber_ge_of_supreme_le
    (d := 11) (m := 1502)
    unitDistanceSupremeDensity_le_2663_div_4000000_proof (by norm_num) (by norm_num)

/-! ## Previous bounds and comparisons -/

theorem unitDistanceSupremeDensity_le_3333_div_5000000_proof :
    unitDistanceSupremeDensity ≤ (3333 : ℝ) / 5000000 :=
  unitDistanceSupremeDensity_le_2663_div_4000000_proof.trans (by norm_num)

/-- **Strict `1 / 1500` Upper Bound on `m₁(ℝ¹¹)` (`m₁(ℝ¹¹) < 1 / 1500`)**. -/
theorem unitDistanceSupremeDensity_lt_one_div_1500_proof :
    unitDistanceSupremeDensity < (1 : ℝ) / 1500 :=
  lt_of_le_of_lt unitDistanceSupremeDensity_le_3333_div_5000000_proof (by norm_num)

/-- **Strict `6667 / 10000000 = 0.0006667` Upper Bound on `m₁(ℝ¹¹)`**. -/
theorem unitDistanceSupremeDensity_lt_6667_div_10000000_proof :
    unitDistanceSupremeDensity < (6667 : ℝ) / 10000000 :=
  lt_of_le_of_lt unitDistanceSupremeDensity_le_3333_div_5000000_proof (by norm_num)

/-- **Strict Improvement over Carson Crocker's October 18, 2026 Record (`0.000670498338`)**. -/
theorem unitDistanceSupremeDensity_lt_crocker_proof :
    unitDistanceSupremeDensity < (335249169 : ℝ) / 500000000000 :=
  lt_of_le_of_lt unitDistanceSupremeDensity_le_3333_div_5000000_proof (by norm_num)

/-- **Strict Improvement over James Davies's October 8, 2026 Published Record (`0.00072303784`)**. -/
theorem unitDistanceSupremeDensity_lt_davies_proof :
    unitDistanceSupremeDensity < (72303784 : ℝ) / 100000000000 :=
  lt_of_le_of_lt unitDistanceSupremeDensity_le_3333_div_5000000_proof (by norm_num)

theorem upperCubeDensity_le_3333_div_5000000_proof {A : Set Space11}
    (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ (3333 : ℝ) / 5000000 :=
  (upperCubeDensity_le_2663_div_4000000_proof hA_meas hA_avoid).trans (by norm_num)

theorem not_exists_measurableUnitDistanceColoring_of_lt_1501_proof {k : ℕ} (hk : k < 1501) :
    ¬ ∃ c : Space11 → Fin k, IsMeasurableUnitDistanceColoring k c :=
  not_exists_measurableUnitDistanceColoring_of_lt_1503_proof (by omega)

theorem measurableChromaticNumber_ge_1501_proof :
    1501 ≤ measurableChromaticNumber :=
  le_trans (by decide : 1501 ≤ 1503) measurableChromaticNumber_ge_1503_proof

end TruthMines.Results.UnitDistanceDensity11D
