module

public import TruthMines.Results.UnitDistanceDensity21D.CertificateData
public import TruthMines.Results.UnitDistanceDensity21D.IntervalSoundness

/-!
# Unconditional 21D Unit-Distance-Avoiding Density Bound `m₁(ℝ²¹) ≤ 33658301 / 50000000000000` and `χ_m(ℝ²¹) ≥ 1485518`

Combines the eleven-rung radial Bessel ladder (`SpectralDual.lean`), the kernel-verified `[0, 2]`
and `[2, 60)` certificates (`CertificateData.lean`, `IntervalSoundness.lean`), and an exact
20-term polynomial Cauchy–Schwarz positivity proof on `[60, ∞)` to establish:

* `compact_volume_le_33658301_div_50000000000000` :
  `(volume K).toReal ≤ (33658301 / 50000000000000) * (L + 2) ^ 21`
* `upperCubeDensity_le_33658301_div_50000000000000` :
  `upperCubeDensity A ≤ 33658301 / 50000000000000` (`= 0.00000067316602`)
* `unitDistanceSupremeDensity_le_33658301_div_50000000000000` :
  `unitDistanceSupremeDensity ≤ 33658301 / 50000000000000`
* `unitDistanceSupremeDensity_lt_one_div_1485517` :
  `unitDistanceSupremeDensity < 1 / 1485517` (`≈ 0.0000006731663118`)
* `unitDistanceSupremeDensity_lt_davies` :
  `unitDistanceSupremeDensity < 67317355 / 100000000000000` (`= 0.00000067317355`)
* `not_exists_measurableUnitDistanceColoring_of_lt_1485518` :
  no measurable `k`-coloring of `(ℝ²¹, ‖· - ·‖ = 1)` for `k < 1485518`
* `measurableChromaticNumber_ge_1485518` :
  `1485518 ≤ measurableChromaticNumber` (`χ_m(ℝ²¹) ≥ 1485518`)
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity21D

noncomputable section

open MeasureTheory
open TruthMines.Core.Verification.KernelFixedPoint

/-! ## Section 1: Exact Polynomial Cauchy–Schwarz Tail Positivity on `[60, ∞)` -/

private theorem cert21D_tail_nonneg {t : ℝ} (ht : 60 ≤ t) :
    0 ≤ certDualProfile21D cert21D t := by
  have ht_pos : 0 < t := by linarith
  have hw_pos : (0 : ℝ) < (W_DEN : ℝ) * t ^ 19 := by
    have : (0 : ℝ) < (W_DEN : ℝ) := by unfold W_DEN; positivity
    positivity
  suffices htrig : 0 ≤ evalTrigPoly (mkP0 cert21D) (mkA0 cert21D) (mkB0 cert21D) t by
    rw [← mul_pow19_certDualProfile21D_eq ht_pos.ne'] at htrig
    exact nonneg_of_mul_nonneg_right htrig hw_pos
  unfold evalTrigPoly
  set P : ℝ := evalPolyReal (mkP0 cert21D) t
  set A : ℝ := evalPolyReal (mkA0 cert21D) t
  set B : ℝ := evalPolyReal (mkB0 cert21D) t
  have hP_eq : P = (673166020000 : ℝ) * t ^ 19 := by
    dsimp [P, cert21D, mkP0]
    simp only [sZero_toReal, sOfNat_toReal]
    ring
  have hP_nn : 0 ≤ P := by rw [hP_eq]; positivity
  set v : ℝ := t ^ 2 - 3600
  have hv_nn : 0 ≤ v := by dsimp [v]; nlinarith
  have hdiff_sq :
      P ^ 2 - A ^ 2 - B ^ 2 =
        420255608516839332865692452865454915555177684505910606334192125423572964560894996498437500 +
        4702927645613567706980293880862033870133541538433157337596889686505802763520509165625000 * v +
        21040957258598541115464210898190981123295871899200817516478645165617453025309083046875 * v ^ 2 +
        52637007635544422948819894416739713459589358732231556127670888681666478168773421875 * v ^ 3 +
        85529957327811289219222324706798633690361660542304966535826281110207715669781250 * v ^ 4 +
        98033377466825670314580202318451851469006463264047985268981330734195781284375 * v ^ 5 +
        83329475081864718054375864483544206003579999003868566074066476346282490000 * v ^ 6 +
        54227551828065636251333734968472596421486308869948643777762423773733750 * v ^ 7 +
        27572387514615834361255833416674071922378639027085459184768599133750 * v ^ 8 +
        11089139020346820383228302790198808838964827486918564716650611875 * v ^ 9 +
        3548824056631512094240341570971899065170736941530537059719625 * v ^ 10 +
        904062147535317231254394300429418700568296953839506909175 * v ^ 11 +
        182362664071286748795927907890034690063490271323696025 * v ^ 12 +
        28781272521404073930589280426184695325345266356950 * v ^ 13 +
        3480664943171803366771003110917131067668860900 * v ^ 14 +
        311584660061703349940105981943839132104335 * v ^ 15 +
        19460975684202631214304565044429565929 * v ^ 16 +
        757385343349658240204178886200363 * v ^ 17 +
        13832135238454470043091978244 * v ^ 18 +
        15463969679511804 * v ^ 19 := by
    dsimp [P, A, B, v, cert21D, mkP0, mkA0, mkB0, smulK]
    simp only [sZero_toReal, sOfNat_toReal,
      sNegNat_toReal, sAdd_toReal, sSub_toReal, sNeg_toReal, sMulNat_toReal]
    norm_num
    ring
  have hAB_le : A ^ 2 + B ^ 2 ≤ P ^ 2 := by
    have hpos : 0 ≤ P ^ 2 - A ^ 2 - B ^ 2 := by rw [hdiff_sq]; positivity
    linarith
  have hcs_sq : (A * Real.sin t + B * Real.cos t) ^ 2 ≤ P ^ 2 := by
    have hid : (A * Real.sin t + B * Real.cos t) ^ 2 +
        (A * Real.cos t - B * Real.sin t) ^ 2 =
        (A ^ 2 + B ^ 2) * (Real.sin t ^ 2 + Real.cos t ^ 2) := by ring
    rw [Real.sin_sq_add_cos_sq, mul_one] at hid
    have hperp : 0 ≤ (A * Real.cos t - B * Real.sin t) ^ 2 := sq_nonneg _
    linarith
  have hlo := (abs_le_of_sq_le_sq' hcs_sq hP_nn).1
  linarith

/-! ## Section 2: Global Dual Profile Positivity and Master Density / Chromatic Theorems -/

theorem cert21D_zero_ge_one : 1 ≤ certDualProfile21D cert21D 0 :=
  (checkOrigin21D_sound cert21D_origin_ok).1

theorem cert21D_pos_nonneg {t : ℝ} (ht : 0 < t) :
    0 ≤ certDualProfile21D cert21D t := by
  rcases le_or_gt t 2 with ht2 | ht2
  · exact (checkOrigin21D_sound cert21D_origin_ok).2 ht.le ht2
  · rcases lt_or_ge t 60 with ht60 | ht60
    · exact checkSteps21D_sound cert21D_steps_ok ht2.le ht60
    · exact cert21D_tail_nonneg ht60

private theorem cert21D_bBound_eq :
    ((cert21D.bBoundNum : ℝ) / (W_DEN : ℝ)) = (33658301 : ℝ) / 50000000000000 := by
  unfold cert21D W_DEN
  norm_num

/-- **Compact Volume Bound in `ℝ²¹`**:
Every compact subset `K ⊆ [-L/2, L/2]²¹` (`L > 0`) avoiding unit distances satisfies
`vol(K) ≤ (33658301 / 50000000000000) * (L + 2)²¹`. -/
theorem compact_volume_le_33658301_div_50000000000000 {L : ℝ} (hL : 0 < L) {K : Set Space21}
    (hK_comp : IsCompact K) (hK_cube : K ⊆ TruthMines.Core.Geometry.EuclideanPeriodization.centeredCube 21 L)
    (hK_avoid : IsUnitDistanceAvoiding K) :
    (volume K).toReal ≤ (33658301 / 50000000000000 : ℝ) * (L + 2) ^ 21 := by
  rw [← cert21D_bBound_eq]
  exact compact_volume_le_of_dualProfile21D
    (by rw [cert21D_bBound_eq]; positivity)
    (cert21D.c21.toReal / (W_DEN : ℝ))
    (cert21D.c19.toReal / (W_DEN : ℝ))
    (cert21D.c17.toReal / (W_DEN : ℝ))
    (cert21D.c15.toReal / (W_DEN : ℝ))
    (cert21D.c13.toReal / (W_DEN : ℝ))
    (cert21D.c11.toReal / (W_DEN : ℝ))
    (cert21D.c9.toReal / (W_DEN : ℝ))
    (cert21D.c7.toReal / (W_DEN : ℝ))
    (cert21D.c5.toReal / (W_DEN : ℝ))
    (cert21D.c3.toReal / (W_DEN : ℝ))
    (cert21D.cCos.toReal / (W_DEN : ℝ))
    cert21D_zero_ge_one (fun _ ht => cert21D_pos_nonneg ht)
    hL hK_comp hK_cube hK_avoid

/-- **Measurable Set Upper Cube Density Bound in `ℝ²¹`**:
Every Lebesgue-measurable subset `A ⊆ ℝ²¹` avoiding unit distances has centered-cube upper
density at most `33658301 / 50000000000000 = 0.00000067316602`. -/
theorem upperCubeDensity_le_33658301_div_50000000000000 {A : Set Space21}
    (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ 33658301 / 50000000000000 := by
  rw [← cert21D_bBound_eq]
  exact upperCubeDensity_le_of_dualProfile21D
    (by rw [cert21D_bBound_eq]; positivity)
    (cert21D.c21.toReal / (W_DEN : ℝ))
    (cert21D.c19.toReal / (W_DEN : ℝ))
    (cert21D.c17.toReal / (W_DEN : ℝ))
    (cert21D.c15.toReal / (W_DEN : ℝ))
    (cert21D.c13.toReal / (W_DEN : ℝ))
    (cert21D.c11.toReal / (W_DEN : ℝ))
    (cert21D.c9.toReal / (W_DEN : ℝ))
    (cert21D.c7.toReal / (W_DEN : ℝ))
    (cert21D.c5.toReal / (W_DEN : ℝ))
    (cert21D.c3.toReal / (W_DEN : ℝ))
    (cert21D.cCos.toReal / (W_DEN : ℝ))
    cert21D_zero_ge_one (fun _ ht => cert21D_pos_nonneg ht)
    hA_meas hA_avoid

/-- **Unconditional 21D Unit-Distance-Avoiding Supreme Density Bound**:
`m₁(ℝ²¹) ≤ 33658301 / 50000000000000 = 0.00000067316602`. -/
theorem unitDistanceSupremeDensity_le_33658301_div_50000000000000 :
    unitDistanceSupremeDensity ≤ 33658301 / 50000000000000 := by
  rw [← cert21D_bBound_eq]
  exact unitDistanceSupremeDensity_le_of_dualProfile21D
    (by rw [cert21D_bBound_eq]; positivity)
    (cert21D.c21.toReal / (W_DEN : ℝ))
    (cert21D.c19.toReal / (W_DEN : ℝ))
    (cert21D.c17.toReal / (W_DEN : ℝ))
    (cert21D.c15.toReal / (W_DEN : ℝ))
    (cert21D.c13.toReal / (W_DEN : ℝ))
    (cert21D.c11.toReal / (W_DEN : ℝ))
    (cert21D.c9.toReal / (W_DEN : ℝ))
    (cert21D.c7.toReal / (W_DEN : ℝ))
    (cert21D.c5.toReal / (W_DEN : ℝ))
    (cert21D.c3.toReal / (W_DEN : ℝ))
    (cert21D.cCos.toReal / (W_DEN : ℝ))
    cert21D_zero_ge_one (fun _ ht => cert21D_pos_nonneg ht)

/-- **Strict Crossing of the `1 / 1485517` Reciprocal Threshold**:
`m₁(ℝ²¹) < 1 / 1485517` (`1485517 * 33658301 = 49999978326617 < 50000000000000`). -/
theorem unitDistanceSupremeDensity_lt_one_div_1485517 :
    unitDistanceSupremeDensity < 1 / 1485517 :=
  lt_of_le_of_lt unitDistanceSupremeDensity_le_33658301_div_50000000000000 (by norm_num)

/-- **Strict Improvement over Davies (`arXiv:2610.12301`, Table 1)**:
`m₁(ℝ²¹) < 67317355 / 100000000000000 = 0.00000067317355`. -/
theorem unitDistanceSupremeDensity_lt_davies :
    unitDistanceSupremeDensity < 67317355 / 100000000000000 :=
  lt_of_le_of_lt unitDistanceSupremeDensity_le_33658301_div_50000000000000 (by norm_num)

/-- **Exclusion of Measurable `k`-Colorings of `ℝ²¹` for `k < 1485518`**. -/
theorem not_exists_measurableUnitDistanceColoring_of_lt_1485518 {k : ℕ} (hk : k < 1485518) :
    ¬ ∃ c : Space21 → Fin k,
      TruthMines.Core.Geometry.EuclideanPeriodization.IsMeasurableUnitDistanceColoring (d := 21) k c := by
  refine TruthMines.Core.Geometry.EuclideanPeriodization.not_exists_measurable_coloring_of_lt (d := 21)
    unitDistanceSupremeDensity_le_33658301_div_50000000000000 ?_
  have hle : (k : ℝ) ≤ 1485517 := by exact_mod_cast Nat.lt_succ_iff.mp hk
  nlinarith

/-- **Unconditional Measurable Chromatic Number Lower Bound `χ_m(ℝ²¹) ≥ 1485518`**. -/
theorem measurableChromaticNumber_ge_1485518 :
    1485518 ≤ measurableChromaticNumber :=
  TruthMines.Core.Geometry.EuclideanPeriodization.measurableChromaticNumber_ge_of_supreme_le
    (d := 21) (m := 1485517)
    unitDistanceSupremeDensity_le_33658301_div_50000000000000 (by norm_num) (by norm_num)

end

end TruthMines.Results.UnitDistanceDensity21D
