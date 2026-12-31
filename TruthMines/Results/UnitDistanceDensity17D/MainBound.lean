module

public import TruthMines.Results.UnitDistanceDensity17D.CertificateData
public import TruthMines.Results.UnitDistanceDensity17D.IntervalSoundness

/-!
# Unconditional 17D Unit-Distance-Avoiding Density Bound `m₁(ℝ¹⁷) ≤ 2310589 / 200000000000` and `χ_m(ℝ¹⁷) ≥ 86559`

Combines the nine-rung radial Bessel ladder (`SpectralDual.lean`), the kernel-verified `[0, 1]` and
`[1, 40)` certificates (`CertificateData.lean`, `IntervalSoundness.lean`), and an exact polynomial
Cauchy–Schwarz positivity proof on `[40, ∞)` to establish:

* `compact_volume_le_2310589_div_200000000000` :
  `(volume K).toReal ≤ (2310589 / 200000000000) * (L + 2) ^ 17`
* `upperCubeDensity_le_2310589_div_200000000000` :
  `upperCubeDensity A ≤ 2310589 / 200000000000` (`= 0.000011552945`)
* `unitDistanceSupremeDensity_le_2310589_div_200000000000` :
  `unitDistanceSupremeDensity ≤ 2310589 / 200000000000`
* `unitDistanceSupremeDensity_lt_one_div_86558` :
  `unitDistanceSupremeDensity < 1 / 86558` (`≈ 0.0000115529471568`)
* `unitDistanceSupremeDensity_lt_davies_crocker` :
  `unitDistanceSupremeDensity < 11553067 / 1000000000000`
* `not_exists_measurableUnitDistanceColoring_of_lt_86559` :
  no measurable `k`-coloring of `(ℝ¹⁷, ‖· - ·‖ = 1)` for `k < 86559`
* `measurableChromaticNumber_ge_86559` :
  `86559 ≤ measurableChromaticNumber` (`χ_m(ℝ¹⁷) ≥ 86559`)
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity17D

noncomputable section

open MeasureTheory
open TruthMines.Core.Verification.KernelFixedPoint

/-! ## Section 1: Exact Polynomial Cauchy–Schwarz Tail Positivity on `[40, ∞)` -/

private theorem cert17D_tail_nonneg {t : ℝ} (ht : 40 ≤ t) :
    0 ≤ certDualProfile17D cert17D t := by
  have ht_pos : 0 < t := by linarith
  have hw_pos : (0 : ℝ) < (W_DEN : ℝ) * t ^ 15 := by
    have : (0 : ℝ) < (W_DEN : ℝ) := by unfold W_DEN; positivity
    positivity
  suffices htrig : 0 ≤ evalTrigPoly (mkP0 cert17D) (mkA0 cert17D) (mkB0 cert17D) t by
    rw [← mul_pow15_certDualProfile17D_eq ht_pos.ne'] at htrig
    exact nonneg_of_mul_nonneg_right htrig hw_pos
  unfold evalTrigPoly
  set P : ℝ := evalPolyReal (mkP0 cert17D) t
  set A : ℝ := evalPolyReal (mkA0 cert17D) t
  set B : ℝ := evalPolyReal (mkB0 cert17D) t
  have hP_eq : P = (115529450000 : ℝ) * t ^ 15 := by
    dsimp [P, cert17D, mkP0]
    simp only [sZero_toReal, sOfNat_toReal]
    ring
  have hP_nn : 0 ≤ P := by rw [hP_eq]; positivity
  set v : ℝ := t ^ 2 - 1600
  have hv_nn : 0 ≤ v := by dsimp [v]; nlinarith
  have hdiff_sq :
      P ^ 2 - A ^ 2 - B ^ 2 =
        894107637100087462857696433042383670359134498908508511146198519937500 +
        15244230106301522350246748875833877351808391217045723506463259650000 * v +
        109822883382289666212301495891968255853941150234289807408188644375 * v ^ 2 +
        449242396427802559222211093988915445440278904727485412476925625 * v ^ 3 +
        1187743873750471604145734916994872798469966282935931587154375 * v ^ 4 +
        2178294566187071924052381489648393694216617635668337708750 * v ^ 5 +
        2887511866164745448748733917045318037756676140719657000 * v ^ 6 +
        2831465237787207302371920585465777220945942305974625 * v ^ 7 +
        2075171108547707696846061284075281579645989945750 * v ^ 8 +
        1135795452087002790730439881542932834070238325 * v ^ 9 +
        458413836933771232549026837252466821493525 * v ^ 10 +
        132621077864709131628685945560907709150 * v ^ 11 +
        26047907101593735947117706583286774 * v ^ 12 +
        3113750152281204956466291421579 * v ^ 13 +
        171132642036251246324779499 * v ^ 14 +
        1848009018231996 * v ^ 15 := by
    dsimp [P, A, B, v, cert17D, mkP0, mkA0, mkB0, smulK]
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

theorem cert17D_zero_ge_one : 1 ≤ certDualProfile17D cert17D 0 :=
  (checkOrigin17D_sound cert17D_origin_ok).1

theorem cert17D_pos_nonneg {t : ℝ} (ht : 0 < t) :
    0 ≤ certDualProfile17D cert17D t := by
  rcases le_or_gt t 1 with ht1 | ht1
  · exact (checkOrigin17D_sound cert17D_origin_ok).2 ht.le ht1
  · rcases lt_or_ge t 40 with ht40 | ht40
    · exact checkSteps17D_sound cert17D_steps_ok ht1.le ht40
    · exact cert17D_tail_nonneg ht40

private theorem cert17D_bBound_eq :
    ((cert17D.bBoundNum : ℝ) / (W_DEN : ℝ)) = (2310589 : ℝ) / 200000000000 := by
  unfold cert17D W_DEN
  norm_num

/-- **Compact Volume Bound in `ℝ¹⁷`**:
Every compact subset `K ⊆ [-L/2, L/2]¹⁷` (`L > 0`) avoiding unit distances satisfies
`vol(K) ≤ (2310589 / 200000000000) * (L + 2)¹⁷`. -/
theorem compact_volume_le_2310589_div_200000000000 {L : ℝ} (hL : 0 < L) {K : Set Space17}
    (hK_comp : IsCompact K) (hK_cube : K ⊆ TruthMines.Core.Geometry.EuclideanPeriodization.centeredCube 17 L)
    (hK_avoid : IsUnitDistanceAvoiding K) :
    (volume K).toReal ≤ (2310589 / 200000000000 : ℝ) * (L + 2) ^ 17 := by
  rw [← cert17D_bBound_eq]
  exact compact_volume_le_of_dualProfile17D
    (by rw [cert17D_bBound_eq]; positivity)
    (cert17D.c17.toReal / (W_DEN : ℝ))
    (cert17D.c15.toReal / (W_DEN : ℝ))
    (cert17D.c13.toReal / (W_DEN : ℝ))
    (cert17D.c11.toReal / (W_DEN : ℝ))
    (cert17D.c9.toReal / (W_DEN : ℝ))
    (cert17D.c7.toReal / (W_DEN : ℝ))
    (cert17D.c5.toReal / (W_DEN : ℝ))
    (cert17D.c3.toReal / (W_DEN : ℝ))
    (cert17D.cCos.toReal / (W_DEN : ℝ))
    cert17D_zero_ge_one (fun _ ht => cert17D_pos_nonneg ht)
    hL hK_comp hK_cube hK_avoid

/-- **Measurable Set Upper Cube Density Bound in `ℝ¹⁷`**:
Every Lebesgue-measurable subset `A ⊆ ℝ¹⁷` avoiding unit distances has centered-cube upper
density at most `2310589 / 200000000000 = 0.000011552945`. -/
theorem upperCubeDensity_le_2310589_div_200000000000 {A : Set Space17}
    (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ 2310589 / 200000000000 := by
  rw [← cert17D_bBound_eq]
  exact upperCubeDensity_le_of_dualProfile17D
    (by rw [cert17D_bBound_eq]; positivity)
    (cert17D.c17.toReal / (W_DEN : ℝ))
    (cert17D.c15.toReal / (W_DEN : ℝ))
    (cert17D.c13.toReal / (W_DEN : ℝ))
    (cert17D.c11.toReal / (W_DEN : ℝ))
    (cert17D.c9.toReal / (W_DEN : ℝ))
    (cert17D.c7.toReal / (W_DEN : ℝ))
    (cert17D.c5.toReal / (W_DEN : ℝ))
    (cert17D.c3.toReal / (W_DEN : ℝ))
    (cert17D.cCos.toReal / (W_DEN : ℝ))
    cert17D_zero_ge_one (fun _ ht => cert17D_pos_nonneg ht)
    hA_meas hA_avoid

/-- **Unconditional 17D Unit-Distance-Avoiding Supreme Density Bound**:
`m₁(ℝ¹⁷) ≤ 2310589 / 200000000000 = 0.000011552945`. -/
theorem unitDistanceSupremeDensity_le_2310589_div_200000000000 :
    unitDistanceSupremeDensity ≤ 2310589 / 200000000000 := by
  rw [← cert17D_bBound_eq]
  exact unitDistanceSupremeDensity_le_of_dualProfile17D
    (by rw [cert17D_bBound_eq]; positivity)
    (cert17D.c17.toReal / (W_DEN : ℝ))
    (cert17D.c15.toReal / (W_DEN : ℝ))
    (cert17D.c13.toReal / (W_DEN : ℝ))
    (cert17D.c11.toReal / (W_DEN : ℝ))
    (cert17D.c9.toReal / (W_DEN : ℝ))
    (cert17D.c7.toReal / (W_DEN : ℝ))
    (cert17D.c5.toReal / (W_DEN : ℝ))
    (cert17D.c3.toReal / (W_DEN : ℝ))
    (cert17D.cCos.toReal / (W_DEN : ℝ))
    cert17D_zero_ge_one (fun _ ht => cert17D_pos_nonneg ht)

/-- **Strict Crossing of the `1 / 86558` Reciprocal Threshold**:
`m₁(ℝ¹⁷) < 1 / 86558` (`86558 * 2310589 = 199999962662 < 200000000000`). -/
theorem unitDistanceSupremeDensity_lt_one_div_86558 :
    unitDistanceSupremeDensity < 1 / 86558 :=
  lt_of_le_of_lt unitDistanceSupremeDensity_le_2310589_div_200000000000 (by norm_num)

/-- **Strict Improvement over Davies (`arXiv:2610.12301`) and Crocker (`zenodo.23452776`)**:
`m₁(ℝ¹⁷) < 11553067 / 1000000000000 = 0.000011553067`. -/
theorem unitDistanceSupremeDensity_lt_davies_crocker :
    unitDistanceSupremeDensity < 11553067 / 1000000000000 :=
  lt_of_le_of_lt unitDistanceSupremeDensity_le_2310589_div_200000000000 (by norm_num)

/-- **Exclusion of Measurable `k`-Colorings of `ℝ¹⁷` for `k < 86559`**. -/
theorem not_exists_measurableUnitDistanceColoring_of_lt_86559 {k : ℕ} (hk : k < 86559) :
    ¬ ∃ c : Space17 → Fin k,
      TruthMines.Core.Geometry.EuclideanPeriodization.IsMeasurableUnitDistanceColoring (d := 17) k c := by
  refine TruthMines.Core.Geometry.EuclideanPeriodization.not_exists_measurable_coloring_of_lt (d := 17)
    unitDistanceSupremeDensity_le_2310589_div_200000000000 ?_
  have hle : (k : ℝ) ≤ 86558 := by exact_mod_cast Nat.lt_succ_iff.mp hk
  nlinarith

/-- **Unconditional Measurable Chromatic Number Lower Bound `χ_m(ℝ¹⁷) ≥ 86559`**. -/
theorem measurableChromaticNumber_ge_86559 :
    86559 ≤ measurableChromaticNumber :=
  TruthMines.Core.Geometry.EuclideanPeriodization.measurableChromaticNumber_ge_of_supreme_le
    (d := 17) (m := 86558)
    unitDistanceSupremeDensity_le_2310589_div_200000000000 (by norm_num) (by norm_num)

end

end TruthMines.Results.UnitDistanceDensity17D
