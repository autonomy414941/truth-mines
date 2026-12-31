module

public import TruthMines.Core.Verification.BesselRecurrenceSoundness
public import TruthMines.Results.UnitDistanceDensity10D.SphericalProfiles
public import TruthMines.Results.UnitDistanceDensity10D.IntervalChecker

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity10D

open TruthMines.UnitDistanceDensity4D
open TruthMines.Core.Verification.KernelFixedPoint

open TruthMines.Core.Verification.BesselIntervalSoundness

noncomputable section

theorem hankelOut_om6_sound {h2 : SInt} {invY2 invSqrtY : Nat} {y : ℝ}
    (hy16 : 16 ≤ y) (hsq4 : 4 ≤ Real.sqrt y)
    (hh2_err : |h2.toReal - (B_LO : ℝ) * hankelH2 y| ≤ 18)
    (hH2_abs : |hankelH2 y| ≤ 2)
    (hiy2_hi : (invY2 : ℝ) ≤ (B_LO : ℝ) / y ^ 2) (hiy2_lo : (B_LO : ℝ) / y ^ 2 - (invY2 : ℝ) ≤ 2)
    (hiy2_256 : (invY2 : ℝ) ≤ (B_LO : ℝ) / 256)
    (hisq_hi : (invSqrtY : ℝ) ≤ (B_LO : ℝ) / Real.sqrt y)
    (hisq_lo : (B_LO : ℝ) / Real.sqrt y - (invSqrtY : ℝ) ≤ 1)
    (hisq_4 : (invSqrtY : ℝ) ≤ (B_LO : ℝ) / 4) :
    |(sTdivNat (sMulNat h2 (8 * (invY2 * invSqrtY))) (B_LO * B_LO)).toReal -
      (B_LO : ℝ) * omega6 y| ≤ 22 := by
  exact hankelOut_om6_of_bound omega6 abs_omega6_sub_8_hankelH2_div_le
    hy16 hsq4 hh2_err hH2_abs hiy2_hi hiy2_lo hiy2_256 hisq_hi hisq_lo hisq_4

theorem hankelOut_om8_sound {om6 om4 : SInt} {invY2 : Nat} {y : ℝ}
    (hy16 : 16 ≤ y) (hsq4 : 4 ≤ Real.sqrt y)
    (hom6_err : |om6.toReal - (B_LO : ℝ) * omega6 y| ≤ 22)
    (hom4_err : |om4.toReal - (B_LO : ℝ) * omega4 y| ≤ 17)
    (hiy2_hi : (invY2 : ℝ) ≤ (B_LO : ℝ) / y ^ 2)
    (hiy2_lo : (B_LO : ℝ) / y ^ 2 - (invY2 : ℝ) ≤ 2)
    (hiy2_256 : (invY2 : ℝ) ≤ (B_LO : ℝ) / 256) :
    |(sTdivNat (sMulNat (sAdd om6 (sNeg om4)) (24 * invY2)) B_LO).toReal -
      (B_LO : ℝ) * omega8 y| ≤ 25 := by
  exact hankelOut_om8_of_recurrence omega6 omega8 abs_omega6_le_8_div_sq_sqrt sq_mul_omega8_eq_sub
    hy16 hsq4 hom6_err hom4_err hiy2_hi hiy2_lo hiy2_256

theorem hankelOut_om10_sound {om8 om6 : SInt} {invY2 : Nat} {y : ℝ}
    (hy16 : 16 ≤ y) (hsq4 : 4 ≤ Real.sqrt y)
    (hom8_err : |om8.toReal - (B_LO : ℝ) * omega8 y| ≤ 25)
    (hom6_err : |om6.toReal - (B_LO : ℝ) * omega6 y| ≤ 22)
    (hiy2_hi : (invY2 : ℝ) ≤ (B_LO : ℝ) / y ^ 2)
    (hiy2_lo : (B_LO : ℝ) / y ^ 2 - (invY2 : ℝ) ≤ 2)
    (hiy2_256 : (invY2 : ℝ) ≤ (B_LO : ℝ) / 256) :
    |(sTdivNat (sMulNat (sAdd om8 (sNeg om6)) (48 * invY2)) B_LO).toReal -
      (B_LO : ℝ) * omega10 y| ≤ 25 := by
  have hBLO_pos : (0 : ℝ) < (B_LO : ℝ) := by unfold B_LO; positivity
  have hy_pos : 0 < y := lt_of_lt_of_le (by norm_num) hy16
  have hy4_le : 4 ≤ y := by linarith
  have hy2 : (256 : ℝ) ≤ y ^ 2 := by
    calc (256 : ℝ) = 16 ^ 2 := by norm_num
      _ ≤ y ^ 2 := pow_le_pow_left₀ (by norm_num) hy16 2
  have hy3 : (4096 : ℝ) ≤ y ^ 3 := by
    calc (4096 : ℝ) = 16 ^ 3 := by norm_num
      _ ≤ y ^ 3 := pow_le_pow_left₀ (by norm_num) hy16 3
  have hy2_sq_1024 : (1024 : ℝ) ≤ y ^ 2 * Real.sqrt y := by
    calc (1024 : ℝ) = 256 * 4 := by norm_num
      _ ≤ y ^ 2 * Real.sqrt y := mul_le_mul hy2 hsq4 (by norm_num) (sq_nonneg y)
  have hom8_decay : |omega8 y| ≤ 24 / 4096 :=
    (abs_omega8_le_24_div_cube hy4_le).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hy3)
  have hom6_decay : |omega6 y| ≤ 8 / 1024 :=
    (abs_omega6_le_8_div_sq_sqrt hy4_le).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hy2_sq_1024)
  have hdiff_abs : |(B_LO : ℝ) * (omega8 y - omega6 y)| ≤ (B_LO : ℝ) / 64 := by
    rw [abs_mul, abs_of_pos hBLO_pos]
    have h : |omega8 y - omega6 y| ≤ 1 / 64 := by linarith [abs_sub (omega8 y) (omega6 y)]
    nlinarith
  rw [TruthMines.UnitDistanceDensity10D.omega8_eq_sphericalOmega] at hom8_err
  rw [TruthMines.UnitDistanceDensity10D.omega6_eq_sphericalOmega] at hom6_err
  rw [TruthMines.UnitDistanceDensity10D.omega8_eq_sphericalOmega, TruthMines.UnitDistanceDensity10D.omega6_eq_sphericalOmega] at hdiff_abs
  rw [TruthMines.UnitDistanceDensity10D.omega10_eq_sphericalOmega]
  have hstep := TruthMines.Core.Verification.BesselRecurrenceSoundness.sphericalOmegaStep_sound_scale
    (scale := B_LO) (d := 8) (yMinSq := 256) (by unfold B_LO; omega)
    (by omega) hy_pos (by norm_num) hom8_err hom6_err hiy2_hi hiy2_lo hiy2_256 hdiff_abs
  simpa only [show 8 * (8 - 2) = 48 by rfl,
    show 8 + 2 = 10 by rfl] using hstep.trans (by unfold B_LO; norm_num)

end

end TruthMines.UnitDistanceDensity10D
