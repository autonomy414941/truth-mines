module

public import TruthMines.Results.UnitDistanceDensity10D.BesselHankelSoundness
public import TruthMines.Results.UnitDistanceDensity12D.Spherical12DProfile
public import TruthMines.Results.UnitDistanceDensity12D.IntervalChecker
public import TruthMines.Core.Verification.BesselRecurrenceSoundness

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity12D

open TruthMines.UnitDistanceDensity10D
  (omega6 abs_omega6_le_8_div_sq_sqrt sq_mul_omega8_eq_sub sq_mul_omega10_eq_sub
   omega8 abs_omega8_le_24_div_cube omega10 abs_omega10_le_div_pow_4)
open TruthMines.Core.Verification.BesselIntervalSoundness (bilinear_err)

open TruthMines.UnitDistanceDensity4D
open TruthMines.Core.Verification.KernelFixedPoint

noncomputable section

theorem hankelOut_om8_sound {om6 om4 : SInt} {invY2 : Nat} {y : ℝ}
    (hy16 : 16 ≤ y) (hsq4 : 4 ≤ Real.sqrt y)
    (hom6_err : |om6.toReal - (B_LO : ℝ) * omega6 y| ≤ 22)
    (hom4_err : |om4.toReal - (B_LO : ℝ) * omega4 y| ≤ 17)
    (hiy2_hi : (invY2 : ℝ) ≤ (B_LO : ℝ) / y ^ 2)
    (hiy2_lo : (B_LO : ℝ) / y ^ 2 - (invY2 : ℝ) ≤ 2)
    (hiy2_256 : (invY2 : ℝ) ≤ (B_LO : ℝ) / 256) :
    |(sTdivNat (sMulNat (sAdd om6 (sNeg om4)) (24 * invY2)) B_LO).toReal -
      (B_LO : ℝ) * omega8 y| ≤ 10 := by
  have hBLO_pos : (0 : ℝ) < (B_LO : ℝ) := by unfold B_LO; positivity
  have hy_pos : 0 < y := lt_of_lt_of_le (by norm_num) hy16
  have hy4_le : 4 ≤ y := by linarith
  have hy2 : (256 : ℝ) ≤ y ^ 2 := by
    calc (256 : ℝ) = 16 ^ 2 := by norm_num
      _ ≤ y ^ 2 := pow_le_pow_left₀ (by norm_num) hy16 2
  have hy_sq_64 : (64 : ℝ) ≤ y * Real.sqrt y := by
    calc (64 : ℝ) = 16 * 4 := by norm_num
      _ ≤ y * Real.sqrt y := mul_le_mul hy16 hsq4 (by norm_num) hy_pos.le
  have hy2_sq_1024 : (1024 : ℝ) ≤ y ^ 2 * Real.sqrt y := by
    calc (1024 : ℝ) = 256 * 4 := by norm_num
      _ ≤ y ^ 2 * Real.sqrt y := mul_le_mul hy2 hsq4 (by norm_num) (sq_nonneg y)
  have hom6_decay : |omega6 y| ≤ 8 / 1024 :=
    (abs_omega6_le_8_div_sq_sqrt hy4_le).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hy2_sq_1024)
  have hom4_decay : |omega4 y| ≤ 2 / 64 :=
    (abs_omega4_le_two_div_x_sqrt hy4_le).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hy_sq_64)
  have hdiff_abs : |(B_LO : ℝ) * (omega6 y - omega4 y)| ≤ (B_LO : ℝ) / 16 := by
    rw [abs_mul, abs_of_pos hBLO_pos]
    have h : |omega6 y - omega4 y| ≤ 1 / 16 := by linarith [abs_sub (omega6 y) (omega4 y)]
    nlinarith
  rw [TruthMines.UnitDistanceDensity10D.omega6_eq_sphericalOmega] at hom6_err
  rw [TruthMines.UnitDistanceDensity10D.omega4_eq_sphericalOmega] at hom4_err
  rw [TruthMines.UnitDistanceDensity10D.omega6_eq_sphericalOmega, TruthMines.UnitDistanceDensity10D.omega4_eq_sphericalOmega] at hdiff_abs
  rw [TruthMines.UnitDistanceDensity10D.omega8_eq_sphericalOmega]
  have hstep := TruthMines.Core.Verification.BesselRecurrenceSoundness.sphericalOmegaStep_sound_scale
    (scale := B_LO) (d := 6) (yMinSq := 256) (by unfold B_LO; omega)
    (by omega) hy_pos (by norm_num) hom6_err hom4_err hiy2_hi hiy2_lo hiy2_256 hdiff_abs
  simpa only [show 6 * (6 - 2) = 24 by rfl,
    show 6 + 2 = 8 by rfl] using hstep.trans (by unfold B_LO; norm_num)

theorem hankelOut_om10_sound {om8 om6 : SInt} {invY2 : Nat} {y : ℝ}
    (hy16 : 16 ≤ y) (hsq4 : 4 ≤ Real.sqrt y)
    (hom8_err : |om8.toReal - (B_LO : ℝ) * omega8 y| ≤ 10)
    (hom6_err : |om6.toReal - (B_LO : ℝ) * omega6 y| ≤ 22)
    (hiy2_hi : (invY2 : ℝ) ≤ (B_LO : ℝ) / y ^ 2)
    (hiy2_lo : (B_LO : ℝ) / y ^ 2 - (invY2 : ℝ) ≤ 2)
    (hiy2_256 : (invY2 : ℝ) ≤ (B_LO : ℝ) / 256) :
    |(sTdivNat (sMulNat (sAdd om8 (sNeg om6)) (48 * invY2)) B_LO).toReal -
      (B_LO : ℝ) * omega10 y| ≤ 10 := by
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

theorem hankelOut_om12_sound {om10 om8 : SInt} {invY2 : Nat} {y : ℝ}
    (hy16 : 16 ≤ y)
    (hom10_err : |om10.toReal - (B_LO : ℝ) * omega10 y| ≤ 10)
    (hom8_err : |om8.toReal - (B_LO : ℝ) * omega8 y| ≤ 10)
    (hiy2_hi : (invY2 : ℝ) ≤ (B_LO : ℝ) / y ^ 2)
    (hiy2_lo : (B_LO : ℝ) / y ^ 2 - (invY2 : ℝ) ≤ 2)
    (hiy2_256 : (invY2 : ℝ) ≤ (B_LO : ℝ) / 256) :
    |(sTdivNat (sMulNat (sAdd om10 (sNeg om8)) (80 * invY2)) B_LO).toReal -
      (B_LO : ℝ) * omega12 y| ≤ 10 := by
  have hBLO_pos : (0 : ℝ) < (B_LO : ℝ) := by unfold B_LO; positivity
  have hy_pos : 0 < y := lt_of_lt_of_le (by norm_num) hy16
  have hy4_le : 4 ≤ y := by linarith
  have hy3 : (4096 : ℝ) ≤ y ^ 3 := by
    calc (4096 : ℝ) = 16 ^ 3 := by norm_num
      _ ≤ y ^ 3 := pow_le_pow_left₀ (by norm_num) hy16 3
  have hy4 : (65536 : ℝ) ≤ y ^ 4 := by
    calc (65536 : ℝ) = 16 ^ 4 := by norm_num
      _ ≤ y ^ 4 := pow_le_pow_left₀ (by norm_num) hy16 4
  have hom10_decay : |omega10 y| ≤ 384 / 65536 :=
    (abs_omega10_le_div_pow_4 hy4_le).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hy4)
  have hom8_decay : |omega8 y| ≤ 24 / 4096 :=
    (abs_omega8_le_24_div_cube hy4_le).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hy3)
  have hdiff_abs : |(B_LO : ℝ) * (omega10 y - omega8 y)| ≤ (B_LO : ℝ) / 64 := by
    rw [abs_mul, abs_of_pos hBLO_pos]
    have h : |omega10 y - omega8 y| ≤ 1 / 64 := by linarith [abs_sub (omega10 y) (omega8 y)]
    nlinarith
  rw [TruthMines.UnitDistanceDensity10D.omega10_eq_sphericalOmega] at hom10_err
  rw [TruthMines.UnitDistanceDensity10D.omega8_eq_sphericalOmega] at hom8_err
  rw [TruthMines.UnitDistanceDensity10D.omega10_eq_sphericalOmega, TruthMines.UnitDistanceDensity10D.omega8_eq_sphericalOmega] at hdiff_abs
  rw [TruthMines.UnitDistanceDensity12D.omega12_eq_sphericalOmega]
  have hstep := TruthMines.Core.Verification.BesselRecurrenceSoundness.sphericalOmegaStep_sound_scale
    (scale := B_LO) (d := 10) (yMinSq := 256) (by unfold B_LO; omega)
    (by omega) hy_pos (by norm_num) hom10_err hom8_err hiy2_hi hiy2_lo hiy2_256 hdiff_abs
  simpa only [show 10 * (10 - 2) = 80 by rfl,
    show 10 + 2 = 12 by rfl] using hstep.trans (by unfold B_LO; norm_num)

end

end TruthMines.UnitDistanceDensity12D
