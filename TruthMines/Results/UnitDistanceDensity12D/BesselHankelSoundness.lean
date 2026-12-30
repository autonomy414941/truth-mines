module

public import TruthMines.Results.UnitDistanceDensity10D.BesselHankelSoundness
public import TruthMines.Results.UnitDistanceDensity12D.Spherical12DProfile
public import TruthMines.Results.UnitDistanceDensity12D.IntervalChecker
public import TruthMines.Core.Verification.BesselIntervalSoundness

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
  have hBLO_nat : 1 ≤ B_LO := by unfold B_LO; omega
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
  have ht := abs_sTdivNat_sub_div_le (sMulNat (sAdd om6 (sNeg om4)) (24 * invY2)) hBLO_nat
  rw [sMulNat_toReal, sAdd_toReal, sNeg_toReal] at ht
  simp only [Nat.cast_mul, Nat.cast_ofNat] at ht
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
  have hdiff_err : |(om6.toReal + -om4.toReal) - (B_LO : ℝ) * (omega6 y - omega4 y)| ≤ 39 := by
    have h : (om6.toReal + -om4.toReal) - (B_LO : ℝ) * (omega6 y - omega4 y) =
        (om6.toReal - (B_LO : ℝ) * omega6 y) - (om4.toReal - (B_LO : ℝ) * omega4 y) := by ring
    rw [h]
    linarith [abs_sub (om6.toReal - (B_LO : ℝ) * omega6 y) (om4.toReal - (B_LO : ℝ) * omega4 y)]
  have hiy2_err : |(invY2 : ℝ) - (B_LO : ℝ) / y ^ 2| ≤ 2 := by
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hiy2_abs : |(invY2 : ℝ)| ≤ (B_LO : ℝ) / 256 := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hiy2_256
  have hbi := bilinear_err hdiff_err hiy2_err hiy2_abs hdiff_abs
  have hom8_id : omega8 y = 24 * (omega6 y - omega4 y) / y ^ 2 := by
    rw [eq_div_iff (sq_pos_of_pos hy_pos).ne', mul_comm, sq_mul_omega8_eq_sub]
  have hq :
      |((om6.toReal + -om4.toReal) * (24 * (invY2 : ℝ))) / (B_LO : ℝ) -
        (B_LO : ℝ) * omega8 y| ≤ 7 := by
    rw [hom8_id]
    have hrew :
        ((om6.toReal + -om4.toReal) * (24 * (invY2 : ℝ))) / (B_LO : ℝ) -
          (B_LO : ℝ) * (24 * (omega6 y - omega4 y) / y ^ 2) =
        24 * ((om6.toReal + -om4.toReal) * (invY2 : ℝ) -
          ((B_LO : ℝ) * (omega6 y - omega4 y)) * ((B_LO : ℝ) / y ^ 2)) / (B_LO : ℝ) := by
      field_simp [hBLO_pos.ne', hy_pos.ne']
    rw [hrew, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 24),
        abs_of_pos hBLO_pos, div_le_iff₀ hBLO_pos]
    linarith
  exact ((abs_sub_le _ _ _).trans (add_le_add ht hq)).trans (by norm_num)

theorem hankelOut_om10_sound {om8 om6 : SInt} {invY2 : Nat} {y : ℝ}
    (hy16 : 16 ≤ y) (hsq4 : 4 ≤ Real.sqrt y)
    (hom8_err : |om8.toReal - (B_LO : ℝ) * omega8 y| ≤ 10)
    (hom6_err : |om6.toReal - (B_LO : ℝ) * omega6 y| ≤ 22)
    (hiy2_hi : (invY2 : ℝ) ≤ (B_LO : ℝ) / y ^ 2)
    (hiy2_lo : (B_LO : ℝ) / y ^ 2 - (invY2 : ℝ) ≤ 2)
    (hiy2_256 : (invY2 : ℝ) ≤ (B_LO : ℝ) / 256) :
    |(sTdivNat (sMulNat (sAdd om8 (sNeg om6)) (48 * invY2)) B_LO).toReal -
      (B_LO : ℝ) * omega10 y| ≤ 10 := by
  have hBLO_nat : 1 ≤ B_LO := by unfold B_LO; omega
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
  have ht := abs_sTdivNat_sub_div_le (sMulNat (sAdd om8 (sNeg om6)) (48 * invY2)) hBLO_nat
  rw [sMulNat_toReal, sAdd_toReal, sNeg_toReal] at ht
  simp only [Nat.cast_mul, Nat.cast_ofNat] at ht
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
  have hdiff_err : |(om8.toReal + -om6.toReal) - (B_LO : ℝ) * (omega8 y - omega6 y)| ≤ 32 := by
    have h : (om8.toReal + -om6.toReal) - (B_LO : ℝ) * (omega8 y - omega6 y) =
        (om8.toReal - (B_LO : ℝ) * omega8 y) - (om6.toReal - (B_LO : ℝ) * omega6 y) := by ring
    rw [h]
    linarith [abs_sub (om8.toReal - (B_LO : ℝ) * omega8 y) (om6.toReal - (B_LO : ℝ) * omega6 y)]
  have hiy2_err : |(invY2 : ℝ) - (B_LO : ℝ) / y ^ 2| ≤ 2 := by
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hiy2_abs : |(invY2 : ℝ)| ≤ (B_LO : ℝ) / 256 := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hiy2_256
  have hbi := bilinear_err hdiff_err hiy2_err hiy2_abs hdiff_abs
  have hom10_id : omega10 y = 48 * (omega8 y - omega6 y) / y ^ 2 := by
    rw [eq_div_iff (sq_pos_of_pos hy_pos).ne', mul_comm, sq_mul_omega10_eq_sub]
  have hq :
      |((om8.toReal + -om6.toReal) * (48 * (invY2 : ℝ))) / (B_LO : ℝ) -
        (B_LO : ℝ) * omega10 y| ≤ 8 := by
    rw [hom10_id]
    have hrew :
        ((om8.toReal + -om6.toReal) * (48 * (invY2 : ℝ))) / (B_LO : ℝ) -
          (B_LO : ℝ) * (48 * (omega8 y - omega6 y) / y ^ 2) =
        48 * ((om8.toReal + -om6.toReal) * (invY2 : ℝ) -
          ((B_LO : ℝ) * (omega8 y - omega6 y)) * ((B_LO : ℝ) / y ^ 2)) / (B_LO : ℝ) := by
      field_simp [hBLO_pos.ne', hy_pos.ne']
    rw [hrew, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 48),
        abs_of_pos hBLO_pos, div_le_iff₀ hBLO_pos]
    linarith
  exact ((abs_sub_le _ _ _).trans (add_le_add ht hq)).trans (by norm_num)

theorem hankelOut_om12_sound {om10 om8 : SInt} {invY2 : Nat} {y : ℝ}
    (hy16 : 16 ≤ y)
    (hom10_err : |om10.toReal - (B_LO : ℝ) * omega10 y| ≤ 10)
    (hom8_err : |om8.toReal - (B_LO : ℝ) * omega8 y| ≤ 10)
    (hiy2_hi : (invY2 : ℝ) ≤ (B_LO : ℝ) / y ^ 2)
    (hiy2_lo : (B_LO : ℝ) / y ^ 2 - (invY2 : ℝ) ≤ 2)
    (hiy2_256 : (invY2 : ℝ) ≤ (B_LO : ℝ) / 256) :
    |(sTdivNat (sMulNat (sAdd om10 (sNeg om8)) (80 * invY2)) B_LO).toReal -
      (B_LO : ℝ) * omega12 y| ≤ 10 := by
  have hBLO_nat : 1 ≤ B_LO := by unfold B_LO; omega
  have hBLO_pos : (0 : ℝ) < (B_LO : ℝ) := by unfold B_LO; positivity
  have hy_pos : 0 < y := lt_of_lt_of_le (by norm_num) hy16
  have hy4_le : 4 ≤ y := by linarith
  have hy3 : (4096 : ℝ) ≤ y ^ 3 := by
    calc (4096 : ℝ) = 16 ^ 3 := by norm_num
      _ ≤ y ^ 3 := pow_le_pow_left₀ (by norm_num) hy16 3
  have hy4 : (65536 : ℝ) ≤ y ^ 4 := by
    calc (65536 : ℝ) = 16 ^ 4 := by norm_num
      _ ≤ y ^ 4 := pow_le_pow_left₀ (by norm_num) hy16 4
  have ht := abs_sTdivNat_sub_div_le (sMulNat (sAdd om10 (sNeg om8)) (80 * invY2)) hBLO_nat
  rw [sMulNat_toReal, sAdd_toReal, sNeg_toReal] at ht
  simp only [Nat.cast_mul, Nat.cast_ofNat] at ht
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
  have hdiff_err : |(om10.toReal + -om8.toReal) - (B_LO : ℝ) * (omega10 y - omega8 y)| ≤ 20 := by
    have h : (om10.toReal + -om8.toReal) - (B_LO : ℝ) * (omega10 y - omega8 y) =
        (om10.toReal - (B_LO : ℝ) * omega10 y) - (om8.toReal - (B_LO : ℝ) * omega8 y) := by ring
    rw [h]
    linarith [abs_sub (om10.toReal - (B_LO : ℝ) * omega10 y) (om8.toReal - (B_LO : ℝ) * omega8 y)]
  have hiy2_err : |(invY2 : ℝ) - (B_LO : ℝ) / y ^ 2| ≤ 2 := by
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hiy2_abs : |(invY2 : ℝ)| ≤ (B_LO : ℝ) / 256 := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hiy2_256
  have hbi := bilinear_err hdiff_err hiy2_err hiy2_abs hdiff_abs
  have hom12_id : omega12 y = 80 * (omega10 y - omega8 y) / y ^ 2 := by
    rw [eq_div_iff (sq_pos_of_pos hy_pos).ne', mul_comm, sq_mul_omega12_eq_sub]
  have hq :
      |((om10.toReal + -om8.toReal) * (80 * (invY2 : ℝ))) / (B_LO : ℝ) -
        (B_LO : ℝ) * omega12 y| ≤ 9 := by
    rw [hom12_id]
    have hrew :
        ((om10.toReal + -om8.toReal) * (80 * (invY2 : ℝ))) / (B_LO : ℝ) -
          (B_LO : ℝ) * (80 * (omega10 y - omega8 y) / y ^ 2) =
        80 * ((om10.toReal + -om8.toReal) * (invY2 : ℝ) -
          ((B_LO : ℝ) * (omega10 y - omega8 y)) * ((B_LO : ℝ) / y ^ 2)) / (B_LO : ℝ) := by
      field_simp [hBLO_pos.ne', hy_pos.ne']
    rw [hrew, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 80),
        abs_of_pos hBLO_pos, div_le_iff₀ hBLO_pos]
    linarith
  exact ((abs_sub_le _ _ _).trans (add_le_add ht hq)).trans (by norm_num)

end

end TruthMines.UnitDistanceDensity12D
