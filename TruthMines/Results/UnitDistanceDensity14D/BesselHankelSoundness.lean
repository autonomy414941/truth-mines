module

public import TruthMines.Results.UnitDistanceDensity12D.BesselHankelSoundness
public import TruthMines.Results.UnitDistanceDensity14D.Spherical14DProfile
public import TruthMines.Results.UnitDistanceDensity14D.IntervalChecker
public import TruthMines.Core.Verification.BesselIntervalSoundness

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity14D

open TruthMines.UnitDistanceDensity10D (omega10 abs_omega10_le_div_pow_4)
open TruthMines.UnitDistanceDensity12D (omega12 abs_omega12_le_div_pow_5)
open TruthMines.Core.Verification.BesselIntervalSoundness (bilinear_err)

open TruthMines.UnitDistanceDensity4D
open TruthMines.Core.Verification.KernelFixedPoint

noncomputable section

theorem hankelOut_om14_sound {om12 om10 : SInt} {invY2 : Nat} {y : ℝ}
    (hy16 : 16 ≤ y)
    (hom12_err : |om12.toReal - (B_LO : ℝ) * omega12 y| ≤ 10)
    (hom10_err : |om10.toReal - (B_LO : ℝ) * omega10 y| ≤ 10)
    (hiy2_hi : (invY2 : ℝ) ≤ (B_LO : ℝ) / y ^ 2)
    (hiy2_lo : (B_LO : ℝ) / y ^ 2 - (invY2 : ℝ) ≤ 2)
    (hiy2_256 : (invY2 : ℝ) ≤ (B_LO : ℝ) / 256) :
    |(sTdivNat (sMulNat (sAdd om12 (sNeg om10)) (120 * invY2)) B_LO).toReal -
      (B_LO : ℝ) * omega14 y| ≤ 14 := by
  have hBLO_nat : 1 ≤ B_LO := by unfold B_LO; omega
  have hBLO_pos : (0 : ℝ) < (B_LO : ℝ) := by unfold B_LO; positivity
  have hy_pos : 0 < y := lt_of_lt_of_le (by norm_num) hy16
  have hy4_le : 4 ≤ y := by linarith
  have hy4 : (65536 : ℝ) ≤ y ^ 4 := by
    calc (65536 : ℝ) = 16 ^ 4 := by norm_num
      _ ≤ y ^ 4 := pow_le_pow_left₀ (by norm_num) hy16 4
  have hy5 : (1048576 : ℝ) ≤ y ^ 5 := by
    calc (1048576 : ℝ) = 16 ^ 5 := by norm_num
      _ ≤ y ^ 5 := pow_le_pow_left₀ (by norm_num) hy16 5
  have ht := abs_sTdivNat_sub_div_le (sMulNat (sAdd om12 (sNeg om10)) (120 * invY2)) hBLO_nat
  rw [sMulNat_toReal, sAdd_toReal, sNeg_toReal] at ht
  simp only [Nat.cast_mul, Nat.cast_ofNat] at ht
  have hom12_decay : |omega12 y| ≤ 3840 / 1048576 :=
    (abs_omega12_le_div_pow_5 hy4_le).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hy5)
  have hom10_decay : |omega10 y| ≤ 384 / 65536 :=
    (abs_omega10_le_div_pow_4 hy4_le).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hy4)
  have hdiff_abs : |(B_LO : ℝ) * (omega12 y - omega10 y)| ≤ (B_LO : ℝ) / 96 := by
    rw [abs_mul, abs_of_pos hBLO_pos]
    have h : |omega12 y - omega10 y| ≤ 1 / 96 := by linarith [abs_sub (omega12 y) (omega10 y)]
    nlinarith
  have hdiff_err : |(om12.toReal + -om10.toReal) - (B_LO : ℝ) * (omega12 y - omega10 y)| ≤ 20 := by
    have h : (om12.toReal + -om10.toReal) - (B_LO : ℝ) * (omega12 y - omega10 y) =
        (om12.toReal - (B_LO : ℝ) * omega12 y) - (om10.toReal - (B_LO : ℝ) * omega10 y) := by ring
    rw [h]
    linarith [abs_sub (om12.toReal - (B_LO : ℝ) * omega12 y) (om10.toReal - (B_LO : ℝ) * omega10 y)]
  have hiy2_err : |(invY2 : ℝ) - (B_LO : ℝ) / y ^ 2| ≤ 2 := by
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hiy2_abs : |(invY2 : ℝ)| ≤ (B_LO : ℝ) / 256 := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hiy2_256
  have hbi := bilinear_err hdiff_err hiy2_err hiy2_abs hdiff_abs
  have hom14_id : omega14 y = 120 * (omega12 y - omega10 y) / y ^ 2 := by
    rw [eq_div_iff (sq_pos_of_pos hy_pos).ne', mul_comm, sq_mul_omega14_eq_sub]
  have hq :
      |((om12.toReal + -om10.toReal) * (120 * (invY2 : ℝ))) / (B_LO : ℝ) -
        (B_LO : ℝ) * omega14 y| ≤ 13 := by
    rw [hom14_id]
    have hrew :
        ((om12.toReal + -om10.toReal) * (120 * (invY2 : ℝ))) / (B_LO : ℝ) -
          (B_LO : ℝ) * (120 * (omega12 y - omega10 y) / y ^ 2) =
        120 * ((om12.toReal + -om10.toReal) * (invY2 : ℝ) -
          ((B_LO : ℝ) * (omega12 y - omega10 y)) * ((B_LO : ℝ) / y ^ 2)) / (B_LO : ℝ) := by
      field_simp [hBLO_pos.ne', hy_pos.ne']
    rw [hrew, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 120),
        abs_of_pos hBLO_pos, div_le_iff₀ hBLO_pos]
    unfold B_LO at hbi ⊢
    norm_num at hbi ⊢
    linarith
  exact ((abs_sub_le _ _ _).trans (add_le_add ht hq)).trans (by norm_num)

end

end TruthMines.UnitDistanceDensity14D

