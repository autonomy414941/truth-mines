module

public import TruthMines.Results.UnitDistanceDensity14D.BesselHankelSoundness
public import TruthMines.Results.UnitDistanceDensity16D.Spherical16DProfile
public import TruthMines.Results.UnitDistanceDensity16D.IntervalChecker
public import TruthMines.Core.Verification.BesselIntervalSoundness

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity16D

open TruthMines.UnitDistanceDensity12D (omega12 abs_omega12_le_div_pow_5)
open TruthMines.UnitDistanceDensity14D (omega14 abs_omega14_le_div_pow_6)
open TruthMines.Core.Verification.BesselIntervalSoundness (bilinear_err)

open TruthMines.UnitDistanceDensity4D
open TruthMines.Core.Verification.KernelFixedPoint

noncomputable section

theorem hankelOut_om16_sound {om14 om12 : SInt} {invY2 : Nat} {y : ℝ}
    (hy16 : 16 ≤ y)
    (hom14_err : |om14.toReal - (B_LO : ℝ) * omega14 y| ≤ 14)
    (hom12_err : |om12.toReal - (B_LO : ℝ) * omega12 y| ≤ 10)
    (hiy2_hi : (invY2 : ℝ) ≤ (B_LO : ℝ) / y ^ 2)
    (hiy2_lo : (B_LO : ℝ) / y ^ 2 - (invY2 : ℝ) ≤ 2)
    (hiy2_256 : (invY2 : ℝ) ≤ (B_LO : ℝ) / 256) :
    |(sTdivNat (sMulNat (sAdd om14 (sNeg om12)) (168 * invY2)) B_LO).toReal -
      (B_LO : ℝ) * omega16 y| ≤ 20 := by
  have hBLO_nat : 1 ≤ B_LO := by unfold B_LO; omega
  have hBLO_pos : (0 : ℝ) < (B_LO : ℝ) := by unfold B_LO; positivity
  have hy_pos : 0 < y := lt_of_lt_of_le (by norm_num) hy16
  have hy4_le : 4 ≤ y := by linarith
  have hy5 : (1048576 : ℝ) ≤ y ^ 5 := by
    calc (1048576 : ℝ) = 16 ^ 5 := by norm_num
      _ ≤ y ^ 5 := pow_le_pow_left₀ (by norm_num) hy16 5
  have hy6 : (16777216 : ℝ) ≤ y ^ 6 := by
    calc (16777216 : ℝ) = 16 ^ 6 := by norm_num
      _ ≤ y ^ 6 := pow_le_pow_left₀ (by norm_num) hy16 6
  have ht := abs_sTdivNat_sub_div_le (sMulNat (sAdd om14 (sNeg om12)) (168 * invY2)) hBLO_nat
  rw [sMulNat_toReal, sAdd_toReal, sNeg_toReal] at ht
  simp only [Nat.cast_mul, Nat.cast_ofNat] at ht
  have hom14_decay : |omega14 y| ≤ 46080 / 16777216 :=
    (abs_omega14_le_div_pow_6 hy4_le).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hy6)
  have hom12_decay : |omega12 y| ≤ 3840 / 1048576 :=
    (abs_omega12_le_div_pow_5 hy4_le).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hy5)
  have hdiff_abs : |(B_LO : ℝ) * (omega14 y - omega12 y)| ≤ (B_LO : ℝ) / 150 := by
    rw [abs_mul, abs_of_pos hBLO_pos]
    have h : |omega14 y - omega12 y| ≤ 1 / 150 := by linarith [abs_sub (omega14 y) (omega12 y)]
    nlinarith
  have hdiff_err : |(om14.toReal + -om12.toReal) - (B_LO : ℝ) * (omega14 y - omega12 y)| ≤ 24 := by
    have h : (om14.toReal + -om12.toReal) - (B_LO : ℝ) * (omega14 y - omega12 y) =
        (om14.toReal - (B_LO : ℝ) * omega14 y) - (om12.toReal - (B_LO : ℝ) * omega12 y) := by ring
    rw [h]
    linarith [abs_sub (om14.toReal - (B_LO : ℝ) * omega14 y) (om12.toReal - (B_LO : ℝ) * omega12 y)]
  have hiy2_err : |(invY2 : ℝ) - (B_LO : ℝ) / y ^ 2| ≤ 2 := by
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hiy2_abs : |(invY2 : ℝ)| ≤ (B_LO : ℝ) / 256 := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hiy2_256
  have hbi := bilinear_err hdiff_err hiy2_err hiy2_abs hdiff_abs
  have hom16_id : omega16 y = 168 * (omega14 y - omega12 y) / y ^ 2 := by
    rw [eq_div_iff (sq_pos_of_pos hy_pos).ne', mul_comm, sq_mul_omega16_eq_sub]
  have hq :
      |((om14.toReal + -om12.toReal) * (168 * (invY2 : ℝ))) / (B_LO : ℝ) -
        (B_LO : ℝ) * omega16 y| ≤ 19 := by
    rw [hom16_id]
    have hrew :
        ((om14.toReal + -om12.toReal) * (168 * (invY2 : ℝ))) / (B_LO : ℝ) -
          (B_LO : ℝ) * (168 * (omega14 y - omega12 y) / y ^ 2) =
        168 * ((om14.toReal + -om12.toReal) * (invY2 : ℝ) -
          ((B_LO : ℝ) * (omega14 y - omega12 y)) * ((B_LO : ℝ) / y ^ 2)) / (B_LO : ℝ) := by
      field_simp [hBLO_pos.ne', hy_pos.ne']
    rw [hrew, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 168),
        abs_of_pos hBLO_pos, div_le_iff₀ hBLO_pos]
    unfold B_LO at hbi ⊢
    norm_num at hbi ⊢
    linarith
  exact ((abs_sub_le _ _ _).trans (add_le_add ht hq)).trans (by norm_num)

end

end TruthMines.UnitDistanceDensity16D


