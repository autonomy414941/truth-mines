module

public import TruthMines.Results.UnitDistanceDensity18D.BesselHankelSoundness
public import TruthMines.Results.UnitDistanceDensity20D.Spherical20DProfile
public import TruthMines.Results.UnitDistanceDensity20D.IntervalChecker
public import TruthMines.Core.Verification.BesselIntervalSoundness

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity20D

open TruthMines.UnitDistanceDensity16D (omega16 abs_omega16_le_div_pow_7)
open TruthMines.UnitDistanceDensity18D (omega18 abs_omega18_le_div_pow_8)
open TruthMines.Core.Verification.BesselIntervalSoundness (bilinear_err)

open TruthMines.UnitDistanceDensity4D
open TruthMines.Core.Verification.KernelFixedPoint

noncomputable section

theorem hankelOut_om20_sound {om18 om16 : SInt} {invY2 : Nat} {y : ℝ}
    (hy16 : 16 ≤ y)
    (hom18_err : |om18.toReal - (B_EVAL : ℝ) * omega18 y| ≤ 132)
    (hom16_err : |om16.toReal - (B_EVAL : ℝ) * omega16 y| ≤ 82)
    (hiy2_hi : (invY2 : ℝ) ≤ (B_EVAL : ℝ) / y ^ 2)
    (hiy2_lo : (B_EVAL : ℝ) / y ^ 2 - (invY2 : ℝ) ≤ 2)
    (hiy2_256 : (invY2 : ℝ) ≤ (B_EVAL : ℝ) / 256) :
    |(sTdivNat (sMulNat (sAdd om18 (sNeg om16)) (288 * invY2)) B_EVAL).toReal -
      (B_EVAL : ℝ) * omega20 y| ≤ 250 := by
  have hBLO_nat : 1 ≤ B_EVAL := by unfold B_EVAL; omega
  have hBLO_pos : (0 : ℝ) < (B_EVAL : ℝ) := by unfold B_EVAL; positivity
  have hy_pos : 0 < y := lt_of_lt_of_le (by norm_num) hy16
  have hy4_le : 4 ≤ y := by linarith
  have hy7 : (268435456 : ℝ) ≤ y ^ 7 := by
    calc (268435456 : ℝ) = 16 ^ 7 := by norm_num
      _ ≤ y ^ 7 := pow_le_pow_left₀ (by norm_num) hy16 7
  have hy8 : (4294967296 : ℝ) ≤ y ^ 8 := by
    calc (4294967296 : ℝ) = 16 ^ 8 := by norm_num
      _ ≤ y ^ 8 := pow_le_pow_left₀ (by norm_num) hy16 8
  have ht := abs_sTdivNat_sub_div_le (sMulNat (sAdd om18 (sNeg om16)) (288 * invY2)) hBLO_nat
  rw [sMulNat_toReal, sAdd_toReal, sNeg_toReal] at ht
  simp only [Nat.cast_mul, Nat.cast_ofNat] at ht
  have hom18_decay : |omega18 y| ≤ 10321920 / 4294967296 :=
    (abs_omega18_le_div_pow_8 hy4_le).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hy8)
  have hom16_decay : |omega16 y| ≤ 645120 / 268435456 :=
    (abs_omega16_le_div_pow_7 hy4_le).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hy7)
  have hdiff_abs : |(B_EVAL : ℝ) * (omega18 y - omega16 y)| ≤ (B_EVAL : ℝ) / 200 := by
    rw [abs_mul, abs_of_pos hBLO_pos]
    have h : |omega18 y - omega16 y| ≤ 1 / 200 := by linarith [abs_sub (omega18 y) (omega16 y)]
    nlinarith
  have hdiff_err : |(om18.toReal + -om16.toReal) - (B_EVAL : ℝ) * (omega18 y - omega16 y)| ≤ 214 := by
    have h : (om18.toReal + -om16.toReal) - (B_EVAL : ℝ) * (omega18 y - omega16 y) =
        (om18.toReal - (B_EVAL : ℝ) * omega18 y) - (om16.toReal - (B_EVAL : ℝ) * omega16 y) := by ring
    rw [h]
    linarith [abs_sub (om18.toReal - (B_EVAL : ℝ) * omega18 y) (om16.toReal - (B_EVAL : ℝ) * omega16 y)]
  have hiy2_err : |(invY2 : ℝ) - (B_EVAL : ℝ) / y ^ 2| ≤ 2 := by
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hiy2_abs : |(invY2 : ℝ)| ≤ (B_EVAL : ℝ) / 256 := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hiy2_256
  have hbi := bilinear_err hdiff_err hiy2_err hiy2_abs hdiff_abs
  have hom20_id : omega20 y = 288 * (omega18 y - omega16 y) / y ^ 2 := by
    rw [eq_div_iff (sq_pos_of_pos hy_pos).ne', mul_comm, sq_mul_omega20_eq_sub]
  have hq :
      |((om18.toReal + -om16.toReal) * (288 * (invY2 : ℝ))) / (B_EVAL : ℝ) -
        (B_EVAL : ℝ) * omega20 y| ≤ 245 := by
    rw [hom20_id]
    have hrew :
        ((om18.toReal + -om16.toReal) * (288 * (invY2 : ℝ))) / (B_EVAL : ℝ) -
          (B_EVAL : ℝ) * (288 * (omega18 y - omega16 y) / y ^ 2) =
        288 * ((om18.toReal + -om16.toReal) * (invY2 : ℝ) -
          ((B_EVAL : ℝ) * (omega18 y - omega16 y)) * ((B_EVAL : ℝ) / y ^ 2)) / (B_EVAL : ℝ) := by
      field_simp [hBLO_pos.ne', hy_pos.ne']
    rw [hrew, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 288),
        abs_of_pos hBLO_pos, div_le_iff₀ hBLO_pos]
    linarith
  exact ((abs_sub_le _ _ _).trans (add_le_add ht hq)).trans (by norm_num)

end

end TruthMines.UnitDistanceDensity20D
