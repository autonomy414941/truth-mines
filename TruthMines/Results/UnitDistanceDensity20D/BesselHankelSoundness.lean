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
  have hBLO_pos : (0 : ℝ) < (B_EVAL : ℝ) := by unfold B_EVAL; positivity
  have hy_pos : 0 < y := lt_of_lt_of_le (by norm_num) hy16
  have hy4_le : 4 ≤ y := by linarith
  have hy7 : (268435456 : ℝ) ≤ y ^ 7 := by
    calc (268435456 : ℝ) = 16 ^ 7 := by norm_num
      _ ≤ y ^ 7 := pow_le_pow_left₀ (by norm_num) hy16 7
  have hy8 : (4294967296 : ℝ) ≤ y ^ 8 := by
    calc (4294967296 : ℝ) = 16 ^ 8 := by norm_num
      _ ≤ y ^ 8 := pow_le_pow_left₀ (by norm_num) hy16 8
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
  have hstep := TruthMines.Core.Verification.BesselIntervalSoundness.scaledRecurrenceStep_sound
    (scale := B_EVAL) (coeff := 288) (yMinSq := 256) (by unfold B_EVAL; omega)
    hy_pos (by simpa using sq_mul_omega20_eq_sub y)
    hom18_err hom16_err hiy2_hi hiy2_lo hiy2_256 hdiff_abs
  exact hstep.trans (by unfold B_EVAL; norm_num)

end

end TruthMines.UnitDistanceDensity20D
