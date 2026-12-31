module

public import TruthMines.Results.UnitDistanceDensity14D.BesselHankelSoundness
public import TruthMines.Results.UnitDistanceDensity16D.Spherical16DProfile
public import TruthMines.Results.UnitDistanceDensity16D.IntervalChecker
public import TruthMines.Core.Verification.BesselRecurrenceSoundness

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
  have hBLO_pos : (0 : ℝ) < (B_LO : ℝ) := by unfold B_LO; positivity
  have hy_pos : 0 < y := lt_of_lt_of_le (by norm_num) hy16
  have hy4_le : 4 ≤ y := by linarith
  have hy5 : (1048576 : ℝ) ≤ y ^ 5 := by
    calc (1048576 : ℝ) = 16 ^ 5 := by norm_num
      _ ≤ y ^ 5 := pow_le_pow_left₀ (by norm_num) hy16 5
  have hy6 : (16777216 : ℝ) ≤ y ^ 6 := by
    calc (16777216 : ℝ) = 16 ^ 6 := by norm_num
      _ ≤ y ^ 6 := pow_le_pow_left₀ (by norm_num) hy16 6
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
  rw [TruthMines.UnitDistanceDensity14D.omega14_eq_sphericalOmega] at hom14_err
  rw [TruthMines.UnitDistanceDensity12D.omega12_eq_sphericalOmega] at hom12_err
  rw [TruthMines.UnitDistanceDensity14D.omega14_eq_sphericalOmega, TruthMines.UnitDistanceDensity12D.omega12_eq_sphericalOmega] at hdiff_abs
  rw [TruthMines.UnitDistanceDensity16D.omega16_eq_sphericalOmega]
  have hstep := TruthMines.Core.Verification.BesselRecurrenceSoundness.sphericalOmegaStep_sound_scale
    (scale := B_LO) (d := 14) (yMinSq := 256) (by unfold B_LO; omega)
    (by omega) hy_pos (by norm_num) hom14_err hom12_err hiy2_hi hiy2_lo hiy2_256 hdiff_abs
  simpa only [show 14 * (14 - 2) = 168 by rfl,
    show 14 + 2 = 16 by rfl] using hstep.trans (by unfold B_LO; norm_num)

end

end TruthMines.UnitDistanceDensity16D


