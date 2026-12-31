module

public import TruthMines.Results.UnitDistanceDensity12D.BesselHankelSoundness
public import TruthMines.Results.UnitDistanceDensity14D.Spherical14DProfile
public import TruthMines.Results.UnitDistanceDensity14D.IntervalChecker
public import TruthMines.Core.Verification.BesselRecurrenceSoundness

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
  have hBLO_pos : (0 : ℝ) < (B_LO : ℝ) := by unfold B_LO; positivity
  have hy_pos : 0 < y := lt_of_lt_of_le (by norm_num) hy16
  have hy4_le : 4 ≤ y := by linarith
  have hy4 : (65536 : ℝ) ≤ y ^ 4 := by
    calc (65536 : ℝ) = 16 ^ 4 := by norm_num
      _ ≤ y ^ 4 := pow_le_pow_left₀ (by norm_num) hy16 4
  have hy5 : (1048576 : ℝ) ≤ y ^ 5 := by
    calc (1048576 : ℝ) = 16 ^ 5 := by norm_num
      _ ≤ y ^ 5 := pow_le_pow_left₀ (by norm_num) hy16 5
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
  rw [TruthMines.UnitDistanceDensity12D.omega12_eq_sphericalOmega] at hom12_err
  rw [TruthMines.UnitDistanceDensity10D.omega10_eq_sphericalOmega] at hom10_err
  rw [TruthMines.UnitDistanceDensity12D.omega12_eq_sphericalOmega, TruthMines.UnitDistanceDensity10D.omega10_eq_sphericalOmega] at hdiff_abs
  rw [TruthMines.UnitDistanceDensity14D.omega14_eq_sphericalOmega]
  have hstep := TruthMines.Core.Verification.BesselRecurrenceSoundness.sphericalOmegaStep_sound_scale
    (scale := B_LO) (d := 12) (yMinSq := 256) (by unfold B_LO; omega)
    (by omega) hy_pos (by norm_num) hom12_err hom10_err hiy2_hi hiy2_lo hiy2_256 hdiff_abs
  simpa only [show 12 * (12 - 2) = 120 by rfl,
    show 12 + 2 = 14 by rfl] using hstep.trans (by unfold B_LO; norm_num)

end

end TruthMines.UnitDistanceDensity14D

