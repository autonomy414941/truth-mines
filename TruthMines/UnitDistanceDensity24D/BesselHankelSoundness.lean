import TruthMines.UnitDistanceDensity24D.Spherical24DProfile
import TruthMines.UnitDistanceDensity24D.IntervalChecker
import TruthMines.Core.Verification.SphericalBesselHorner

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity24D

open TruthMines.Core.SphericalRotationalAverage (sphericalOmega eq_sphericalOmega_add_two)
open TruthMines.UnitDistanceDensity10D
  (omega6 omega8 omega4_eq_sphericalOmega omega6_eq_sphericalOmega omega8_eq_sphericalOmega
   abs_omega6_le_8_div_sq_sqrt abs_omega8_le_24_div_cube
   omega10 omega10_eq_sphericalOmega abs_omega10_le_div_pow_4)
open TruthMines.UnitDistanceDensity12D (omega12 omega12_eq_sphericalOmega abs_omega12_le_div_pow_5)
open TruthMines.UnitDistanceDensity14D (omega14 omega14_eq_sphericalOmega abs_omega14_le_div_pow_6)
open TruthMines.UnitDistanceDensity16D (omega16 omega16_eq_sphericalOmega abs_omega16_le_div_pow_7)
open TruthMines.UnitDistanceDensity18D (omega18 omega18_eq_sphericalOmega abs_omega18_le_div_pow_8)
open TruthMines.UnitDistanceDensity20D (omega20 omega20_eq_sphericalOmega abs_omega20_le_div_pow_9)

open TruthMines.UnitDistanceDensity4D
open TruthMines.KernelFixedPoint

noncomputable section

private theorem omega22_eq_sphericalOmega : omega22 = sphericalOmega 22 := by
  apply eq_sphericalOmega_add_two (by decide : 4 ≤ 20) omega22_zero
  intro x
  rw [sq_mul_omega22_eq_sub, omega20_eq_sphericalOmega, omega18_eq_sphericalOmega]
  norm_num

private theorem omega24_eq_sphericalOmega : omega24 = sphericalOmega 24 := by
  apply eq_sphericalOmega_add_two (by decide : 4 ≤ 22) omega24_zero
  intro x
  rw [sq_mul_omega24_eq_sub, omega22_eq_sphericalOmega, omega20_eq_sphericalOmega]
  norm_num

theorem inv_powers_sound {n dy : Nat} (hdy : 1 ≤ dy) (h40 : 40 * dy ≤ n) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    let invY : Nat := (B_EVAL * dy) / n
    let invY2 : Nat := (invY * invY) / B_EVAL
    let invY3 : Nat := (invY2 * invY) / B_EVAL
    let invY4 : Nat := (invY2 * invY2) / B_EVAL
    let invY5 : Nat := (invY4 * invY) / B_EVAL
    let invSqrtY : Nat := Nat.sqrt (((B_EVAL * B_EVAL) * dy) / n)
    40 ≤ y ∧ 16 ≤ y ∧ 4 ≤ Real.sqrt y ∧
    (invY : ℝ) ≤ (B_EVAL : ℝ) / y ∧ (B_EVAL : ℝ) / y - (invY : ℝ) ≤ 1 ∧ (invY : ℝ) ≤ (B_EVAL : ℝ) / 16 ∧
    (invY2 : ℝ) ≤ (B_EVAL : ℝ) / y ^ 2 ∧ (B_EVAL : ℝ) / y ^ 2 - (invY2 : ℝ) ≤ 2 ∧ (invY2 : ℝ) ≤ (B_EVAL : ℝ) / 256 ∧
    (invY2 : ℝ) ≤ (B_EVAL : ℝ) / 1600 ∧
    (invY3 : ℝ) ≤ (B_EVAL : ℝ) / y ^ 3 ∧ (B_EVAL : ℝ) / y ^ 3 - (invY3 : ℝ) ≤ 2 ∧
    (invY4 : ℝ) ≤ (B_EVAL : ℝ) / y ^ 4 ∧ (B_EVAL : ℝ) / y ^ 4 - (invY4 : ℝ) ≤ 2 ∧
    (invY5 : ℝ) ≤ (B_EVAL : ℝ) / y ^ 5 ∧ (B_EVAL : ℝ) / y ^ 5 - (invY5 : ℝ) ≤ 2 ∧
    (invSqrtY : ℝ) ≤ (B_EVAL : ℝ) / Real.sqrt y ∧
    (B_EVAL : ℝ) / Real.sqrt y - (invSqrtY : ℝ) ≤ 1 ∧
    (invSqrtY : ℝ) ≤ (B_EVAL : ℝ) / 4 :=
  TruthMines.Core.SphericalBesselHorner.inv_powers_sound hdy h40

theorem hankelPQ_sInt_sound {invY invY2 invY3 invY4 invY5 : Nat} {y : ℝ}
    (hy16 : 16 ≤ y)
    (hiy_hi : (invY : ℝ) ≤ (B_EVAL : ℝ) / y) (hiy_lo : (B_EVAL : ℝ) / y - (invY : ℝ) ≤ 1)
    (hiy2_hi : (invY2 : ℝ) ≤ (B_EVAL : ℝ) / y ^ 2) (hiy2_lo : (B_EVAL : ℝ) / y ^ 2 - (invY2 : ℝ) ≤ 2)
    (hiy3_hi : (invY3 : ℝ) ≤ (B_EVAL : ℝ) / y ^ 3) (hiy3_lo : (B_EVAL : ℝ) / y ^ 3 - (invY3 : ℝ) ≤ 2)
    (hiy4_hi : (invY4 : ℝ) ≤ (B_EVAL : ℝ) / y ^ 4) (hiy4_lo : (B_EVAL : ℝ) / y ^ 4 - (invY4 : ℝ) ≤ 2)
    (hiy5_hi : (invY5 : ℝ) ≤ (B_EVAL : ℝ) / y ^ 5) (hiy5_lo : (B_EVAL : ℝ) / y ^ 5 - (invY5 : ℝ) ≤ 2) :
    |(sAdd (sOfNat (B_EVAL + (15 * invY2) / 128))
           (sNeg (sOfNat ((4725 * invY4) / 32768)))).toReal -
      (B_EVAL : ℝ) * hankelP1 y| ≤ 2 ∧
    |(sAdd (sOfNat ((3 * invY) / 8 + (72765 * invY5) / 262144))
           (sNeg (sOfNat ((105 * invY3) / 1024)))).toReal -
      (B_EVAL : ℝ) * hankelQ1 y| ≤ 3 ∧
    |(sAdd (sOfNat (B_EVAL + (10395 * invY4) / 32768))
           (sNeg (sOfNat ((105 * invY2) / 128)))).toReal -
      (B_EVAL : ℝ) * hankelP2 y| ≤ 3 ∧
    |(sAdd (sOfNat ((15 * invY) / 8 + (315 * invY3) / 1024))
           (sNeg (sOfNat ((135135 * invY5) / 262144)))).toReal -
      (B_EVAL : ℝ) * hankelQ2 y| ≤ 5 ∧
    |hankelP1 y| ≤ 17 / 16 ∧ |hankelQ1 y| ≤ 1 / 32 ∧
    |hankelP2 y| ≤ 17 / 16 ∧ |hankelQ2 y| ≤ 1 / 8 :=
  TruthMines.Core.SphericalBesselHorner.hankelPQ_sInt_sound
    hy16 hiy_hi hiy_lo hiy2_hi hiy2_lo hiy3_hi hiy3_lo hiy4_hi hiy4_lo hiy5_hi hiy5_lo

theorem hankelH1_sInt_sound {p1 q1 sVal cVal : SInt} {y : ℝ}
    (hp1_err : |p1.toReal - (B_EVAL : ℝ) * hankelP1 y| ≤ 2)
    (hq1_err : |q1.toReal - (B_EVAL : ℝ) * hankelQ1 y| ≤ 3)
    (hp1_abs : |hankelP1 y| ≤ 17 / 16) (hq1_abs : |hankelQ1 y| ≤ 1 / 32)
    (hsVal_abs : |sVal.toReal| ≤ (B_EVAL : ℝ)) (hcVal_abs : |cVal.toReal| ≤ (B_EVAL : ℝ))
    (hsin_err : |sVal.toReal - (B_EVAL : ℝ) * Real.sin y| ≤ 2560)
    (hcos_err : |cVal.toReal - (B_EVAL : ℝ) * Real.cos y| ≤ 2560) :
    |(sTdivNat (sMulNat (sAdd (sMul (sAdd (sNeg p1) q1) cVal) (sMul (sAdd p1 q1) sVal))
                        HANKEL_AMP_HI) (B_HI * B_EVAL)).toReal -
      (B_EVAL : ℝ) * hankelH1 y| ≤ 3424 ∧
    |hankelH1 y| ≤ 2 :=
  TruthMines.Core.SphericalBesselHorner.hankelH1_sInt_sound
    hp1_err hq1_err hp1_abs hq1_abs hsVal_abs hcVal_abs hsin_err hcos_err

theorem hankelH2_sInt_sound {p2 q2 sVal cVal : SInt} {y : ℝ}
    (hp2_err : |p2.toReal - (B_EVAL : ℝ) * hankelP2 y| ≤ 3)
    (hq2_err : |q2.toReal - (B_EVAL : ℝ) * hankelQ2 y| ≤ 5)
    (hp2_abs : |hankelP2 y| ≤ 17 / 16) (hq2_abs : |hankelQ2 y| ≤ 1 / 8)
    (hsVal_abs : |sVal.toReal| ≤ (B_EVAL : ℝ)) (hcVal_abs : |cVal.toReal| ≤ (B_EVAL : ℝ))
    (hsin_err : |sVal.toReal - (B_EVAL : ℝ) * Real.sin y| ≤ 2560)
    (hcos_err : |cVal.toReal - (B_EVAL : ℝ) * Real.cos y| ≤ 2560) :
    |(sTdivNat (sMulNat (sAdd (sMul (sAdd (sNeg p2) (sNeg q2)) cVal) (sMul (sAdd (sNeg p2) q2) sVal))
                        HANKEL_AMP_HI) (B_HI * B_EVAL)).toReal -
      (B_EVAL : ℝ) * hankelH2 y| ≤ 3744 ∧
    |hankelH2 y| ≤ 2 :=
  TruthMines.Core.SphericalBesselHorner.hankelH2_sInt_sound
    hp2_err hq2_err hp2_abs hq2_abs hsVal_abs hcVal_abs hsin_err hcos_err

theorem hankelOut_j1_sound {h1 : SInt} {invSqrtY : Nat} {y : ℝ}
    (hy16 : 16 ≤ y) (hsq4 : 4 ≤ Real.sqrt y)
    (hh1_err : |h1.toReal - (B_EVAL : ℝ) * hankelH1 y| ≤ 3424)
    (hH1_abs : |hankelH1 y| ≤ 2)
    (hisq_hi : (invSqrtY : ℝ) ≤ (B_EVAL : ℝ) / Real.sqrt y)
    (hisq_lo : (B_EVAL : ℝ) / Real.sqrt y - (invSqrtY : ℝ) ≤ 1)
    (hisq_4 : (invSqrtY : ℝ) ≤ (B_EVAL : ℝ) / 4) :
    |(sTdivNat (sMulNat h1 invSqrtY) B_EVAL).toReal - (B_EVAL : ℝ) * besselJ 1 y| ≤ 84000 :=
  TruthMines.Core.SphericalBesselHorner.hankelOut_j1_sound
    hy16 hsq4 hh1_err hH1_abs hisq_hi hisq_lo hisq_4

theorem hankelOut_j2_sound {h2 : SInt} {invSqrtY : Nat} {y : ℝ}
    (hy16 : 16 ≤ y) (hsq4 : 4 ≤ Real.sqrt y)
    (hh2_err : |h2.toReal - (B_EVAL : ℝ) * hankelH2 y| ≤ 3744)
    (hH2_abs : |hankelH2 y| ≤ 2)
    (hisq_hi : (invSqrtY : ℝ) ≤ (B_EVAL : ℝ) / Real.sqrt y)
    (hisq_lo : (B_EVAL : ℝ) / Real.sqrt y - (invSqrtY : ℝ) ≤ 1)
    (hisq_4 : (invSqrtY : ℝ) ≤ (B_EVAL : ℝ) / 4) :
    |(sTdivNat (sMulNat h2 invSqrtY) B_EVAL).toReal - (B_EVAL : ℝ) * besselJ 2 y| ≤ 448000 :=
  TruthMines.Core.SphericalBesselHorner.hankelOut_j2_sound
    hy16 hsq4 hh2_err hH2_abs hisq_hi hisq_lo hisq_4

theorem hankelOut_om4_sound {h1 : SInt} {invY invSqrtY : Nat} {y : ℝ}
    (hy16 : 16 ≤ y) (hsq4 : 4 ≤ Real.sqrt y)
    (hh1_err : |h1.toReal - (B_EVAL : ℝ) * hankelH1 y| ≤ 3424)
    (hH1_abs : |hankelH1 y| ≤ 2)
    (hiy_hi : (invY : ℝ) ≤ (B_EVAL : ℝ) / y) (hiy_lo : (B_EVAL : ℝ) / y - (invY : ℝ) ≤ 1)
    (hiy_16 : (invY : ℝ) ≤ (B_EVAL : ℝ) / 16)
    (hisq_hi : (invSqrtY : ℝ) ≤ (B_EVAL : ℝ) / Real.sqrt y)
    (hisq_lo : (B_EVAL : ℝ) / Real.sqrt y - (invSqrtY : ℝ) ≤ 1)
    (hisq_4 : (invSqrtY : ℝ) ≤ (B_EVAL : ℝ) / 4) :
    |(sTdivNat (sMulNat h1 (2 * (invY * invSqrtY))) (B_EVAL * B_EVAL)).toReal -
      (B_EVAL : ℝ) * omega4 y| ≤ 5440 :=
  TruthMines.Core.SphericalBesselHorner.hankelOut_om4_sound
    hy16 hsq4 hh1_err hH1_abs hiy_hi hiy_lo hiy_16 hisq_hi hisq_lo hisq_4

theorem hankelOut_om6_sound {h2 : SInt} {invY2 invSqrtY : Nat} {y : ℝ}
    (hy16 : 16 ≤ y) (hsq4 : 4 ≤ Real.sqrt y)
    (hh2_err : |h2.toReal - (B_EVAL : ℝ) * hankelH2 y| ≤ 3744)
    (hH2_abs : |hankelH2 y| ≤ 2)
    (hiy2_hi : (invY2 : ℝ) ≤ (B_EVAL : ℝ) / y ^ 2) (hiy2_lo : (B_EVAL : ℝ) / y ^ 2 - (invY2 : ℝ) ≤ 2)
    (hiy2_256 : (invY2 : ℝ) ≤ (B_EVAL : ℝ) / 256)
    (hisq_hi : (invSqrtY : ℝ) ≤ (B_EVAL : ℝ) / Real.sqrt y)
    (hisq_lo : (B_EVAL : ℝ) / Real.sqrt y - (invSqrtY : ℝ) ≤ 1)
    (hisq_4 : (invSqrtY : ℝ) ≤ (B_EVAL : ℝ) / 4) :
    |(sTdivNat (sMulNat h2 (8 * (invY2 * invSqrtY))) (B_EVAL * B_EVAL)).toReal -
      (B_EVAL : ℝ) * omega6 y| ≤ 2000 := by
  rw [omega6_eq_sphericalOmega]
  exact TruthMines.Core.SphericalBesselHorner.hankelOut_om6_sound
    hy16 hsq4 hh2_err hH2_abs hiy2_hi hiy2_lo hiy2_256 hisq_hi hisq_lo hisq_4

private theorem b_eval_eq_core : B_EVAL = TruthMines.Core.SphericalBesselChecker.B_EVAL := rfl

theorem hankelOut_om8_sound {om6 om4 : SInt} {invY2 : Nat} {y : ℝ}
    (hy40 : 40 ≤ y) (hsq4 : 4 ≤ Real.sqrt y)
    (hom6_err : |om6.toReal - (B_EVAL : ℝ) * omega6 y| ≤ 2000)
    (hom4_err : |om4.toReal - (B_EVAL : ℝ) * omega4 y| ≤ 5440)
    (hiy2_hi : (invY2 : ℝ) ≤ (B_EVAL : ℝ) / y ^ 2)
    (hiy2_lo : (B_EVAL : ℝ) / y ^ 2 - (invY2 : ℝ) ≤ 2)
    (hiy2_1600 : (invY2 : ℝ) ≤ (B_EVAL : ℝ) / 1600) :
    |(sTdivNat (sMulNat (sAdd om6 (sNeg om4)) (24 * invY2)) B_EVAL).toReal -
      (B_EVAL : ℝ) * omega8 y| ≤ 120 := by
  have hy_pos : 0 < y := lt_of_lt_of_le (by norm_num) hy40
  have hy4_le : 4 ≤ y := by linarith
  have hy16 : 16 ≤ y := by linarith
  have hy2 : (256 : ℝ) ≤ y ^ 2 := by nlinarith
  have hy_sq_64 : (64 : ℝ) ≤ y * Real.sqrt y := by nlinarith
  have hy2_sq_1024 : (1024 : ℝ) ≤ y ^ 2 * Real.sqrt y := by nlinarith
  have hom6_decay : |omega6 y| ≤ 8 / 1024 :=
    (abs_omega6_le_8_div_sq_sqrt hy4_le).trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hy2_sq_1024)
  have hom4_decay : |omega4 y| ≤ 2 / 64 :=
    (abs_omega4_le_two_div_x_sqrt hy4_le).trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hy_sq_64)
  have hdiff : |(B_EVAL : ℝ) * (sphericalOmega 6 y - sphericalOmega 4 y)| ≤ (B_EVAL : ℝ) / 16 := by
    rw [← omega6_eq_sphericalOmega, ← omega4_eq_sphericalOmega, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg B_EVAL)]
    have : |omega6 y - omega4 y| ≤ 1 / 16 := by linarith [abs_sub (omega6 y) (omega4 y)]
    unfold B_EVAL; linarith
  rw [omega6_eq_sphericalOmega] at hom6_err
  rw [omega4_eq_sphericalOmega] at hom4_err
  rw [omega8_eq_sphericalOmega]
  have hstep := TruthMines.Core.SphericalBesselHorner.sphericalOmegaStep_sound
    (d := 6) (yMinSq := 1600) (by omega) hy_pos (by norm_num)
    hom6_err hom4_err hiy2_hi hiy2_lo hiy2_1600 hdiff
  simpa only [← b_eval_eq_core, show 6 * (6 - 2) = 24 by rfl, show 6 + 2 = 8 by rfl] using
    hstep.trans (by unfold B_EVAL TruthMines.Core.SphericalBesselChecker.B_EVAL; norm_num)

theorem hankelOut_om10_sound {om8 om6 : SInt} {invY2 : Nat} {y : ℝ}
    (hy40 : 40 ≤ y) (hsq4 : 4 ≤ Real.sqrt y)
    (hom8_err : |om8.toReal - (B_EVAL : ℝ) * omega8 y| ≤ 120)
    (hom6_err : |om6.toReal - (B_EVAL : ℝ) * omega6 y| ≤ 2000)
    (hiy2_hi : (invY2 : ℝ) ≤ (B_EVAL : ℝ) / y ^ 2)
    (hiy2_lo : (B_EVAL : ℝ) / y ^ 2 - (invY2 : ℝ) ≤ 2)
    (hiy2_1600 : (invY2 : ℝ) ≤ (B_EVAL : ℝ) / 1600) :
    |(sTdivNat (sMulNat (sAdd om8 (sNeg om6)) (48 * invY2)) B_EVAL).toReal -
      (B_EVAL : ℝ) * omega10 y| ≤ 70 := by
  have hy_pos : 0 < y := lt_of_lt_of_le (by norm_num) hy40
  have hy4_le : 4 ≤ y := by linarith
  have hy16 : 16 ≤ y := by linarith
  have hy2 : (256 : ℝ) ≤ y ^ 2 := by nlinarith
  have hy3 : (4096 : ℝ) ≤ y ^ 3 := by
    calc (4096 : ℝ) = 16 ^ 3 := by norm_num
      _ ≤ y ^ 3 := pow_le_pow_left₀ (by norm_num) hy16 3
  have hy2_sq_1024 : (1024 : ℝ) ≤ y ^ 2 * Real.sqrt y := by nlinarith
  have hom8_decay : |omega8 y| ≤ 24 / 4096 :=
    (abs_omega8_le_24_div_cube hy4_le).trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hy3)
  have hom6_decay : |omega6 y| ≤ 8 / 1024 :=
    (abs_omega6_le_8_div_sq_sqrt hy4_le).trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hy2_sq_1024)
  have hdiff : |(B_EVAL : ℝ) * (sphericalOmega 8 y - sphericalOmega 6 y)| ≤ (B_EVAL : ℝ) / 64 := by
    rw [← omega8_eq_sphericalOmega, ← omega6_eq_sphericalOmega, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg B_EVAL)]
    have : |omega8 y - omega6 y| ≤ 1 / 64 := by linarith [abs_sub (omega8 y) (omega6 y)]
    unfold B_EVAL; linarith
  rw [omega8_eq_sphericalOmega] at hom8_err
  rw [omega6_eq_sphericalOmega] at hom6_err
  rw [omega10_eq_sphericalOmega]
  have hstep := TruthMines.Core.SphericalBesselHorner.sphericalOmegaStep_sound
    (d := 8) (yMinSq := 1600) (by omega) hy_pos (by norm_num)
    hom8_err hom6_err hiy2_hi hiy2_lo hiy2_1600 hdiff
  simpa only [← b_eval_eq_core, show 8 * (8 - 2) = 48 by rfl, show 8 + 2 = 10 by rfl] using
    hstep.trans (by unfold B_EVAL TruthMines.Core.SphericalBesselChecker.B_EVAL; norm_num)

theorem hankelOut_om12_sound {om10 om8 : SInt} {invY2 : Nat} {y : ℝ}
    (hy40 : 40 ≤ y)
    (hom10_err : |om10.toReal - (B_EVAL : ℝ) * omega10 y| ≤ 70)
    (hom8_err : |om8.toReal - (B_EVAL : ℝ) * omega8 y| ≤ 120)
    (hiy2_hi : (invY2 : ℝ) ≤ (B_EVAL : ℝ) / y ^ 2)
    (hiy2_lo : (B_EVAL : ℝ) / y ^ 2 - (invY2 : ℝ) ≤ 2)
    (hiy2_1600 : (invY2 : ℝ) ≤ (B_EVAL : ℝ) / 1600) :
    |(sTdivNat (sMulNat (sAdd om10 (sNeg om8)) (80 * invY2)) B_EVAL).toReal -
      (B_EVAL : ℝ) * omega12 y| ≤ 16 := by
  have hy_pos : 0 < y := lt_of_lt_of_le (by norm_num) hy40
  have hy4_le : 4 ≤ y := by linarith
  have hyp1 : (2560000 : ℝ) ≤ y ^ 4 := by
    calc (2560000 : ℝ) = 40 ^ 4 := by norm_num
      _ ≤ y ^ 4 := pow_le_pow_left₀ (by norm_num) hy40 4
  have hyp2 : (64000 : ℝ) ≤ y ^ 3 := by
    calc (64000 : ℝ) = 40 ^ 3 := by norm_num
      _ ≤ y ^ 3 := pow_le_pow_left₀ (by norm_num) hy40 3
  have hom10_decay : |omega10 y| ≤ 384 / 2560000 :=
    (abs_omega10_le_div_pow_4 hy4_le).trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hyp1)
  have hom8_decay : |omega8 y| ≤ 24 / 64000 :=
    (abs_omega8_le_24_div_cube hy4_le).trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hyp2)
  have hdiff : |(B_EVAL : ℝ) * (sphericalOmega 10 y - sphericalOmega 8 y)| ≤ (B_EVAL : ℝ) / 1000 := by
    rw [← omega10_eq_sphericalOmega, ← omega8_eq_sphericalOmega, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg B_EVAL)]
    have : |omega10 y - omega8 y| ≤ 1 / 1000 := by linarith [abs_sub (omega10 y) (omega8 y)]
    unfold B_EVAL; linarith
  rw [omega10_eq_sphericalOmega] at hom10_err
  rw [omega8_eq_sphericalOmega] at hom8_err
  rw [omega12_eq_sphericalOmega]
  have hstep := TruthMines.Core.SphericalBesselHorner.sphericalOmegaStep_sound
    (d := 10) (yMinSq := 1600) (by omega) hy_pos (by norm_num)
    hom10_err hom8_err hiy2_hi hiy2_lo hiy2_1600 hdiff
  simpa only [← b_eval_eq_core, show 10 * (10 - 2) = 80 by rfl, show 10 + 2 = 12 by rfl] using
    hstep.trans (by unfold B_EVAL TruthMines.Core.SphericalBesselChecker.B_EVAL; norm_num)

theorem hankelOut_om14_sound {om12 om10 : SInt} {invY2 : Nat} {y : ℝ}
    (hy40 : 40 ≤ y)
    (hom12_err : |om12.toReal - (B_EVAL : ℝ) * omega12 y| ≤ 16)
    (hom10_err : |om10.toReal - (B_EVAL : ℝ) * omega10 y| ≤ 70)
    (hiy2_hi : (invY2 : ℝ) ≤ (B_EVAL : ℝ) / y ^ 2)
    (hiy2_lo : (B_EVAL : ℝ) / y ^ 2 - (invY2 : ℝ) ≤ 2)
    (hiy2_1600 : (invY2 : ℝ) ≤ (B_EVAL : ℝ) / 1600) :
    |(sTdivNat (sMulNat (sAdd om12 (sNeg om10)) (120 * invY2)) B_EVAL).toReal -
      (B_EVAL : ℝ) * omega14 y| ≤ 12 := by
  have hy_pos : 0 < y := lt_of_lt_of_le (by norm_num) hy40
  have hy4_le : 4 ≤ y := by linarith
  have hyp1 : (102400000 : ℝ) ≤ y ^ 5 := by
    calc (102400000 : ℝ) = 40 ^ 5 := by norm_num
      _ ≤ y ^ 5 := pow_le_pow_left₀ (by norm_num) hy40 5
  have hyp2 : (2560000 : ℝ) ≤ y ^ 4 := by
    calc (2560000 : ℝ) = 40 ^ 4 := by norm_num
      _ ≤ y ^ 4 := pow_le_pow_left₀ (by norm_num) hy40 4
  have hom12_decay : |omega12 y| ≤ 3840 / 102400000 :=
    (abs_omega12_le_div_pow_5 hy4_le).trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hyp1)
  have hom10_decay : |omega10 y| ≤ 384 / 2560000 :=
    (abs_omega10_le_div_pow_4 hy4_le).trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hyp2)
  have hdiff : |(B_EVAL : ℝ) * (sphericalOmega 12 y - sphericalOmega 10 y)| ≤ (B_EVAL : ℝ) / 1000 := by
    rw [← omega12_eq_sphericalOmega, ← omega10_eq_sphericalOmega, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg B_EVAL)]
    have : |omega12 y - omega10 y| ≤ 1 / 1000 := by linarith [abs_sub (omega12 y) (omega10 y)]
    unfold B_EVAL; linarith
  rw [omega12_eq_sphericalOmega] at hom12_err
  rw [omega10_eq_sphericalOmega] at hom10_err
  rw [omega14_eq_sphericalOmega]
  have hstep := TruthMines.Core.SphericalBesselHorner.sphericalOmegaStep_sound
    (d := 12) (yMinSq := 1600) (by omega) hy_pos (by norm_num)
    hom12_err hom10_err hiy2_hi hiy2_lo hiy2_1600 hdiff
  simpa only [← b_eval_eq_core, show 12 * (12 - 2) = 120 by rfl, show 12 + 2 = 14 by rfl] using
    hstep.trans (by unfold B_EVAL TruthMines.Core.SphericalBesselChecker.B_EVAL; norm_num)

theorem hankelOut_om16_sound {om14 om12 : SInt} {invY2 : Nat} {y : ℝ}
    (hy40 : 40 ≤ y)
    (hom14_err : |om14.toReal - (B_EVAL : ℝ) * omega14 y| ≤ 12)
    (hom12_err : |om12.toReal - (B_EVAL : ℝ) * omega12 y| ≤ 16)
    (hiy2_hi : (invY2 : ℝ) ≤ (B_EVAL : ℝ) / y ^ 2)
    (hiy2_lo : (B_EVAL : ℝ) / y ^ 2 - (invY2 : ℝ) ≤ 2)
    (hiy2_1600 : (invY2 : ℝ) ≤ (B_EVAL : ℝ) / 1600) :
    |(sTdivNat (sMulNat (sAdd om14 (sNeg om12)) (168 * invY2)) B_EVAL).toReal -
      (B_EVAL : ℝ) * omega16 y| ≤ 8 := by
  have hy_pos : 0 < y := lt_of_lt_of_le (by norm_num) hy40
  have hy4_le : 4 ≤ y := by linarith
  have hyp1 : (4096000000 : ℝ) ≤ y ^ 6 := by
    calc (4096000000 : ℝ) = 40 ^ 6 := by norm_num
      _ ≤ y ^ 6 := pow_le_pow_left₀ (by norm_num) hy40 6
  have hyp2 : (102400000 : ℝ) ≤ y ^ 5 := by
    calc (102400000 : ℝ) = 40 ^ 5 := by norm_num
      _ ≤ y ^ 5 := pow_le_pow_left₀ (by norm_num) hy40 5
  have hom14_decay : |omega14 y| ≤ 46080 / 4096000000 :=
    (abs_omega14_le_div_pow_6 hy4_le).trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hyp1)
  have hom12_decay : |omega12 y| ≤ 3840 / 102400000 :=
    (abs_omega12_le_div_pow_5 hy4_le).trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hyp2)
  have hdiff : |(B_EVAL : ℝ) * (sphericalOmega 14 y - sphericalOmega 12 y)| ≤ (B_EVAL : ℝ) / 1000 := by
    rw [← omega14_eq_sphericalOmega, ← omega12_eq_sphericalOmega, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg B_EVAL)]
    have : |omega14 y - omega12 y| ≤ 1 / 1000 := by linarith [abs_sub (omega14 y) (omega12 y)]
    unfold B_EVAL; linarith
  rw [omega14_eq_sphericalOmega] at hom14_err
  rw [omega12_eq_sphericalOmega] at hom12_err
  rw [omega16_eq_sphericalOmega]
  have hstep := TruthMines.Core.SphericalBesselHorner.sphericalOmegaStep_sound
    (d := 14) (yMinSq := 1600) (by omega) hy_pos (by norm_num)
    hom14_err hom12_err hiy2_hi hiy2_lo hiy2_1600 hdiff
  simpa only [← b_eval_eq_core, show 14 * (14 - 2) = 168 by rfl, show 14 + 2 = 16 by rfl] using
    hstep.trans (by unfold B_EVAL TruthMines.Core.SphericalBesselChecker.B_EVAL; norm_num)

theorem hankelOut_om18_sound {om16 om14 : SInt} {invY2 : Nat} {y : ℝ}
    (hy40 : 40 ≤ y)
    (hom16_err : |om16.toReal - (B_EVAL : ℝ) * omega16 y| ≤ 8)
    (hom14_err : |om14.toReal - (B_EVAL : ℝ) * omega14 y| ≤ 12)
    (hiy2_hi : (invY2 : ℝ) ≤ (B_EVAL : ℝ) / y ^ 2)
    (hiy2_lo : (B_EVAL : ℝ) / y ^ 2 - (invY2 : ℝ) ≤ 2)
    (hiy2_1600 : (invY2 : ℝ) ≤ (B_EVAL : ℝ) / 1600) :
    |(sTdivNat (sMulNat (sAdd om16 (sNeg om14)) (224 * invY2)) B_EVAL).toReal -
      (B_EVAL : ℝ) * omega18 y| ≤ 8 := by
  have hy_pos : 0 < y := lt_of_lt_of_le (by norm_num) hy40
  have hy4_le : 4 ≤ y := by linarith
  have hyp1 : (163840000000 : ℝ) ≤ y ^ 7 := by
    calc (163840000000 : ℝ) = 40 ^ 7 := by norm_num
      _ ≤ y ^ 7 := pow_le_pow_left₀ (by norm_num) hy40 7
  have hyp2 : (4096000000 : ℝ) ≤ y ^ 6 := by
    calc (4096000000 : ℝ) = 40 ^ 6 := by norm_num
      _ ≤ y ^ 6 := pow_le_pow_left₀ (by norm_num) hy40 6
  have hom16_decay : |omega16 y| ≤ 645120 / 163840000000 :=
    (abs_omega16_le_div_pow_7 hy4_le).trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hyp1)
  have hom14_decay : |omega14 y| ≤ 46080 / 4096000000 :=
    (abs_omega14_le_div_pow_6 hy4_le).trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hyp2)
  have hdiff : |(B_EVAL : ℝ) * (sphericalOmega 16 y - sphericalOmega 14 y)| ≤ (B_EVAL : ℝ) / 1000 := by
    rw [← omega16_eq_sphericalOmega, ← omega14_eq_sphericalOmega, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg B_EVAL)]
    have : |omega16 y - omega14 y| ≤ 1 / 1000 := by linarith [abs_sub (omega16 y) (omega14 y)]
    unfold B_EVAL; linarith
  rw [omega16_eq_sphericalOmega] at hom16_err
  rw [omega14_eq_sphericalOmega] at hom14_err
  rw [omega18_eq_sphericalOmega]
  have hstep := TruthMines.Core.SphericalBesselHorner.sphericalOmegaStep_sound
    (d := 16) (yMinSq := 1600) (by omega) hy_pos (by norm_num)
    hom16_err hom14_err hiy2_hi hiy2_lo hiy2_1600 hdiff
  simpa only [← b_eval_eq_core, show 16 * (16 - 2) = 224 by rfl, show 16 + 2 = 18 by rfl] using
    hstep.trans (by unfold B_EVAL TruthMines.Core.SphericalBesselChecker.B_EVAL; norm_num)

theorem hankelOut_om20_sound {om18 om16 : SInt} {invY2 : Nat} {y : ℝ}
    (hy40 : 40 ≤ y)
    (hom18_err : |om18.toReal - (B_EVAL : ℝ) * omega18 y| ≤ 8)
    (hom16_err : |om16.toReal - (B_EVAL : ℝ) * omega16 y| ≤ 8)
    (hiy2_hi : (invY2 : ℝ) ≤ (B_EVAL : ℝ) / y ^ 2)
    (hiy2_lo : (B_EVAL : ℝ) / y ^ 2 - (invY2 : ℝ) ≤ 2)
    (hiy2_1600 : (invY2 : ℝ) ≤ (B_EVAL : ℝ) / 1600) :
    |(sTdivNat (sMulNat (sAdd om18 (sNeg om16)) (288 * invY2)) B_EVAL).toReal -
      (B_EVAL : ℝ) * omega20 y| ≤ 8 := by
  have hy_pos : 0 < y := lt_of_lt_of_le (by norm_num) hy40
  have hy4_le : 4 ≤ y := by linarith
  have hyp1 : (6553600000000 : ℝ) ≤ y ^ 8 := by
    calc (6553600000000 : ℝ) = 40 ^ 8 := by norm_num
      _ ≤ y ^ 8 := pow_le_pow_left₀ (by norm_num) hy40 8
  have hyp2 : (163840000000 : ℝ) ≤ y ^ 7 := by
    calc (163840000000 : ℝ) = 40 ^ 7 := by norm_num
      _ ≤ y ^ 7 := pow_le_pow_left₀ (by norm_num) hy40 7
  have hom18_decay : |omega18 y| ≤ 10321920 / 6553600000000 :=
    (abs_omega18_le_div_pow_8 hy4_le).trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hyp1)
  have hom16_decay : |omega16 y| ≤ 645120 / 163840000000 :=
    (abs_omega16_le_div_pow_7 hy4_le).trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hyp2)
  have hdiff : |(B_EVAL : ℝ) * (sphericalOmega 18 y - sphericalOmega 16 y)| ≤ (B_EVAL : ℝ) / 1000 := by
    rw [← omega18_eq_sphericalOmega, ← omega16_eq_sphericalOmega, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg B_EVAL)]
    have : |omega18 y - omega16 y| ≤ 1 / 1000 := by linarith [abs_sub (omega18 y) (omega16 y)]
    unfold B_EVAL; linarith
  rw [omega18_eq_sphericalOmega] at hom18_err
  rw [omega16_eq_sphericalOmega] at hom16_err
  rw [omega20_eq_sphericalOmega]
  have hstep := TruthMines.Core.SphericalBesselHorner.sphericalOmegaStep_sound
    (d := 18) (yMinSq := 1600) (by omega) hy_pos (by norm_num)
    hom18_err hom16_err hiy2_hi hiy2_lo hiy2_1600 hdiff
  simpa only [← b_eval_eq_core, show 18 * (18 - 2) = 288 by rfl, show 18 + 2 = 20 by rfl] using
    hstep.trans (by unfold B_EVAL TruthMines.Core.SphericalBesselChecker.B_EVAL; norm_num)

theorem hankelOut_om22_sound {om20 om18 : SInt} {invY2 : Nat} {y : ℝ}
    (hy40 : 40 ≤ y)
    (hom20_err : |om20.toReal - (B_EVAL : ℝ) * omega20 y| ≤ 8)
    (hom18_err : |om18.toReal - (B_EVAL : ℝ) * omega18 y| ≤ 8)
    (hiy2_hi : (invY2 : ℝ) ≤ (B_EVAL : ℝ) / y ^ 2)
    (hiy2_lo : (B_EVAL : ℝ) / y ^ 2 - (invY2 : ℝ) ≤ 2)
    (hiy2_1600 : (invY2 : ℝ) ≤ (B_EVAL : ℝ) / 1600) :
    |(sTdivNat (sMulNat (sAdd om20 (sNeg om18)) (360 * invY2)) B_EVAL).toReal -
      (B_EVAL : ℝ) * omega22 y| ≤ 8 := by
  have hy_pos : 0 < y := lt_of_lt_of_le (by norm_num) hy40
  have hy4_le : 4 ≤ y := by linarith
  have hyp1 : (262144000000000 : ℝ) ≤ y ^ 9 := by
    calc (262144000000000 : ℝ) = 40 ^ 9 := by norm_num
      _ ≤ y ^ 9 := pow_le_pow_left₀ (by norm_num) hy40 9
  have hyp2 : (6553600000000 : ℝ) ≤ y ^ 8 := by
    calc (6553600000000 : ℝ) = 40 ^ 8 := by norm_num
      _ ≤ y ^ 8 := pow_le_pow_left₀ (by norm_num) hy40 8
  have hom20_decay : |omega20 y| ≤ 185794560 / 262144000000000 :=
    (abs_omega20_le_div_pow_9 hy4_le).trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hyp1)
  have hom18_decay : |omega18 y| ≤ 10321920 / 6553600000000 :=
    (abs_omega18_le_div_pow_8 hy4_le).trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hyp2)
  have hdiff : |(B_EVAL : ℝ) * (sphericalOmega 20 y - sphericalOmega 18 y)| ≤ (B_EVAL : ℝ) / 1000 := by
    rw [← omega20_eq_sphericalOmega, ← omega18_eq_sphericalOmega, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg B_EVAL)]
    have : |omega20 y - omega18 y| ≤ 1 / 1000 := by linarith [abs_sub (omega20 y) (omega18 y)]
    unfold B_EVAL; linarith
  rw [omega20_eq_sphericalOmega] at hom20_err
  rw [omega18_eq_sphericalOmega] at hom18_err
  rw [omega22_eq_sphericalOmega]
  have hstep := TruthMines.Core.SphericalBesselHorner.sphericalOmegaStep_sound
    (d := 20) (yMinSq := 1600) (by omega) hy_pos (by norm_num)
    hom20_err hom18_err hiy2_hi hiy2_lo hiy2_1600 hdiff
  simpa only [← b_eval_eq_core, show 20 * (20 - 2) = 360 by rfl, show 20 + 2 = 22 by rfl] using
    hstep.trans (by unfold B_EVAL TruthMines.Core.SphericalBesselChecker.B_EVAL; norm_num)

theorem hankelOut_om24_sound {om22 om20 : SInt} {invY2 : Nat} {y : ℝ}
    (hy40 : 40 ≤ y)
    (hom22_err : |om22.toReal - (B_EVAL : ℝ) * omega22 y| ≤ 8)
    (hom20_err : |om20.toReal - (B_EVAL : ℝ) * omega20 y| ≤ 8)
    (hiy2_hi : (invY2 : ℝ) ≤ (B_EVAL : ℝ) / y ^ 2)
    (hiy2_lo : (B_EVAL : ℝ) / y ^ 2 - (invY2 : ℝ) ≤ 2)
    (hiy2_1600 : (invY2 : ℝ) ≤ (B_EVAL : ℝ) / 1600) :
    |(sTdivNat (sMulNat (sAdd om22 (sNeg om20)) (440 * invY2)) B_EVAL).toReal -
      (B_EVAL : ℝ) * omega24 y| ≤ 8 := by
  have hy_pos : 0 < y := lt_of_lt_of_le (by norm_num) hy40
  have hy4_le : 4 ≤ y := by linarith
  have hyp1 : (10485760000000000 : ℝ) ≤ y ^ 10 := by
    calc (10485760000000000 : ℝ) = 40 ^ 10 := by norm_num
      _ ≤ y ^ 10 := pow_le_pow_left₀ (by norm_num) hy40 10
  have hyp2 : (262144000000000 : ℝ) ≤ y ^ 9 := by
    calc (262144000000000 : ℝ) = 40 ^ 9 := by norm_num
      _ ≤ y ^ 9 := pow_le_pow_left₀ (by norm_num) hy40 9
  have hom22_decay : |omega22 y| ≤ 3715891200 / 10485760000000000 :=
    (abs_omega22_le_div_pow_10 hy4_le).trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hyp1)
  have hom20_decay : |omega20 y| ≤ 185794560 / 262144000000000 :=
    (abs_omega20_le_div_pow_9 hy4_le).trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hyp2)
  have hdiff : |(B_EVAL : ℝ) * (sphericalOmega 22 y - sphericalOmega 20 y)| ≤ (B_EVAL : ℝ) / 1000 := by
    rw [← omega22_eq_sphericalOmega, ← omega20_eq_sphericalOmega, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg B_EVAL)]
    have : |omega22 y - omega20 y| ≤ 1 / 1000 := by linarith [abs_sub (omega22 y) (omega20 y)]
    unfold B_EVAL; linarith
  rw [omega22_eq_sphericalOmega] at hom22_err
  rw [omega20_eq_sphericalOmega] at hom20_err
  rw [omega24_eq_sphericalOmega]
  have hstep := TruthMines.Core.SphericalBesselHorner.sphericalOmegaStep_sound
    (d := 22) (yMinSq := 1600) (by omega) hy_pos (by norm_num)
    hom22_err hom20_err hiy2_hi hiy2_lo hiy2_1600 hdiff
  simpa only [← b_eval_eq_core, show 22 * (22 - 2) = 440 by rfl, show 22 + 2 = 24 by rfl] using
    hstep.trans (by unfold B_EVAL TruthMines.Core.SphericalBesselChecker.B_EVAL; norm_num)

end

end TruthMines.UnitDistanceDensity24D
