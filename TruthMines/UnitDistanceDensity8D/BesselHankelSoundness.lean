import TruthMines.Core.Verification.BesselIntervalSoundness
import TruthMines.UnitDistanceDensity8D.SphericalProfiles
import TruthMines.UnitDistanceDensity8D.IntervalChecker
import TruthMines.UnitDistanceDensity11D.TrigHornerSoundness

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity8D

open TruthMines.UnitDistanceDensity4D
open TruthMines.UnitDistanceDensity11D

open TruthMines.Core.BesselIntervalSoundness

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

end

end TruthMines.UnitDistanceDensity8D
