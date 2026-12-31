module

public import TruthMines.Core.Verification.BesselIntervalSoundness
public import TruthMines.Core.Geometry.SphericalRotationalAverage

/-!
# Fixed-point soundness of the spherical Bessel recurrence

The error propagation is independent of the positive natural scale.
The three existing checker families keep their original integer
arithmetic, scales, and error envelopes.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Verification.BesselRecurrenceSoundness

open TruthMines.Core.Verification.KernelFixedPoint
open TruthMines.Core.Verification.BesselIntervalSoundness (bilinear_err)
open TruthMines.Core.Geometry.SphericalRotationalAverage

noncomputable section

/-- One actual two-step spherical Bessel recurrence at an arbitrary
positive integer fixed-point scale. -/
theorem sphericalOmegaStep_sound_scale {scale d invY2 : Nat} {y yMinSq ePrev eCurr diffUb : ℝ}
    (hscale : 1 ≤ scale) (hd : 4 ≤ d) (hy_pos : 0 < y) (_hyMinSq_pos : 0 < yMinSq)
    {omPrev omCurr : SInt}
    (homCurr_err : |omCurr.toReal - (scale : ℝ) * sphericalOmega d y| ≤ eCurr)
    (homPrev_err : |omPrev.toReal - (scale : ℝ) * sphericalOmega (d - 2) y| ≤ ePrev)
    (hiy2_hi : (invY2 : ℝ) ≤ (scale : ℝ) / y ^ 2)
    (hiy2_lo : (scale : ℝ) / y ^ 2 - (invY2 : ℝ) ≤ 2)
    (hiy2_ub : (invY2 : ℝ) ≤ (scale : ℝ) / yMinSq)
    (hdiff_ub : |(scale : ℝ) * (sphericalOmega d y - sphericalOmega (d - 2) y)| ≤ diffUb) :
    |(sTdivNat (sMulNat (sAdd omCurr (sNeg omPrev)) (d * (d - 2) * invY2)) scale).toReal -
      (scale : ℝ) * sphericalOmega (d + 2) y| ≤
      1 + ((d * (d - 2) : Nat) : ℝ) *
        ((eCurr + ePrev) * ((scale : ℝ) / yMinSq) + 2 * diffUb + 2 * (eCurr + ePrev)) /
          (scale : ℝ) := by
  have hBLO_nat : 1 ≤ scale := hscale
  have hBLO_pos : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast (show 0 < scale by omega)
  have ht := abs_sTdivNat_sub_div_le (sMulNat (sAdd omCurr (sNeg omPrev)) (d * (d - 2) * invY2)) hBLO_nat
  rw [sMulNat_toReal, sAdd_toReal, sNeg_toReal] at ht
  simp only [Nat.cast_mul] at ht
  have hdiff_err :
      |(omCurr.toReal + -omPrev.toReal) -
        (scale : ℝ) * (sphericalOmega d y - sphericalOmega (d - 2) y)| ≤ eCurr + ePrev := by
    have h : (omCurr.toReal + -omPrev.toReal) -
          (scale : ℝ) * (sphericalOmega d y - sphericalOmega (d - 2) y) =
        (omCurr.toReal - (scale : ℝ) * sphericalOmega d y) -
          (omPrev.toReal - (scale : ℝ) * sphericalOmega (d - 2) y) := by ring
    rw [h]
    linarith [abs_sub (omCurr.toReal - (scale : ℝ) * sphericalOmega d y)
      (omPrev.toReal - (scale : ℝ) * sphericalOmega (d - 2) y)]
  have hiy2_err : |(invY2 : ℝ) - (scale : ℝ) / y ^ 2| ≤ 2 := by
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hiy2_abs : |(invY2 : ℝ)| ≤ (scale : ℝ) / yMinSq := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hiy2_ub
  have hbi := bilinear_err hdiff_err hiy2_err hiy2_abs hdiff_ub
  have hom_id : sphericalOmega (d + 2) y =
      ((d * (d - 2) : Nat) : ℝ) * (sphericalOmega d y - sphericalOmega (d - 2) y) / y ^ 2 := by
    rw [eq_div_iff (sq_pos_of_pos hy_pos).ne', mul_comm, sq_mul_sphericalOmega_add_two hd y]
    push_cast; ring
  have hq :
      |((omCurr.toReal + -omPrev.toReal) * (((d * (d - 2) : Nat) : ℝ) * (invY2 : ℝ))) /
          (scale : ℝ) - (scale : ℝ) * sphericalOmega (d + 2) y| ≤
      ((d * (d - 2) : Nat) : ℝ) *
        ((eCurr + ePrev) * ((scale : ℝ) / yMinSq) + 2 * diffUb + 2 * (eCurr + ePrev)) /
          (scale : ℝ) := by
    rw [hom_id]
    have hrew :
        ((omCurr.toReal + -omPrev.toReal) * (((d * (d - 2) : Nat) : ℝ) * (invY2 : ℝ))) /
            (scale : ℝ) -
          (scale : ℝ) * (((d * (d - 2) : Nat) : ℝ) *
            (sphericalOmega d y - sphericalOmega (d - 2) y) / y ^ 2) =
        ((d * (d - 2) : Nat) : ℝ) *
          ((omCurr.toReal + -omPrev.toReal) * (invY2 : ℝ) -
            ((scale : ℝ) * (sphericalOmega d y - sphericalOmega (d - 2) y)) *
              ((scale : ℝ) / y ^ 2)) / (scale : ℝ) := by
      field_simp [hBLO_pos.ne', hy_pos.ne']
    rw [hrew, abs_div, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg (d * (d - 2))), abs_of_pos hBLO_pos]
    have hbi' :
        |(omCurr.toReal + -omPrev.toReal) * (invY2 : ℝ) -
          ((scale : ℝ) * (sphericalOmega d y - sphericalOmega (d - 2) y)) *
            ((scale : ℝ) / y ^ 2)| ≤
          (eCurr + ePrev) * ((scale : ℝ) / yMinSq) + 2 * diffUb + 2 * (eCurr + ePrev) := by
      have he_nn : 0 ≤ eCurr + ePrev := (abs_nonneg _).trans hdiff_err
      linarith [hbi]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hbi' (Nat.cast_nonneg _)) hBLO_pos.le
  push_cast at ht hq ⊢
  exact (abs_sub_le _ _ _).trans (add_le_add ht hq)

end

end TruthMines.Core.Verification.BesselRecurrenceSoundness
