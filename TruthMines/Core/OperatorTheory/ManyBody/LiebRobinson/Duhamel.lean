module

public import TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.ContinuousPropagator

/-!
# Norm estimates for forced commutator evolution

Conjugation by the actual nonautonomous unitary propagator removes the
Hermitian homogeneous part of a matrix commutator differential equation.
-/

@[expose] public section

open Set MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator

namespace TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ} {a b : ℝ}

theorem norm_commutator_le (A B : SpinOp d) :
    ‖⁅A, B⁆‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  calc
    ‖⁅A, B⁆‖ ≤ ‖A * B‖ + ‖B * A‖ := norm_sub_le _ _
    _ ≤ ‖A‖ * ‖B‖ + ‖B‖ * ‖A‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = 2 * ‖A‖ * ‖B‖ := by ring

theorem norm_unitary_conjugate {U : SpinOp d}
    (hU : U ∈ Matrix.unitaryGroup (SpinWord d) ℂ) (A : SpinOp d) :
    ‖star U * A * U‖ = ‖A‖ := by
  let V : unitary (SpinOp d) := ⟨U, hU⟩
  change ‖((star V : unitary (SpinOp d)) : SpinOp d) * A * (V : SpinOp d)‖ = ‖A‖
  rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]

/-- Variation of constants on the norm of a forced commutator evolution. -/
theorem duhamel_norm_le
    (hab : a ≤ b) (L F G : ℝ → SpinOp d)
    (hL : ContinuousOn L (Icc a b))
    (hHerm : ∀ r ∈ Icc a b, (L r).IsHermitian)
    (hG : ContinuousOn G (Icc a b))
    (hF : ∀ r ∈ Icc a b,
      HasDerivWithinAt F (Complex.I • ⁅L r, F r⁆ + G r) (Icc a b) r)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    ‖F t‖ ≤ ‖F s‖ + ∫ r in s..t, ‖G r‖ := by
  have hneg : ∀ r ∈ Icc a b, (-L r).IsHermitian := by
    intro r hr
    change star (-L r) = -L r
    rw [star_neg, show star (L r) = L r from hHerm r hr]
  obtain ⟨U, hU, hUc⟩ := exists_matrixPropagator hab (fun r => -L r) hL.neg hneg
  have hU' (r : ℝ) (hr : r ∈ Icc a b) :
      HasDerivWithinAt (fun q => U q s) (Complex.I • (L r * U r s)) (Icc a b) r := by
    have hv := hU.hasDerivWithinAt s hs r hr
    change HasDerivWithinAt (fun q => U q s)
      ((-Complex.I) • ((-L r) * U r s)) (Icc a b) r at hv
    rw [neg_mul, smul_neg, neg_smul, neg_neg] at hv
    exact hv
  have hUs' (r : ℝ) (hr : r ∈ Icc a b) :
      HasDerivWithinAt (fun q => star (U q s)) ((-Complex.I) • (star (U r s) * L r))
        (Icc a b) r := by
    have hv := (hU' r hr).star
    have hd : star (Complex.I • (L r * U r s)) =
        (-Complex.I) • (star (U r s) * L r) := by
      rw [star_smul, star_mul, show star (L r) = L r from hHerm r hr]
      simp
    rw [hd] at hv
    exact hv
  let Q : ℝ → SpinOp d := fun r => star (U r s) * F r * U r s
  let R : ℝ → SpinOp d := fun r => star (U r s) * G r * U r s
  have hFc : ContinuousOn F (Icc a b) := fun r hr => (hF r hr).continuousWithinAt
  have hQc : ContinuousOn Q (Icc a b) :=
    ((hUc s).star.continuousOn.mul hFc).mul (hUc s).continuousOn
  have hRc : ContinuousOn R (Icc a b) :=
    ((hUc s).star.continuousOn.mul hG).mul (hUc s).continuousOn
  have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
  have hintegrable : IntervalIntegrable R volume s t :=
    (hRc.mono hsub).intervalIntegrable_of_Icc hst
  have hintegral := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := Q) (f' := R) hst (hQc.mono hsub) (fun r hr => by
      have hr' : r ∈ Icc a b := ⟨hs.1.trans hr.1.le, hr.2.le.trans ht.2⟩
      have hv := ((hUs' r hr').mul (hF r hr')).mul (hU' r hr')
      have hd :
          (((-Complex.I) • (star (U r s) * L r)) * F r +
            star (U r s) * (Complex.I • ⁅L r, F r⁆ + G r)) * U r s +
              (star (U r s) * F r) * (Complex.I • (L r * U r s)) = R r := by
        simp only [R, Ring.lie_def, neg_smul, neg_mul, smul_mul_assoc, mul_smul_comm,
          mul_assoc, mul_add, add_mul, smul_sub, mul_sub, sub_mul]
        abel
      simp only [Pi.mul_apply] at hv
      rw [hd] at hv
      exact hv.hasDerivAt (Icc_mem_nhds (hs.1.trans_lt hr.1) (hr.2.trans_le ht.2)))
    hintegrable
  have hQ : Q t = Q s + ∫ r in s..t, R r := by rw [hintegral]; abel
  have hRnorm : (∫ r in s..t, ‖R r‖) = ∫ r in s..t, ‖G r‖ := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hst]
    intro r hr
    exact norm_unitary_conjugate (hU.unitary r (hsub hr) s hs) (G r)
  calc
    ‖F t‖ = ‖Q t‖ := (norm_unitary_conjugate (hU.unitary t ht s hs) (F t)).symm
    _ ≤ ‖Q s‖ + ‖∫ r in s..t, R r‖ := hQ ▸ norm_add_le _ _
    _ ≤ ‖Q s‖ + ∫ r in s..t, ‖R r‖ :=
      add_le_add le_rfl (intervalIntegral.norm_integral_le_integral_norm hst)
    _ = ‖F s‖ + ∫ r in s..t, ‖G r‖ := by
      rw [hRnorm, show ‖Q s‖ = ‖F s‖ from norm_unitary_conjugate (hU.unitary s hs s hs) (F s)]

end TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson
