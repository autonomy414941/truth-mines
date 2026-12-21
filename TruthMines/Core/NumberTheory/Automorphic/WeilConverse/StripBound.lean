module

public import TruthMines.Core.NumberTheory.Automorphic.WeilConverse.Height

/-! # Transport of a Fourier height bound to vertical strips at every cusp -/

@[expose] public section
noncomputable section
open Complex UpperHalfPlane Filter Set
open scoped MatrixGroups ModularForm Topology Real
namespace TruthMines.Core.NumberTheory.Automorphic.WeilConverse

private theorem denominator_bounds (A : SL(2, ℝ)) (B : ℝ) (hB : 0 ≤ B) (z : ℍ)
    (hx : |z.re| ≤ B) (hy : 1 ≤ z.im) :
    |A.toGL 1 0| * z.im ≤ ‖denom A.toGL z‖ ∧
    ‖denom A.toGL z‖ ≤ (|A.toGL 1 0| *(B+1)+ |A.toGL 1 1|)*z.im := by
  constructor
  · have e := Complex.abs_im_le_norm (denom A.toGL z)
    simpa [denom, abs_mul, abs_of_pos z.im_pos] using e
  · have hnorm : ‖(z : ℂ)‖ ≤ (B+1)*z.im := by
      have e := Complex.norm_le_abs_re_add_abs_im (z : ℂ)
      change ‖(z : ℂ)‖ ≤ |z.re| + |z.im| at e
      rw [abs_of_pos z.im_pos] at e
      nlinarith [mul_nonneg hB (sub_nonneg.mpr hy)]
    have e := norm_add_le ((A.toGL 1 0 : ℂ)*(z : ℂ)) (A.toGL 1 1 : ℂ)
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs] at e
    change ‖(A.toGL 1 0 : ℂ)*(z : ℂ)+(A.toGL 1 1 : ℂ)‖ ≤ _
    calc _ ≤ _ := e
         _ ≤ _ := by nlinarith [mul_nonneg (abs_nonneg (A.toGL 1 0))
                         (sub_nonneg.mpr hnorm), mul_nonneg (abs_nonneg (A.toGL 1 1)) (sub_nonneg.mpr hy)]

/-- For a determinant-one matrix with nonzero lower left entry, an absolute
convergence bound y^s |f| ≤ C becomes |f|_k A ≪ y^(s-k) on each fixed
vertical strip. This also applies when A includes the Fricke factor. -/
theorem slash_height_strip (A : SL(2,ℝ)) (hc : A.toGL 1 0 ≠ 0) (k : ℕ) {s C : ℝ}
    (hs : 0 < s) (hC : 0 ≤ C) {f : ℍ → ℂ} (hf : ∀ z : ℍ, z.im^s*‖f z‖ ≤ C)
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℍ, |z.re| ≤ B → 1 ≤ z.im →
      ‖(f ∣[(k : ℤ)] A.toGL) z‖ ≤ K*z.im^(s-k) := by
  let l := |A.toGL 1 0|
  let U := l*(B+1)+ |A.toGL 1 1|
  have hl : 0 < l := abs_pos.mpr hc
  have hU : 0 < U := by dsimp [U]; positivity
  refine ⟨C*U^(2*s)/l^k, by positivity, fun z hx hy => ?_⟩
  let D := ‖denom A.toGL z‖
  have hD : 0 < D := norm_pos_iff.mpr (UpperHalfPlane.denom_ne_zero _ _)
  have hd : A.toGL.det.val = 1 := A.property
  obtain ⟨hlo,hup⟩ := denominator_bounds A B hB z hx hy
  change l*z.im ≤ D at hlo
  change D ≤ U*z.im at hup
  have hY : (A.toGL • z).im = z.im / D^2 := by
    rw [UpperHalfPlane.im_smul_eq_div_normSq, hd, abs_one, one_mul, Complex.normSq_eq_norm_sq]
  have hvalue := (le_div_iff₀ (Real.rpow_pos_of_pos (A.toGL • z).im_pos s)).mpr
    (by simpa [mul_comm] using hf (A.toGL • z) : ‖f (A.toGL • z)‖ * (A.toGL • z).im ^ s ≤ C)
  rw [hY] at hvalue
  have hpow : (D^2)^s = D^(2*s) := by rw [Real.rpow_mul hD.le]; norm_num
  calc
    _ = ‖f (A.toGL • z)‖ / D^k := by
      simp [ModularForm.slash_apply,UpperHalfPlane.σ,D,div_eq_mul_inv]
    _ ≤ (C / (z.im / D^2)^s) / D^k := by gcongr
    _ = C * D^(2*s) / (z.im^s * D^k) := by
      rw [Real.div_rpow z.im_pos.le (sq_nonneg D), hpow]
      simp [div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm]
    _ ≤ C * (U*z.im)^(2*s) / (z.im^s * (l*z.im)^k) := by
      gcongr
    _ = (C*U^(2*s)/l^k)*z.im^(s-k) := by
      rw [Real.mul_rpow hU.le z.im_pos.le, mul_pow, Real.rpow_sub_natCast z.im_pos.ne',
        two_mul, Real.rpow_add z.im_pos]
      field_simp [Real.rpow_pos_of_pos z.im_pos s, pow_pos hl k, pow_pos z.im_pos k]

end TruthMines.Core.NumberTheory.Automorphic.WeilConverse
