module

public import TruthMines.Core.NumberTheory.Automorphic.WeilConverse.Basic

/-! # Scaled two-series Mellin reflection and the Fricke transformation -/

@[expose] public section
noncomputable section
open Complex UpperHalfPlane Filter MeasureTheory Set
open scoped Topology Real MatrixGroups ModularForm Manifold
namespace TruthMines.Core.NumberTheory.Automorphic.WeilConverse

open HeckeConverse ExtendedRiemannHypothesis.Rectangle

/-- Move an exponential conductor factor through the actual inverse Mellin integral. -/
theorem mellinInv_dilate (V : ℂ → ℂ) (σ : ℝ) {D y : ℝ} (hD : 0 < D) (hy : 0 < y) :
    mellinInv σ (fun s => (D : ℂ) ^ s * V s) y = mellinInv σ V (y / D) := by
  unfold mellinInv
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by
    dsimp only
    rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hy.le hD.le]
    simp only [smul_eq_mul, Complex.cpow_neg, div_eq_mul_inv, inv_inv]
    ring

private theorem inverse_constant (V : ℂ → ℂ) (σ y : ℝ) (c : ℂ) :
    mellinInv σ (fun s => c * V s) y = c * mellinInv σ V y := by
  unfold mellinInv
  simp only [smul_eq_mul, RCLike.real_smul_eq_coe_mul]
  rw [mul_left_comm c]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun u => by dsimp only; ring

/-- A pair of completed Dirichlet series need not be equal. The conductor power and
arbitrary root factor give the correctly rescaled imaginary-axis relation. -/
theorem paired_axis {a b : ℕ → ℂ} (ha0 : a 0 = 0) (hb0 : b 0 = 0)
    (ha : PolynomialGrowth a) (hb : PolynomialGrowth b) (k : ℕ)
    {D : ℝ} (hD : 0 < D) (ε : ℂ) {L V : ℂ → ℂ}
    (hL : Differentiable ℂ L) (hV : Differentiable ℂ V) (hB : BoundedVerticalStrips L)
    (hagr : ∃ A : ℝ, ∀ s : ℂ, A < s.re →
      L s = dirichletCompletion a s ∧ V s = dirichletCompletion b s)
    (hFE : ∀ s : ℂ, L s = ε * (D : ℂ) ^ ((k : ℂ) / 2 - s) * V ((k : ℂ) - s))
    {y : ℝ} (hy : 0 < y) :
    fourier a (imaginaryPoint y hy) =
      ε * ((y : ℂ) ^ k)⁻¹ * ((D : ℂ) ^ (-(k : ℂ) / 2)) *
      fourier b (imaginaryPoint (y⁻¹ / D) (div_pos (inv_pos.mpr hy) hD)) := by
  obtain ⟨A, hA⟩ := exists_abs_line ha
  obtain ⟨B, hB'⟩ := exists_abs_line hb
  obtain ⟨C, hC⟩ := hagr
  obtain ⟨σ, hσ⟩ := exists_gt (max 1 (max A (max B C)))
  have hmax : max A (max B C) < σ := lt_of_le_of_lt (le_max_right ..) hσ
  have hmax' : max B C < σ := lt_of_le_of_lt (le_max_right ..) hmax
  have h1 : 1 ≤ σ := (le_max_left ..).trans hσ.le
  have hsa := hA σ (by simpa using lt_of_le_of_lt (le_max_left ..) hmax)
  have hsb := hB' σ (by simpa using lt_of_le_of_lt (le_max_left ..) hmax')
  have H (t : ℝ) := hC (xy σ t) (by simpa using lt_of_le_of_lt (le_max_right ..) hmax')
  have hVL := completion_vertical hL h1 hsa (fun t => (H t).1)
  have hVV := completion_vertical hV h1 hsb (fun t => (H t).2)
  let c := (D : ℂ) ^ (-(k : ℂ) / 2)
  let W (s : ℂ) := c * ((D : ℂ) ^ s * V s)
  have hW : VerticalIntegrable W σ := by
    have hcont : Continuous fun t : ℝ => W (xy σ t) := by
      apply continuous_const.mul
      apply Continuous.mul
      · unfold xy; fun_prop (disch := exact Complex.ofReal_ne_zero.mpr hD.ne')
      · apply hV.continuous.comp; unfold xy; fun_prop
    refine (hVV.norm.const_mul (‖c‖ * D ^ σ)).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    change ‖W (xy σ t)‖ ≤ (‖c‖ * D ^ σ) * ‖V (xy σ t)‖
    simp [W, Complex.norm_cpow_eq_rpow_re_of_pos hD, mul_assoc]
  have hfe (s : ℂ) : L s = ε * W ((k : ℂ) - s) := by
    rw [hFE]
    change _ = ε * ((D : ℂ) ^ (-(k : ℂ) / 2) * ((D : ℂ) ^ ((k : ℂ) - s) * V _))
    rw [← mul_assoc ((D : ℂ) ^ _), ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hD.ne')]
    have e : -(k : ℂ) / 2 + ((k : ℂ) - s) = (k : ℂ) / 2 - s := by ring
    rw [e, mul_assoc]
  have hleft := reflected_vertical hfe hW
  rw [fourier_eq_inverse_right ha ha0 h1 hsa (fun t => (H t).1) hy,
    mellinInv_line_shift L hL hB _ _ hleft hVL hy, inverse_reflection hfe hy,
    fourier_eq_inverse_right hb hb0 h1 hsb (fun t => (H t).2) (div_pos (inv_pos.mpr hy) hD)]
  change _ * mellinInv σ (fun s => c * ((D : ℂ) ^ s * V s)) y⁻¹ =
    (_ * _ * c) * mellinInv σ V (y⁻¹ / D)
  rw [inverse_constant, mellinInv_dilate V σ hD (inv_pos.mpr hy)]
  ring

end TruthMines.Core.NumberTheory.Automorphic.WeilConverse
