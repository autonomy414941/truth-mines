module

public import TruthMines.Results.SphericalSlicing.Differences
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Second differences of a Gaussian times its argument
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalSlicing.Sharp

local notation "N" => gaussianReal 0 1

local notation "φ" => gaussianPDFReal 0 1

def psi (t : ℝ) := t * φ t

private def slope (t : ℝ) := (1-t^2)*φ t

private def curve (t : ℝ) := (t^3-3*t)*φ t

private lemma deriv_pdf (x : ℝ) : HasDerivAt (φ) (-x * φ x) x := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  convert (((((hasDerivAt_id' x).pow 2).neg).div_const 2).exp.const_mul
    (√(2*π))⁻¹) using 1
  · funext y; simp [gaussianPDFReal]
  simp only [Pi.neg_apply, Pi.pow_apply]
  ring

private lemma deriv_psi (x : ℝ) : HasDerivAt psi (slope x) x := by
  convert (hasDerivAt_id' x).mul (deriv_pdf x) using 1
  · rfl
  unfold slope
  ring

private lemma deriv_slope (x : ℝ) : HasDerivAt slope (curve x) x := by
  convert ((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id' x).pow 2)).mul
    (deriv_pdf x) using 1
  · rfl
  unfold curve
  simp only [Pi.sub_apply, Pi.pow_apply]
  ring

private lemma envelope (x : ℝ) : (1+x^2/4)^2 * φ x ≤ 1 := by
  have he : (1+x^2/4)^2 ≤ exp (x^2/2) := by
    rw [show x^2/2 = x^2/4 + x^2/4 by ring, exp_add, ← sq]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (x^2/4)]) _
  refine (mul_le_mul_of_nonneg_right he (gaussianPDFReal_nonneg ..)).trans ?_
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [mul_left_comm, ← exp_add, show x^2/2 + -x^2/2 = 0 by ring, exp_zero, mul_one]
  exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three]))

private lemma apply_envelope (x y : ℝ) (hy : |y| ≤ 16 * (1+x^2/4)^2) :
    |y * φ x| ≤ 16 := by
  rw [abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg ..)]
  exact (mul_le_mul_of_nonneg_right hy (gaussianPDFReal_nonneg ..)).trans
    (by rw [mul_assoc]; exact mul_le_of_le_one_right (by norm_num) (envelope x))

lemma psi_bound (x : ℝ) : |psi x| ≤ 16 := by
  apply apply_envelope
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (x+1), sq_nonneg (x^2)],
    by nlinarith [sq_nonneg (x-1), sq_nonneg (x^2)]⟩

private lemma curve_bound (x : ℝ) : |curve x| ≤ 16 := by
  apply apply_envelope
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (x^2+x/2), sq_nonneg (x-1)],
    by nlinarith [sq_nonneg (x^2-x/2), sq_nonneg (x+1)]⟩

private lemma mv {f g : ℝ → ℝ} {M : ℝ} (hd : ∀ t, HasDerivAt f (g t) t)
    (hb : ∀ t, |g t| ≤ M) (x h : ℝ) : |f x - f (x+h)| ≤ M * |h| := by
  have H := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := g) (fun u _ => (hd u).hasDerivWithinAt)
    (C := M) (fun u _ => by rw [Real.norm_eq_abs]; exact hb u)
    (mem_univ (x+h)) (mem_univ x)
  simpa only [Real.norm_eq_abs, sub_add_cancel_left, show x-(x+h) = -h by ring, abs_neg] using H

lemma psi_difference (h t : ℝ) : |delta 2 h psi t| ≤ 16 * h^2 := by
  have hd (x : ℝ) : HasDerivAt (fun y => psi y - psi (y+h)) (slope x - slope (x+h)) x := by
    have H := (deriv_psi (x+h)).comp x ((hasDerivAt_id' x).add_const h)
    rw [mul_one] at H
    exact (deriv_psi _).sub H
  have H := mv hd (fun x => mv deriv_slope curve_bound x h) t h
  simpa only [delta, mul_assoc, ← sq, sq_abs] using H

end TruthMines.SphericalSlicing.Sharp
