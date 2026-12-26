module

public import TruthMines.Results.SphericalSlicing.ScaleDifference
public import TruthMines.Results.SphericalSlicing.Spin

/-!
# Odd angular contrasts

Keep one coordinate fixed while averaging an oriented circle test
against a standard Gaussian in the transverse coordinate. Subtract
the corresponding value at the opposite first coordinate.
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalSlicing.Sharp

local notation "N" => gaussianReal 0 1

local notation "η" => NormedSpace.normalize

def axes (e : ℂ) (t y : ℝ) : ℂ := t • e + y • (e * Complex.I)

lemma orthogonal_I (e : ℂ) : ⟪e,e*Complex.I⟫ = 0 := by
  simp [Complex.inner]
  ring

lemma axes_sq {e : ℂ} (he : ‖e‖ = 1) (t y : ℝ) : ‖axes e t y‖^2 = t^2 + y^2 := by
  rw [axes, norm_add_sq_real, norm_smul, norm_smul, he, norm_mul, he, Complex.norm_I,
    real_inner_smul_left, real_inner_smul_right, orthogonal_I, Real.norm_eq_abs, Real.norm_eq_abs]
  simp

def view (e : ℂ) (f : Tests ℂ) (t y : ℝ) := f.val (η (axes e t y))

def contrast (e : ℂ) (f : Tests ℂ) (t y : ℝ) := view e f t y - view e f (-t) y

def oddMean (e : ℂ) (f : Tests ℂ) (t : ℝ) := ∫ y, contrast e f t y ∂N

variable (e : ℂ) (f : Tests ℂ)

lemma view_measurable : Measurable (Function.uncurry (view e f)) := by
  unfold Function.uncurry view NormedSpace.normalize axes
  fun_prop

lemma view_bound (t y : ℝ) : |view e f t y| ≤ 1 :=
  (test_bound f _).trans (normalize_le _)

lemma view_scale {a : ℝ} (ha : 0 < a) (t y : ℝ) : view e f (a*t) (a*y) = view e f t y := by
  have he : axes e (a*t) (a*y) = a • axes e t y := by simp only [axes, smul_add, smul_smul]
  rw [view, he, NormedSpace.normalize_smul_of_pos ha]
  rfl

lemma contrast_bound (t y : ℝ) : |contrast e f t y| ≤ 2 :=
  (abs_sub ..).trans ((add_le_add (view_bound e f t y) (view_bound e f (-t) y)).trans
    (by norm_num))

lemma contrast_measurable : Measurable (Function.uncurry (contrast e f)) :=
  by unfold Function.uncurry contrast view NormedSpace.normalize axes; fun_prop

lemma oddMean_bound (t : ℝ) : |oddMean e f t| ≤ 2 :=
  abs_mean_le (contrast_bound e f t)

lemma oddMean_measurable : Measurable (oddMean e f) := measurable_integral (contrast_measurable e f)

lemma angular_decay (he : ‖e‖ = 1) (y : ℝ) : |y * contrast e f 1 y| ≤ 2 := by
  have heq : ‖axes e (-1) y‖ = ‖axes e 1 y‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [axes_sq he, axes_sq he]
    norm_num
  have hu : |y| ≤ ‖axes e 1 y‖ :=
    (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp (by rw [sq_abs, axes_sq he]; linarith)
  have hn : axes e 1 y - axes e (-1) y = (2:ℝ) • e := by unfold axes; module
  rw [abs_mul]
  refine (mul_le_mul hu (unit_test_lip f (η (axes e 1 y)) (η (axes e (-1) y)))
    (abs_nonneg _) (norm_nonneg _)).trans ?_
  rw [NormedSpace.normalize, NormedSpace.normalize, heq, ← smul_sub, hn, norm_smul, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs, abs_of_pos (by norm_num :
      (0:ℝ) < 2), he, mul_one, ← mul_assoc]
  exact mul_le_of_le_one_left (by norm_num) mul_inv_le_one

local notation "φ" => gaussianPDFReal 0 1

private lemma positive_transform {t : ℝ} (ht : 0 < t) :
    oddMean e f t = transform (contrast e f 1) t := by
  have h (y : ℝ) : contrast e f t (t*y) = contrast e f 1 y := by
    have H := view_scale e f ht 1 y
    have H' := view_scale e f ht (-1) y
    simpa [contrast] using congrArg₂ (· - ·) H H'
  rw [oddMean, integral_gaussianReal_eq_integral_smul one_ne_zero, transform]
  have H := Measure.integral_comp_smul volume (fun y => φ y * contrast e f t y) t
  simp only [smul_eq_mul, Module.finrank_self, pow_one, abs_of_pos (inv_pos.mpr ht), h] at H
  simp only [dilation, smul_eq_mul, mul_assoc]
  rw [integral_const_mul, H, mul_inv_cancel_left₀ ht.ne']

lemma oddMean_eq : oddMean e f = transform (contrast e f 1) := by
  funext t
  rcases lt_trichotomy t 0 with ht|rfl|ht
  · have H := positive_transform e f (neg_pos.mpr ht)
    have h1 : oddMean e f (-t) = -oddMean e f t := by
      simp only [oddMean, contrast, neg_neg, ← integral_neg, neg_sub]
    have h2 : transform (contrast e f 1) (-t) = -transform (contrast e f 1) t := by
      simp [transform, dilation, gaussianPDFReal, integral_neg]
    exact neg_injective (h1.symm.trans (H.trans h2))
  · simp [oddMean, contrast, transform, dilation]
  · exact positive_transform _ _ ht

theorem angular_difference (he : ‖e‖ = 1) {h : ℝ} (hh : 0 < h) (t : ℝ) :
    |delta 2 h (oddMean e f) t| ≤ (160*π) * h := by
  rw [oddMean_eq]
  exact second_transform ((contrast_measurable e f).comp measurable_prodMk_left)
    (contrast_bound _ _ _) (angular_decay e f he) hh t

end TruthMines.SphericalSlicing.Sharp
