module

public import TruthMines.Results.SphericalSlicing.Differences
public import TruthMines.Results.SphericalSlicing.Slab

/-!
# Shift estimate for a Gaussian convolution

At the midpoint of the two means the difference of the densities
changes sign. This reduces the total variation bound to a single
interval probability.
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalSlicing.Sharp

local notation "N" => gaussianReal 0 1

private def side (s x : ℝ) := if x ≤ s/2 then (1:ℝ) else -1

private lemma side_bound (s x : ℝ) : |side s x| ≤ 1 := by unfold side; split <;> norm_num

private lemma side_measurable (s : ℝ) : Measurable (side s) :=
  Measurable.ite measurableSet_Iic measurable_const measurable_const

private lemma density_side {s : ℝ} (hs : 0 ≤ s) (x : ℝ) :
    |gaussianPDFReal 0 1 x - gaussianPDFReal s 1 x| =
    (gaussianPDFReal 0 1 x - gaussianPDFReal s 1 x) * side s x := by
  unfold side
  split_ifs with h
  · rw [mul_one, abs_of_nonneg]
    apply sub_nonneg.mpr
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) (by positivity)
  · rw [mul_neg_one, abs_of_nonpos]
    apply sub_nonpos.mpr
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) (by positivity)

private lemma shift {s : ℝ} (f : ℝ → ℝ) (hm : Measurable f) :
    (∫ x, f x ∂gaussianReal s 1) = ∫ x, f (x+s) ∂N := by
  have H := gaussianReal_map_add_const (μ := 0) (v := 1) s
  rw [zero_add] at H
  rw [← H, integral_map (by fun_prop) hm.aestronglyMeasurable]

private lemma shift_side {s : ℝ} (hs : 0 ≤ s) :
    (∫ x, side s x ∂N) - (∫ x, side s x ∂gaussianReal s 1) ≤ 2*s := by
  have hi : Integrable (strip (s/2)) N := by
    refine int_bounded (strip_measurable.comp measurable_prodMk_left) (K := 1) fun x => ?_
    rcases strip_value (s/2) x with h|h <;> simp [h]
  have h1 : Integrable (side s) N := int_bounded (side_measurable s) (side_bound _)
  have h2 : Integrable (fun x => side s (x+s)) N :=
    int_bounded ((side_measurable s).comp (measurable_id.add_const s))
      (K := 1) fun _ => side_bound ..
  rw [shift (s := s) _ (side_measurable _), ← integral_sub h1 h2]
  have h (x : ℝ) : side s x - side s (x+s) ≤ 2 * strip (s/2) x := by
    simp only [side, strip, abs_of_nonneg (by positivity : 0 ≤ s/2), abs_le]
    split_ifs <;> grind
  refine (integral_mono (h1.sub h2) (hi.const_mul 2) h).trans ?_
  rw [integral_const_mul]
  have H := normal_strip (s/2)
  rw [abs_of_nonneg (by positivity : 0 ≤ s/2)] at H
  linarith

private lemma variation {s : ℝ} (hs : 0 ≤ s) :
    (∫ x, |gaussianPDFReal 0 1 x - gaussianPDFReal s 1 x|) ≤ 2*s := by
  have hi (m : ℝ) : Integrable (fun x => gaussianPDFReal m 1 x * side s x) :=
    (integrable_gaussianPDFReal _ _).mul_bdd (side_measurable _).aestronglyMeasurable
      (c := 1) (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact side_bound ..)
  simp_rw [density_side hs, sub_mul]
  rw [integral_sub (hi _) (hi _)]
  simpa only [integral_gaussianReal_eq_integral_smul one_ne_zero, smul_eq_mul] using shift_side hs

lemma shift_bound {s : ℝ} (hs : 0 ≤ s) {f : ℝ → ℝ} (hm : Measurable f)
    {B : ℝ} (hb : ∀ t, |f t| ≤ B) :
    |(∫ x, f x ∂N) - ∫ x, f (x+s) ∂N| ≤ 2*s*B := by
  have hi (m : ℝ) : Integrable (fun x => gaussianPDFReal m 1 x * f x) :=
    (integrable_gaussianPDFReal _ _).mul_bdd hm.aestronglyMeasurable
      (c := B) (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb _)
  have hj := ((integrable_gaussianPDFReal 0 1).sub (integrable_gaussianPDFReal s 1)).abs.mul_const B
  rw [← shift _ hm, integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  rw [← integral_sub (hi _) (hi _), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hj (ae_of_all _ fun x => ?_)).trans ?_
  · rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)
  · rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (variation hs) ((abs_nonneg _).trans (hb 0))

end TruthMines.SphericalSlicing.Sharp
