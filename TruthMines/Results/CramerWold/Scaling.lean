module

public import TruthMines.Results.CramerWold.Pareto

/-!
# Dilation of the Pareto tail and the uniform boundary error
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.CramerWold

open TruthMines.EvenSlicing TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap

namespace Sharp

variable {s a : ℝ}

lemma dilate (hs : 1 < s) (ha : 0 < a) (hu : a ≤ 1) (f : ℝ → ℝ) :
    (∫ x in Ici a⁻¹, f (a*x) ∂law s) = a^s * ∫ x, f x ∂law s := by
  rw [pareto_tail hs (one_le_inv₀ ha |>.mpr hu),pareto_integral hs]
  have he := integral_comp_mul_left_Ioi' (fun x => s*x^(-(s+1))*f x) a⁻¹ ha
  rw [mul_inv_cancel₀ ha.ne',smul_eq_mul] at he
  rw [← he,← mul_assoc,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx' := (inv_pos.mpr ha).trans (mem_Ioi.mp hx)
  rw [Real.mul_rpow ha.le hx'.le,Real.rpow_neg ha.le,Real.rpow_add ha,Real.rpow_one]
  field_simp

lemma boundary (hs : 1 < s) (ha : 0 ≤ a) : (a-a^s)*(s/(s-1)) ≤ 1 := by
  have he := one_add_mul_self_le_rpow_one_add (by linarith : -1 ≤ a-1) hs.le
  rw [show 1+(a-1) = a by ring] at he
  rw [← mul_div_assoc,div_le_iff₀ (by linarith : 0 < s-1)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hs.le) (Real.rpow_nonneg ha s)]

/-- Estimate the error from changing the lower cutoff by comparing the
integrand to a majorant on the omitted interval. -/
lemma cutoff_error (hs : 1 < s) (ha : 0 < a) (hu : a ≤ 1) {f g : ℝ → ℝ}
    (hi : Integrable (fun x => f (a*x)) (law s))
    (hj : Integrable (fun x => g (a*x)) (law s))
    (h : ∀ x, 0 ≤ x → |f x| ≤ g x) :
    |(∫ x, f (a*x) ∂law s) - a^s * ∫ x, f x ∂law s| ≤
      (∫ x, g (a*x) ∂law s) - a^s * ∫ x, g x ∂law s := by
  rw [← dilate hs ha hu f,← dilate hs ha hu g,
    ← integral_add_compl measurableSet_Ici hi,← integral_add_compl measurableSet_Ici hj,
    add_sub_cancel_left,add_sub_cancel_left]
  refine abs_integral_le_integral_abs.trans (integral_mono_ae hi.integrableOn.abs hj.integrableOn ?_)
  filter_upwards [ae_restrict_of_ae (support hs)] with x hx
  exact h _ (mul_nonneg ha.le (zero_le_one.trans hx))

variable (p : Scalar)

def response (s a : ℝ) := ∫ x, p.f (a*x) ∂law s

lemma response_int (hs : 1 < s) (a : ℝ) : Integrable (fun x => p.f (a*x)) (law s) := by
  apply Integrable.mono ((first hs).const_mul a) (by fun_prop)
  exact ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using p.bound (a*x)

lemma response_bound (hs : 1 < s) : |response p s 1| ≤ s/(s-1) := by
  rw [← mean hs]
  refine (abs_integral_le_integral_abs ..).trans ?_
  apply integral_mono_ae (response_int p hs 1).abs (first hs)
  filter_upwards [support hs] with x hx
  simpa only [one_mul,abs_of_nonneg (zero_le_one.trans hx)] using
    (p.bound (1*x))

lemma residual (hs : 1 < s) (ha : 0 < a) (hu : a ≤ 1) :
    |response p s a - a^s * response p s 1| ≤ (a-a^s)*(s/(s-1)) := by
  have he := cutoff_error hs ha hu (f := p.f) (g := fun x => x) (response_int p hs a)
    ((first hs).const_mul a) (fun x hx => (p.bound x).trans_eq (abs_of_nonneg hx))
  rw [integral_const_mul,mean hs,← sub_mul] at he
  simpa only [response,one_mul] using he

end Sharp

end TruthMines.CramerWold
