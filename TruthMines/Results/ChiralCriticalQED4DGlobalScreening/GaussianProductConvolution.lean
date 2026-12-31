/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Addition and positive dilation of independent Gaussian coordinates

The product convolution identity is a literal map of the product
probability measure. The result includes zero coordinate variances.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory NNReal ENNReal

variable {ι : Type*} [Fintype ι]

def centeredGaussianProduct (v : ι→ℝ≥0) : Measure (ι→ℝ) :=
  Measure.pi fun i ↦ gaussianReal 0 (v i)

instance centeredGaussianProduct_probability (v : ι→ℝ≥0) :
    IsProbabilityMeasure (centeredGaussianProduct v) := by
  unfold centeredGaussianProduct
  infer_instance

theorem centeredGaussianProduct_add (v w : ι→ℝ≥0) :
    Measure.map (fun z : (ι→ℝ)×(ι→ℝ) ↦ z.1+z.2)
      ((centeredGaussianProduct v).prod (centeredGaussianProduct w)) =
        centeredGaussianProduct (v+w) := by
  let E := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ι
  have hE := measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι
    (fun i ↦ gaussianReal 0 (v i)) (fun i ↦ gaussianReal 0 (w i))
  have hmap : Measure.map E (Measure.pi (fun i ↦ (gaussianReal 0 (v i)).prod (gaussianReal 0 (w i)))) =
      (centeredGaussianProduct v).prod (centeredGaussianProduct w) := hE.map_eq
  rw [← hmap,Measure.map_map (show Measurable (fun z : (ι→ℝ)×(ι→ℝ) ↦ z.1+z.2)
    from measurable_fst.add measurable_snd) E.measurable]
  change Measure.map (fun z : ι→ℝ×ℝ ↦ fun i ↦ (z i).1+(z i).2)
    (Measure.pi fun i ↦ (gaussianReal 0 (v i)).prod (gaussianReal 0 (w i))) = _
  have h (i : ι) : Measure.map (fun z : ℝ×ℝ ↦ z.1+z.2)
      ((gaussianReal 0 (v i)).prod (gaussianReal 0 (w i))) = gaussianReal 0 (v i+w i) := by
    change gaussianReal 0 (v i) ∗ gaussianReal 0 (w i) = _
    simpa using (gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0) (v₁ := v i) (v₂ := w i))
  have (i : ι) : SigmaFinite (Measure.map (fun z : ℝ×ℝ ↦ z.1+z.2)
      ((gaussianReal 0 (v i)).prod (gaussianReal 0 (w i)))) := by rw [h]; infer_instance
  rw [Measure.pi_map_pi (f := fun (_ : ι) (z : ℝ×ℝ) ↦ z.1+z.2)
    (fun _ ↦ (show Measurable (fun z : ℝ×ℝ ↦ z.1+z.2) from measurable_fst.add measurable_snd).aemeasurable)]
  simp_rw [h,centeredGaussianProduct,Pi.add_apply]

theorem centeredGaussianProduct_dilate (v : ι→ℝ≥0) (e : ℝ) :
    Measure.map (fun x : ι→ℝ ↦ e•x) (centeredGaussianProduct v) =
      centeredGaussianProduct (fun i ↦ (NNReal.mk (e^2) (sq_nonneg e))*v i) := by
  have h (i : ι) : Measure.map (fun x : ℝ ↦ e*x) (gaussianReal 0 (v i)) =
      gaussianReal 0 ((NNReal.mk (e^2) (sq_nonneg e))*v i) := by
    change (gaussianReal 0 (v i)).map (e*·) = _
    rw [gaussianReal_map_const_mul,mul_zero]
  have (i : ι) : SigmaFinite (Measure.map (fun x : ℝ ↦ e*x) (gaussianReal 0 (v i))) := by
    rw [h]; infer_instance
  unfold centeredGaussianProduct
  change Measure.map (fun x : ι→ℝ ↦ fun i ↦ e*x i) (Measure.pi fun i ↦ gaussianReal 0 (v i))=_
  rw [Measure.pi_map_pi (f := fun (_ : ι) (x : ℝ) ↦ e*x)
    (fun _ ↦ (show Measurable (fun x : ℝ ↦ e*x) from measurable_const.mul measurable_id).aemeasurable)]
  simp_rw [h]

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
