-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.QuarticDiscriminantGapIntegral4
public import Mathlib.MeasureTheory.Function.Jacobian

/-! # Area-majorizing pushforwards of genuine root-coordinate charts

No arbitrary ordering or injectivity hypothesis is required: the area
inequality itself dominates the measure of the full coefficient image.
Repeated parameterizations can only increase the bound. -/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Classical ENNReal

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "V4" => Fin 4→ℝ

theorem polynomialAreaMajorant4 (f : V4→V4) (df : V4→(V4→L[ℝ]V4))
    (hf : Continuous f) (hdf : ∀ x,HasFDerivAt f (df x) x)
    (hJ : Measurable (fun x=>ENNReal.ofReal |(df x).det|))
    (S : Set V4) (hS : IsCompact S) :
    volume.restrict (f '' S) ≤
      Measure.map f ((volume.restrict S).withDensity (fun x=>ENNReal.ofReal |(df x).det|)) := by
  apply Measure.le_iff.mpr
  intro t ht
  rw [Measure.restrict_apply ht,Measure.map_apply hf.measurable ht,
    withDensity_apply _ (hf.measurable ht),Measure.restrict_restrict (hf.measurable ht)]
  have he : t∩(f '' S)=f '' (f ⁻¹' t∩S) := by
    ext x
    constructor
    · rintro ⟨hx,y,hy,rfl⟩
      exact ⟨y,⟨hx,hy⟩,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨hy.1,y,hy.2,rfl⟩
  rw [he]
  exact addHaar_image_le_lintegral_abs_det_fderiv (volume:Measure V4)
    ((hf.measurable ht).inter hS.measurableSet)
    (fun x _=>(hdf x).hasFDerivWithinAt)

theorem polynomialAreaMajorant4_lintegral (f : V4→V4) (df : V4→(V4→L[ℝ]V4))
    (hf : Continuous f) (hdf : ∀ x,HasFDerivAt f (df x) x)
    (hJ : Measurable (fun x=>ENNReal.ofReal |(df x).det|))
    (S : Set V4) (hS : IsCompact S) (F : V4→ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ y in f '' S,F y)≤∫⁻ x in S,ENNReal.ofReal |(df x).det| * F (f x) := by
  apply (lintegral_mono' (polynomialAreaMajorant4 f df hf hdf hJ S hS) le_rfl).trans_eq
  rw [lintegral_map hF hf.measurable]
  change (∫⁻ x,(F ∘ f) x ∂(volume.restrict S).withDensity (fun x=>ENNReal.ofReal |(df x).det|))=_
  rw [lintegral_withDensity_eq_lintegral_mul _ hJ (hF.comp hf.measurable)]
  rfl

end TruthMines.Results.GL4BeyondEndoscopy
