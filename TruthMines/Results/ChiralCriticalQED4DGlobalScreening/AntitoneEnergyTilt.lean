/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Negative correlation under an antitone scalar energy tilt

The pointwise two-copy inequality is integrated over the true
product probability measure. Integrability of all four terms is
spelled out, so no differentiation in the coupling is needed.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory

theorem integral_energy_mul_antitone_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω→ℝ) (g : ℝ→ℝ)
    (hg : Antitone g) (hX : Integrable X μ) (hG : Integrable (g∘X) μ)
    (hXG : Integrable (fun x ↦ X x*g (X x)) μ) :
    (∫ x,X x*g (X x) ∂μ)≤(∫ x,X x ∂μ)*(∫ x,g (X x) ∂μ) := by
  let Y := g∘X
  have hY : Integrable Y μ := hG
  have h₁ : Integrable (fun z : Ω×Ω ↦ X z.1*Y z.1) (μ.prod μ) := hXG.comp_fst μ
  have h₂ : Integrable (fun z : Ω×Ω ↦ X z.2*Y z.2) (μ.prod μ) := hXG.comp_snd μ
  have h₃ : Integrable (fun z : Ω×Ω ↦ X z.1*Y z.2) (μ.prod μ) := hX.mul_prod hY
  have h₄ : Integrable (fun z : Ω×Ω ↦ Y z.1*X z.2) (μ.prod μ) := hY.mul_prod hX
  have hpt (z : Ω×Ω) : X z.1*Y z.1+X z.2*Y z.2≤X z.1*Y z.2+Y z.1*X z.2 := by
    by_cases h : X z.1≤X z.2
    · have hh : Y z.2≤Y z.1 := hg h
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr hh)]
    · have h' := le_of_not_ge h
      have hh : Y z.1≤Y z.2 := hg h'
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h') (sub_nonpos.mpr hh)]
  have h := integral_mono (h₁.add h₂) (h₃.add h₄) hpt
  simp only [Pi.add_apply] at h
  rw [integral_add h₁ h₂,integral_add h₃ h₄,integral_prod_mul,integral_prod_mul] at h
  have he₁ : (∫ z : Ω×Ω,X z.1*Y z.1 ∂μ.prod μ)=∫ x,X x*Y x ∂μ := by
    simpa [integral_const] using (integral_prod_mul (μ := μ) (ν := μ) (fun x ↦ X x*Y x) (fun _ ↦ (1:ℝ)))
  have he₂ : (∫ z : Ω×Ω,X z.2*Y z.2 ∂μ.prod μ)=∫ x,X x*Y x ∂μ := by
    simpa [integral_const] using (integral_prod_mul (μ := μ) (ν := μ) (fun _ ↦ (1:ℝ)) (fun x ↦ X x*Y x))
  rw [he₁,he₂] at h
  change (∫ x,X x*Y x ∂μ)+(∫ x,X x*Y x ∂μ)≤
    (∫ x,X x ∂μ)*(∫ x,Y x ∂μ)+(∫ x,Y x ∂μ)*(∫ x,X x ∂μ) at h
  change (∫ x,X x*Y x ∂μ)≤(∫ x,X x ∂μ)*(∫ x,Y x ∂μ)
  linarith [mul_comm (∫ x,X x ∂μ) (∫ x,Y x ∂μ)]

theorem integral_energy_mul_exp_neg_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω→ℝ)
    (d : ℝ) (hd : 0≤d) (hX : Integrable X μ)
    (hG : Integrable (fun x ↦ Real.exp (-d*X x)) μ)
    (hXG : Integrable (fun x ↦ X x*Real.exp (-d*X x)) μ) :
    (∫ x,X x*Real.exp (-d*X x) ∂μ)≤
      (∫ x,X x ∂μ)*(∫ x,Real.exp (-d*X x) ∂μ) :=
  integral_energy_mul_antitone_le μ X (fun r ↦ Real.exp (-d*r))
    (fun _ _ hab ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hab (neg_nonpos.mpr hd)))
    hX hG hXG

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
