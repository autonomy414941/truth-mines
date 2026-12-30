/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.FreeMaxwellMoments
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.L2Space

/-! # Exact energy moments and Laplace transform of independent Gaussians -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open TruthMines.Core.MeasureTheory.GaugeTheory

theorem normalMode_energy_integrable (a : ℝ) (ha : 0<a) :
    Integrable (fun x : ℝ ↦ a*x^2) (normalModeMeasure a) := by
  rw [normalModeMeasure,dite_eq_left ha]
  exact ((memLp_id_gaussianReal (μ := 0) (v := positiveModeVariance a ha) 2).integrable_sq).const_mul a

theorem normalMode_energy_mean (a : ℝ) (ha : 0<a) :
    (∫ x : ℝ,a*x^2 ∂normalModeMeasure a)=1/2 := by
  rw [normalModeMeasure,dite_eq_left ha,integral_const_mul]
  have hv := variance_id_gaussianReal (μ := 0) (v := positiveModeVariance a ha)
  rw [variance_eq_integral measurable_id.aemeasurable] at hv
  simp only [id_eq,integral_id_gaussianReal,sub_zero] at hv
  rw [hv]
  change a*(2*a)⁻¹=_
  field_simp

theorem normalMode_energy_laplace (a t : ℝ) (ha : 0<a) (ht : 0≤t) :
    (∫ x : ℝ,Real.exp (-t*(a*x^2)) ∂normalModeMeasure a)=(Real.sqrt (1+t))⁻¹ := by
  let v := positiveModeVariance a ha
  have hv' : 0<(v:ℝ) := inv_pos.mpr (mul_pos two_pos ha)
  have hv : v≠0 := by exact_mod_cast hv'.ne'
  have h2 : 2*(v:ℝ)=a⁻¹ := by
    change 2*(2*a)⁻¹=a⁻¹
    field_simp
  have hvc : 2*Real.pi*(v:ℝ)=Real.pi/a := by
    rw [show 2*Real.pi*(v:ℝ)=Real.pi*(2*(v:ℝ)) by ring,h2,div_eq_mul_inv]
  rw [normalModeMeasure,dite_eq_left ha,integral_gaussianReal_eq_integral_smul hv]
  calc
    _ = (Real.sqrt (Real.pi/a))⁻¹ *
        ∫ x : ℝ,Real.exp (-(a*(1+t))*x^2) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x ↦ by
        dsimp only
        rw [gaussianPDFReal_def,hvc,sub_zero,h2,div_eq_mul_inv,inv_inv,smul_eq_mul,mul_assoc,← Real.exp_add]
        congr 2
        ring
    _ = _ := by
      rw [integral_gaussian,show Real.pi/(a*(1+t))=(Real.pi/a)/(1+t) by ring,
        Real.sqrt_div (div_nonneg Real.pi_pos.le ha.le)]
      have hs : Real.sqrt (Real.pi/a)≠0 := (Real.sqrt_pos.mpr (div_pos Real.pi_pos ha)).ne'
      have hs' : Real.sqrt (1+t)≠0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      field_simp

section SelectedModes

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem selectedModes_energy_integrable (a : ι→ℝ) (ha : ∀ i, 0<a i) (s : Finset ι) :
    Integrable (fun y : ι→ℝ ↦ ∑ i∈s,a i*(y i)^2) (Measure.pi fun i ↦ normalModeMeasure (a i)) := by
  have (i : ι) : IsProbabilityMeasure (normalModeMeasure (a i)) := positiveMode_isProbability _ (ha i)
  exact integrable_finset_sum _ (fun i _ ↦ (normalMode_energy_integrable (a i) (ha i)).comp_measurePreserving
    (measurePreserving_eval (μ := fun j ↦ normalModeMeasure (a j)) i))

theorem selectedModes_energy_mean (a : ι→ℝ) (ha : ∀ i, 0<a i) (s : Finset ι) :
    (∫ y : ι→ℝ,∑ i∈s,a i*(y i)^2 ∂Measure.pi (fun i ↦ normalModeMeasure (a i)))=(s.card:ℝ)/2 := by
  have (i : ι) : IsProbabilityMeasure (normalModeMeasure (a i)) := positiveMode_isProbability _ (ha i)
  have hi (i : ι) := (normalMode_energy_integrable (a i) (ha i)).comp_measurePreserving
    (measurePreserving_eval (μ := fun j ↦ normalModeMeasure (a j)) i)
  rw [integral_finset_sum _ (fun i _ ↦ hi i)]
  have he (i : ι) : (∫ y : ι→ℝ,a i*(y i)^2 ∂Measure.pi (fun j ↦ normalModeMeasure (a j)))=1/2 := by
    rw [← normalMode_energy_mean (a i) (ha i)]
    exact (measurePreserving_eval (μ := fun j ↦ normalModeMeasure (a j)) i).integral_comp'
      (fun x ↦ a i*x^2)
  simp_rw [he,Finset.sum_const,nsmul_eq_mul]
  ring

theorem selectedModes_energy_laplace (a : ι→ℝ) (ha : ∀ i, 0<a i) (s : Finset ι)
    (t : ℝ) (ht : 0≤t) :
    (∫ y : ι→ℝ,Real.exp (-t*(∑ i∈s,a i*(y i)^2)) ∂Measure.pi (fun i ↦ normalModeMeasure (a i)))=
      (Real.sqrt (1+t))⁻¹^s.card := by
  have (i : ι) : IsProbabilityMeasure (normalModeMeasure (a i)) := positiveMode_isProbability _ (ha i)
  have he : (fun y : ι→ℝ ↦ Real.exp (-t*(∑ i∈s,a i*(y i)^2))) =
      (fun y ↦ ∏ i, if i∈s then Real.exp (-t*(a i*(y i)^2)) else 1) := by
    funext y
    rw [Finset.mul_sum,Real.exp_sum,Finset.prod_filter]
    simp
  rw [he]
  rw [integral_fintype_prod_eq_prod (f := fun i (x : ℝ) ↦ if i∈s then Real.exp (-t*(a i*x^2)) else 1)]
  have hh (i : ι) :
      (∫ x : ℝ,(if i∈s then Real.exp (-t*(a i*x^2)) else 1) ∂normalModeMeasure (a i))=
        if i∈s then (Real.sqrt (1+t))⁻¹ else 1 := by
    split <;> simp [*,normalMode_energy_laplace (a i) t (ha i) ht]
  simp_rw [hh]
  rw [← Finset.prod_filter,Finset.prod_const]
  simp

end SelectedModes

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
