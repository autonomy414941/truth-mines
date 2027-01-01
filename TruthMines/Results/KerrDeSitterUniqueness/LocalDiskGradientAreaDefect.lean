/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskGradientMeanDefect
import Mathlib.Tactic

/-! # The actual local L¹ gradient approximation estimate

Fubini against the weighted source measure and the true inverse-distance
kernel yields a bound linear in the smoothing radius. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Metric Filter MeasureTheory
open scoped Topology ContDiff ENNReal NNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.MeasureTheory.SphereMeasure
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

theorem inverseDiskKernel_integrable {r : ℝ} (hr : 0<r) :
    Integrable (inverseDiskKernel r) := by
  unfold inverseDiskKernel
  rw [integrable_indicator_iff measurableSet_ball]
  simpa using continuous_mul_invNorm_integrableOn (f:=fun _=>1) continuous_const hr

theorem inverseDiskKernel_integral {r : ℝ} (hr : 0<r) :
    (∫ y,inverseDiskKernel r y)=surfaceMass*r := by
  unfold inverseDiskKernel
  rw [integral_indicator measurableSet_ball]
  have H := inverse_distance_polar (f:=fun _=>1) continuous_const hr
  simp only [one_mul,sphereIntegral_const,mul_one,intervalIntegral.integral_const,sub_zero,
    smul_eq_mul] at H
  exact H.trans (mul_comm _ _)

private theorem inverseDiskKernel_shift {r : ℝ} (hr : 0<r) (y : Plane) :
    Integrable (fun x=>inverseDiskKernel r (y-x)) ∧
      (∫ x,inverseDiskKernel r (y-x))=surfaceMass*r := by
  have hmp : MeasurePreserving (fun x : Plane=>y-x) volume volume := by
    have h := (measurePreserving_add_left (volume:Measure Plane) y).comp
      (Measure.measurePreserving_neg (volume:Measure Plane))
    simpa [sub_eq_add_neg,Function.comp_def] using h
  have hem : MeasurableEmbedding (fun x : Plane=>y-x) := by
    have h := ((Homeomorph.neg Plane).trans (Homeomorph.addLeft y)).measurableEmbedding
    have E : (fun x : Plane=>y-x) = ⇑((Homeomorph.neg Plane).trans (Homeomorph.addLeft y)) := by
      funext x; change y-x=y+(-x); abel
    rw [E]
    exact h
  exact ⟨hmp.integrable_comp_of_integrable (inverseDiskKernel_integrable hr),
    (hmp.integral_comp hem (inverseDiskKernel r)).trans (inverseDiskKernel_integral hr)⟩

/-- Each actual coordinate partial has a radial approximation in L¹ with
an error at most radius times the local total variation of the Laplacian. -/
theorem partial_radialMean_area_defect {u : Plane→ℝ} (hu : ContDiff ℝ ∞ u)
    (j : Fin 2) {r R : ℝ} (hr : 0<r) (hrR : r≤R) (c : Plane) :
    (∫ x in ball c R,|partialDeriv j u x-radialSmoothMean r (partialDeriv j u) x|) ≤
      r*(∫ y in ball c (3*R),|Laplacian.laplacian u y|) := by
  let f := fun y=>|Laplacian.laplacian u y|
  have hf : Continuous f := (laplacian_continuous hu).abs
  have hf0 (y : Plane) : 0≤f y := abs_nonneg _
  let ν := diskSourceMeasure f c (3*R)
  let μ := (volume:Measure Plane).restrict (ball c R)
  let : IsFiniteMeasure ν := diskSourceMeasure_finite hf c (3*R)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let F (p : Plane×Plane) := inverseDiskKernel r (p.1-p.2)
  have hF : Measurable F := (inverseDiskKernel_measurable r).comp (measurable_fst.sub measurable_snd)
  have hF0 (p : Plane×Plane) : 0≤F p := inverseDiskKernel_nonneg r _
  have hsource (y : Plane) : Integrable (fun x=>F (y,x)) μ ∧
      (∫ x,F (y,x) ∂μ)≤surfaceMass*r := by
    have H := inverseDiskKernel_shift hr y
    refine ⟨H.1.integrableOn,?_⟩
    change (∫ x in ball c R,inverseDiskKernel r (y-x))≤_
    rw [←H.2]
    exact setIntegral_le_integral H.1 (Eventually.of_forall fun x=>inverseDiskKernel_nonneg r _)
  have hFi : Integrable F (ν.prod μ) := by
    rw [integrable_prod_iff hF.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun y=>(hsource y).1,?_⟩
    apply (integrable_const (surfaceMass*r)).mono' hF.aestronglyMeasurable.norm.integral_prod_right'
    filter_upwards with y
    have E : (∫ x,‖F (y,x)‖ ∂μ)=∫ x,F (y,x) ∂μ := by
      apply integral_congr_ae
      filter_upwards with x
      exact Real.norm_of_nonneg (hF0 (y,x))
    rw [E,Real.norm_of_nonneg (integral_nonneg fun x=>hF0 (y,x))]
    exact (hsource y).2
  let d := partialDeriv j u
  let G (x : Plane) := (1/surfaceMass)*∫ y,F (y,x) ∂ν
  have hG : Integrable G μ := hFi.integral_prod_right.const_mul _
  have hD : Continuous (fun x=>|d x-radialSmoothMean r d x|) :=
    ((partialDeriv_smooth hu j).continuous.sub
      (radialSmoothMean_continuous hr (partialDeriv_smooth hu j).continuous)).abs
  have hDi : IntegrableOn (fun x=>|d x-radialSmoothMean r d x|) (ball c R) :=
    continuous_integrableOn_ball hD c R
  have hpt (x : Plane) (hx : x∈ball c R) : |d x-radialSmoothMean r d x|≤G x := by
    have H := partial_radialMean_defect hu j hr x
    have hsub : ball x r⊆ball c (3*R) := by
      intro y hy
      rw [mem_ball] at *
      linarith [dist_triangle y x c]
    have E : (∫ y in ball (0:Plane) r,f (y+x)*‖y‖⁻¹)=
      ∫ y,F (y,x) ∂ν := by
      rw [show (fun y=>f (y+x)*‖y‖⁻¹)=fun y=>f (y+x)*‖y+x-x‖⁻¹ by funext y; simp,
        integral_ball_translate (fun y=>f y*‖y-x‖⁻¹),integral_diskSourceMeasure hf hf0,
        ← integral_indicator measurableSet_ball,← integral_indicator measurableSet_ball]
      apply integral_congr_ae
      filter_upwards with y
      by_cases hy : y∈ball x r
      · rw [indicator_of_mem hy,indicator_of_mem (hsub hy)]
        have hmem : y-x∈ball (0:Plane) r := by simpa [mem_ball,dist_eq_norm] using hy
        simp [F,inverseDiskKernel,hmem]
      · rw [indicator_of_notMem hy]
        have hnot : y-x∉ball (0:Plane) r := by simpa [mem_ball,dist_eq_norm] using hy
        by_cases hy' : y∈ball c (3*R) <;> simp [F,inverseDiskKernel,hnot,hy']
    change |d x-radialSmoothMean r d x|≤(∫ y in ball (0:Plane) r,f (y+x)*‖y‖⁻¹)/surfaceMass at H
    rw [E] at H
    simpa [G,div_eq_mul_inv,mul_comm] using H
  change (∫ x,|d x-radialSmoothMean r d x| ∂μ)≤_
  calc
    _ ≤ ∫ x,G x ∂μ := integral_mono_ae hDi hG
      (by filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_ball] with x hx; exact hpt x hx)
    _ = (1/surfaceMass)*∫ y,∫ x,F (y,x) ∂μ ∂ν := by
      unfold G
      rw [integral_const_mul,←integral_integral_swap hFi]
    _ ≤ (1/surfaceMass)*∫ y,surfaceMass*r ∂ν := mul_le_mul_of_nonneg_left
      (integral_mono_ae hFi.integral_prod_left (integrable_const _)
        (Eventually.of_forall fun y=>(hsource y).2)) (div_nonneg zero_le_one surfaceMass_pos.le)
    _ = _ := by
      simp only [integral_const,smul_eq_mul]
      rw [show ν.real univ=∫ y in ball c (3*R),f y from diskSourceMeasure_mass hf hf0 c (3*R)]
      change (1/surfaceMass)*((∫ y in ball c (3*R),f y)*(surfaceMass*r))=_
      unfold f
      field_simp [surfaceMass_pos.ne']

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
