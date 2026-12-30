/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.PlaquetteKernelQuadratic

/-! # Common weak-limit facts for the actual finite-volume laws -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory Finset Filter Topology
open scoped BoundedContinuousFunction
open TruthMines.Core.MeasureTheory.GaugeTheory

theorem weakLimit_integral_bounded (μn : ℕ→ProbabilityMeasure PlaquetteConfigZ4)
    (μ : ProbabilityMeasure PlaquetteConfigZ4) (hμ : Tendsto μn atTop (𝓝 μ))
    (f : PlaquetteConfigZ4→ℝ) (hf : Continuous f) (B : ℝ) (hB : ∀ F,|f F|≤B) :
    Tendsto (fun n ↦ ∫ F,f F ∂(μn n : Measure PlaquetteConfigZ4)) atTop
      (𝓝 (∫ F,f F ∂(μ : Measure PlaquetteConfigZ4))) := by
  let g : PlaquetteConfigZ4→ᵇℝ := {
    toFun := f
    continuous_toFun := hf
    map_bounded' := ⟨2*B,fun x y ↦ by
      rw [Real.dist_eq]
      have h := abs_sub_le (f x) 0 (f y)
      simp only [sub_zero,zero_sub,abs_neg] at h
      exact h.trans (by linarith [hB x,hB y])⟩ }
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ g

theorem uniformPlaquetteLaplace_subseq (μn : ℕ→ProbabilityMeasure PlaquetteConfigZ4)
    (hU : UniformPlaquetteLaplace μn) (φ : ℕ→ℕ) :
    UniformPlaquetteLaplace (fun n ↦ μn (φ n)) := by
  intro supp c
  obtain ⟨C,hC⟩ := hU supp c
  exact ⟨C,fun n ↦ hC (φ n)⟩

theorem weakLimit_laplace_domination (μn : ℕ→ProbabilityMeasure PlaquetteConfigZ4)
    (μ : ProbabilityMeasure PlaquetteConfigZ4) (hμ : Tendsto μn atTop (𝓝 μ))
    (hU : UniformPlaquetteLaplace μn) (supp : Finset SiteZ4) (c : SiteZ4→Fin 4→Fin 4→ℝ)
    (V : ℕ→ℝ) (hV : Tendsto V atTop (𝓝 (freeMaxwellZ4QuadraticForm supp c)))
    (hdom : ∀ n,(∫ F,Real.exp (plaquettePairingZ4 supp c F) ∂(μn n : Measure PlaquetteConfigZ4))≤
      Real.exp ((1/2:ℝ)*V n)) :
    (∫ F,Real.exp (plaquettePairingZ4 supp c F) ∂(μ : Measure PlaquetteConfigZ4))≤
      Real.exp ((1/2:ℝ)*freeMaxwellZ4QuadraticForm supp c) :=
  le_of_tendsto_of_tendsto' (weakLimit_plaquette_laplace μn μ hμ hU supp c).2
    ((Real.continuous_exp.continuousAt).tendsto.comp (tendsto_const_nhds.mul hV)) hdom

theorem weakLimit_covariance_domination (μn : ℕ→ProbabilityMeasure PlaquetteConfigZ4)
    (μ : ProbabilityMeasure PlaquetteConfigZ4) (hμ : Tendsto μn atTop (𝓝 μ))
    (hU : UniformPlaquetteLaplace μn)
    (hT : ∀ a,Measure.map (translatePlaquetteConfigZ4 a) (μ : Measure PlaquetteConfigZ4)=μ)
    (supp : Finset SiteZ4) (c : SiteZ4→Fin 4→Fin 4→ℝ)
    (V : ℕ→ℝ) (hV : Tendsto V atTop (𝓝 (freeMaxwellZ4QuadraticForm supp c)))
    (hdom : ∀ n,(∫ F,(plaquettePairingZ4 supp c F)^2 ∂(μn n : Measure PlaquetteConfigZ4))≤V n) :
    0≤plaquetteKernelQuadratic (stationaryPlaquetteKernel μ) supp c ∧
      plaquetteKernelQuadratic (stationaryPlaquetteKernel μ) supp c≤freeMaxwellZ4QuadraticForm supp c := by
  rw [← plaquettePairingZ4_sq_integral μ hT
    (fun p q ↦ (weakLimit_plaquette_coordinate_product μn μ hμ hU p q).1)]
  exact ⟨integral_nonneg fun F ↦ sq_nonneg _,le_of_tendsto_of_tendsto'
    (weakLimit_plaquette_square μn μ hμ hU supp c).2 hV hdom⟩

theorem weakLimit_coordinate_square_tendsto (μn : ℕ→ProbabilityMeasure PlaquetteConfigZ4)
    (μ : ProbabilityMeasure PlaquetteConfigZ4) (hμ : Tendsto μn atTop (𝓝 μ))
    (hU : UniformPlaquetteLaplace μn) (x : SiteZ4) (i j : Fin 4) :
    Tendsto (fun n ↦ ∫ F,(F x i j)^2 ∂(μn n : Measure PlaquetteConfigZ4)) atTop
      (𝓝 (∫ F,(F x i j)^2 ∂(μ : Measure PlaquetteConfigZ4))) := by
  simpa only [plaquetteCoordinate,pow_two] using
    (weakLimit_plaquette_coordinate_product μn μ hμ hU (x,i,j) (x,i,j)).2

theorem weakLimit_coordinate_lower (μn : ℕ→ProbabilityMeasure PlaquetteConfigZ4)
    (μ : ProbabilityMeasure PlaquetteConfigZ4) (hμ : Tendsto μn atTop (𝓝 μ))
    (hU : UniformPlaquetteLaplace μn) (i j : Fin 4) (b : ℝ)
    (h : ∀ᶠ n in atTop,b≤∫ F,(F 0 i j)^2 ∂(μn n : Measure PlaquetteConfigZ4)) :
    b≤stationaryPlaquetteKernel μ i j i j 0 := by
  unfold stationaryPlaquetteKernel
  simpa only [pow_two] using ge_of_tendsto
    (weakLimit_coordinate_square_tendsto μn μ hμ hU 0 i j) h

theorem weakLimit_energy_density (μn : ℕ→ProbabilityMeasure PlaquetteConfigZ4)
    (μ : ProbabilityMeasure PlaquetteConfigZ4) (hμ : Tendsto μn atTop (𝓝 μ))
    (hU : UniformPlaquetteLaplace μn) :
    Tendsto (fun n ↦ (1/2:ℝ)*∑ i : Fin 4,∑ j : Fin 4,∫ F,(F 0 i j)^2 ∂(μn n : Measure PlaquetteConfigZ4)) atTop
      (𝓝 ((1/2:ℝ)*∑ i : Fin 4,∑ j : Fin 4,stationaryPlaquetteKernel μ i j i j 0)) := by
  unfold stationaryPlaquetteKernel
  simp_rw [← pow_two]
  exact tendsto_const_nhds.mul (tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦
    weakLimit_coordinate_square_tendsto μn μ hμ hU 0 i j)

theorem weakLimit_OS (μn : ℕ→ProbabilityMeasure PlaquetteConfigZ4)
    (μ : ProbabilityMeasure PlaquetteConfigZ4) (hμ : Tendsto μn atTop (𝓝 μ))
    (α : Fin 4) (supp : Finset SiteZ4) (Φ : PlaquetteConfigZ4→ℂ)
    (hΦ : IsPositiveHalfCylinderZ4 α supp Φ)
    (hOS : ∀ᶠ n in atTop,
      0≤(∫ F,(star (Φ (reflectPlaquetteConfigZ4 α F))*Φ F).re ∂(μn n : Measure PlaquetteConfigZ4)) ∧
      (∫ F,(star (Φ (reflectPlaquetteConfigZ4 α F))*Φ F).im ∂(μn n : Measure PlaquetteConfigZ4))=0) :
    0≤(∫ F,(star (Φ (reflectPlaquetteConfigZ4 α F))*Φ F).re ∂(μ : Measure PlaquetteConfigZ4)) ∧
      (∫ F,(star (Φ (reflectPlaquetteConfigZ4 α F))*Φ F).im ∂(μ : Measure PlaquetteConfigZ4))=0 := by
  obtain ⟨hpos,hcont,⟨B,hB⟩,hdep⟩ := hΦ
  have hc : Continuous (fun F ↦ star (Φ (reflectPlaquetteConfigZ4 α F))*Φ F) :=
    ((hcont.comp (continuous_reflectPlaquetteConfigZ4 α)).star.mul hcont)
  have hb (F : PlaquetteConfigZ4) : ‖star (Φ (reflectPlaquetteConfigZ4 α F))*Φ F‖≤B^2 := by
    rw [norm_mul,norm_star,pow_two]
    exact mul_le_mul (hB (reflectPlaquetteConfigZ4 α F)) (hB F) (norm_nonneg _) ((norm_nonneg (Φ F)).trans (hB F))
  have hR := weakLimit_integral_bounded μn μ hμ (fun F ↦ (star (Φ (reflectPlaquetteConfigZ4 α F))*Φ F).re) (Complex.continuous_re.comp hc) (B^2)
    (fun F ↦ (Complex.abs_re_le_norm _).trans (hb F))
  have hJ := weakLimit_integral_bounded μn μ hμ (fun F ↦ (star (Φ (reflectPlaquetteConfigZ4 α F))*Φ F).im) (Complex.continuous_im.comp hc) (B^2)
    (fun F ↦ (Complex.abs_im_le_norm _).trans (hb F))
  refine ⟨ge_of_tendsto hR (hOS.mono fun _ h ↦ h.1),?_⟩
  exact tendsto_nhds_unique hJ (tendsto_const_nhds.congr' (hOS.mono fun _ h ↦ h.2.symm))

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
