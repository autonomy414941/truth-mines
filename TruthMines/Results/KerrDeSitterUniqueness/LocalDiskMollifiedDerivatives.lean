/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskSmoothMeanError
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! # Derivatives of the actual normalized radial mean

Differentiation of the convolution against the smooth compactly supported
kernel gives bounds on the actual successive Fréchet derivatives from the
local L¹ norm. Differentiating in the other factor gives the actual
Laplacian as the radial average of the positive Laplacian source.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Metric Filter MeasureTheory ContinuousLinearMap
open scoped Topology ContDiff Convolution
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def diskConvolution (f : Plane → ℝ) (g : Plane → F) (x : Plane) : F :=
  ∫ y, f y • g (x-y)

theorem diskConvolution_eq (f : Plane → ℝ) (g : Plane → F) :
    diskConvolution f g = f ⋆[lsmul ℝ ℝ,volume] g := rfl

theorem diskConvolution_smooth {f : Plane → ℝ} {g : Plane → F}
    (hf : Continuous f) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ContDiff ℝ ∞ (diskConvolution f g) := by
  rw [diskConvolution_eq]
  exact hc.contDiff_convolution_right _ hf.locallyIntegrable hg

theorem diskConvolution_fderiv {f : Plane → ℝ} {g : Plane → F}
    (hf : Continuous f) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    fderiv ℝ (diskConvolution f g) = diskConvolution f (fderiv ℝ g) := by
  funext x
  have h := hc.hasFDerivAt_convolution_right (lsmul ℝ ℝ (E:=F))
    (hf.locallyIntegrable (μ:=volume)) (hg.of_le (by simp)) x
  rw [diskConvolution_eq]
  rw [h.fderiv]
  unfold diskConvolution
  rfl

theorem diskConvolution_integrable {f : Plane → ℝ} {g : Plane → F}
    (hf : Continuous f) (hg : Continuous g) (hc : HasCompactSupport g) (x : Plane) :
    Integrable (fun y => f y • g (x-y)) :=
  hc.convolutionExists_right (lsmul ℝ ℝ (E:=F)) hf.locallyIntegrable hg x

theorem diskConvolution_scalar_swap (f g : Plane → ℝ) :
    diskConvolution f g = diskConvolution g f := by
  funext x
  change (f ⋆[lsmul ℝ ℝ,volume] g) x = _
  rw [convolution_lsmul_swap]
  unfold diskConvolution
  apply integral_congr_ae
  filter_upwards with y
  simp [smul_eq_mul,mul_comm]

theorem radialSmoothMean_eq_convolution (R : ℝ) (q : Plane → ℝ) :
    radialSmoothMean R q = diskConvolution q (radialMeanKernel R) := by
  rw [diskConvolution_scalar_swap]
  funext x
  unfold radialSmoothMean diskConvolution
  apply integral_congr_ae
  filter_upwards with y
  simp [smul_eq_mul,mul_comm]

theorem radialMeanKernel_tsupport {R : ℝ} (hR : 0<R) :
    tsupport (radialMeanKernel R) ⊆ closedBall (0:Plane) R := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  exact ball_subset_closedBall (by by_contra hn; exact hx (radialMeanKernel_zero hR hn))

theorem diskConvolution_bound {f : Plane → ℝ} {g : Plane → F}
    (hf : Continuous f) (hg : Continuous g) {R C : ℝ} (_hR : 0<R) (_hC : 0≤C)
    (hs : tsupport g ⊆ closedBall (0:Plane) R) (hb : ∀ y, ‖g y‖≤C)
    (c x : Plane) (hx : x∈ball c R) :
    ‖diskConvolution f g x‖ ≤ C*(∫ y in ball c (2*R), |f y|) := by
  have hc : HasCompactSupport g := (isCompact_closedBall (0:Plane) R).of_isClosed_subset
    isClosed_closure hs
  have hi := diskConvolution_integrable hf hg hc x
  have hzero (y : Plane) (hy : y∉ball c (2*R)) : g (x-y)=0 := by
    by_contra hn
    have hxy := mem_closedBall_zero_iff.mp (hs (subset_tsupport g hn))
    have hx' := mem_ball.mp hx
    apply hy
    rw [mem_ball]
    calc
      dist y c ≤ dist y x+dist x c := dist_triangle _ _ _
      _ < 2*R := by rw [dist_comm y x,dist_eq_norm]; linarith
  have he : diskConvolution f g x = ∫ y in ball c (2*R), f y • g (x-y) := by
    unfold diskConvolution
    rw [← integral_indicator measurableSet_ball]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y∈ball c (2*R)
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy,hzero y hy,smul_zero]
  rw [he]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul]
  apply setIntegral_mono_on hi.norm.integrableOn
    ((hf.abs.continuousOn.integrableOn_compact (isCompact_closedBall c (2*R))).mono_set ball_subset_closedBall |>.const_mul C)
    measurableSet_ball
  intro y _
  rw [norm_smul,Real.norm_eq_abs,mul_comm C]
  exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)

theorem diskConvolution_uniform_bound {g : Plane → F} (hg : Continuous g)
    {R : ℝ} (hR : 0<R) (hs : tsupport g ⊆ closedBall (0:Plane) R) :
    ∃ C≥0, ∀ (f : Plane → ℝ), Continuous f → ∀ c x, x∈ball c R →
      ‖diskConvolution f g x‖ ≤ C*(∫ y in ball c (2*R), |f y|) := by
  have hc : HasCompactSupport g := (isCompact_closedBall (0:Plane) R).of_isClosed_subset
    isClosed_closure hs
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hg
  have hC0 := (norm_nonneg (g 0)).trans (hC 0)
  exact ⟨C,hC0,fun f hf c x hx => diskConvolution_bound hf hg hR hC0 hs hC c x hx⟩

theorem diskLaplacian_trace (f : Plane → ℝ) (x : Plane) :
    Laplacian.laplacian f x =
      ∑ i : Fin 2, fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.basisFun (Fin 2) ℝ i)
        (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin 2) ℝ)]
  simp [← bilinearIteratedFDerivTwo_eq_iteratedFDeriv, bilinearIteratedFDerivTwo]

theorem diskConvolution_laplacian {f g : Plane → ℝ} (hf : Continuous f)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    Laplacian.laplacian (diskConvolution f g) = diskConvolution f (Laplacian.laplacian g) := by
  have hg₁ : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  have hg₂ : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ g)) := hg₁.fderiv_right (by simp)
  funext x
  rw [diskLaplacian_trace,diskConvolution_fderiv hf hg hc,
    diskConvolution_fderiv hf hg₁ (hc.fderiv ℝ)]
  change (∑ i : Fin 2, diskConvolution f (fderiv ℝ (fderiv ℝ g)) x
    (EuclideanSpace.basisFun (Fin 2) ℝ i) (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
    ∫ y, f y • Laplacian.laplacian g (x-y)
  simp only [diskLaplacian_trace, Finset.smul_sum]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    unfold diskConvolution
    have hi := diskConvolution_integrable hf hg₂.continuous ((hc.fderiv ℝ).fderiv ℝ) x
    rw [ContinuousLinearMap.integral_apply hi]
    rw [ContinuousLinearMap.integral_apply (hi.apply_continuousLinearMap (EuclideanSpace.basisFun (Fin 2) ℝ i))]
    simp only [smul_apply]
  · intro i _
    exact ((diskConvolution_integrable hf hg₂.continuous ((hc.fderiv ℝ).fderiv ℝ) x).apply_continuousLinearMap
      (EuclideanSpace.basisFun (Fin 2) ℝ i)).apply_continuousLinearMap (EuclideanSpace.basisFun (Fin 2) ℝ i)

/-- Smoothness and uniform bounds of the value and first two actual
Fréchet derivatives, from the L¹ norm on the strictly interior double disk. -/
theorem radialSmoothMean_local_derivative_bounds {R : ℝ} (hR : 0<R) :
    ∃ C≥0, ∀ (q : Plane → ℝ) (c : Plane),
      ContDiffOn ℝ ∞ q (ball c (3*R)) →
      ContDiffOn ℝ ∞ (radialSmoothMean R q) (ball c R) ∧
      ∀ x∈ball c R,
      ‖radialSmoothMean R q x‖ ≤ C*(∫ y in ball c (2*R),|q y|) ∧
      ‖fderiv ℝ (radialSmoothMean R q) x‖ ≤ C*(∫ y in ball c (2*R),|q y|) ∧
      ‖fderiv ℝ (fderiv ℝ (radialSmoothMean R q)) x‖ ≤ C*(∫ y in ball c (2*R),|q y|) := by
  let g := radialMeanKernel R
  have hg : ContDiff ℝ ∞ g := radialMeanKernel_smooth R
  have hg₁ : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  have hg₂ : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ g)) := hg₁.fderiv_right (by simp)
  have hs := radialMeanKernel_tsupport hR
  have hs₁ := (tsupport_fderiv_subset ℝ (f:=g)).trans hs
  have hs₂ := (tsupport_fderiv_subset ℝ (f:=fderiv ℝ g)).trans hs₁
  obtain ⟨C₀,hC₀,h₀⟩ := diskConvolution_uniform_bound hg.continuous hR hs
  obtain ⟨C₁,hC₁,h₁⟩ := diskConvolution_uniform_bound hg₁.continuous hR hs₁
  obtain ⟨C₂,hC₂,h₂⟩ := diskConvolution_uniform_bound hg₂.continuous hR hs₂
  refine ⟨C₀+C₁+C₂, by positivity, ?_⟩
  intro q c hq
  obtain ⟨v,hv,hev,_⟩ := exists_smooth_disk_extension (by positivity : 0<2*R)
    (by linarith : 2*R<3*R) hq
  have hm := radialSmoothMean_eqOn hR hev.symm
  have hc := radialMeanKernel_compact hR
  have hglobal := diskConvolution_smooth hv.continuous hg hc
  rw [← radialSmoothMean_eq_convolution] at hglobal
  refine ⟨hglobal.contDiffOn.congr hm,?_⟩
  intro x hx
  have he : radialSmoothMean R q =ᶠ[𝓝 x] radialSmoothMean R v := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact hm hy
  have he₁ := he.fderiv (𝕜:=ℝ)
  have he₂ := he₁.fderiv (𝕜:=ℝ)
  rw [hm hx,he₁.eq_of_nhds,he₂.eq_of_nhds,
    radialSmoothMean_eq_convolution,
    diskConvolution_fderiv hv.continuous hg hc,
    diskConvolution_fderiv hv.continuous hg₁ (hc.fderiv ℝ)]
  have hmass : (∫ y in ball c (2*R),|v y|) = ∫ y in ball c (2*R),|q y| := by
    apply setIntegral_congr_fun measurableSet_ball
    intro y hy
    change |v y|=|q y|
    rw [hev (ball_subset_closedBall hy)]
  have hnon : 0≤∫ y in ball c (2*R),|q y| :=
    setIntegral_nonneg measurableSet_ball (fun _ _ => abs_nonneg _)
  exact ⟨(hmass ▸ h₀ v hv.continuous c x hx).trans (mul_le_mul_of_nonneg_right (by linarith) hnon),
    (hmass ▸ h₁ v hv.continuous c x hx).trans (mul_le_mul_of_nonneg_right (by linarith) hnon),
    (hmass ▸ h₂ v hv.continuous c x hx).trans (mul_le_mul_of_nonneg_right (by linarith) hnon)⟩

/-- The Laplacian of a radial mean is controlled by the actual local
Laplacian mass, rather than by a bound on the original function. -/
theorem radialSmoothMean_local_laplacian_bound {R : ℝ} (hR : 0<R) :
    ∃ C≥0, ∀ (q : Plane → ℝ) (c : Plane),
      ContDiffOn ℝ ∞ q (ball c (3*R)) →
      ∀ x∈ball c R,
        |Laplacian.laplacian (radialSmoothMean R q) x| ≤
          C*(∫ y in ball c (2*R),|Laplacian.laplacian q y|) := by
  obtain ⟨C,hC,hbound⟩ := diskConvolution_uniform_bound (radialMeanKernel_smooth R).continuous hR
    (radialMeanKernel_tsupport hR)
  refine ⟨C,hC,?_⟩
  intro q c hq x hx
  obtain ⟨v,hv,he,hlap⟩ := exists_smooth_disk_extension (by positivity : 0<2*R)
    (by linarith : 2*R<3*R) hq
  let χ : ContDiffBump c := ⟨2*R,(5/2)*R,by positivity,by linarith⟩
  let w : Plane → ℝ := fun y => χ y*v y
  have hw : ContDiff ℝ ∞ w := χ.contDiff.mul hv
  have hc : HasCompactSupport w := χ.hasCompactSupport.mul_right
  have hwe : EqOn w q (closedBall c (2*R)) := by
    intro y hy
    change χ y*v y=q y
    rw [χ.one_of_mem_closedBall hy,one_mul,he hy]
  have hwl : EqOn (Laplacian.laplacian w) (Laplacian.laplacian q) (ball c (2*R)) := by
    intro y hy
    have hh : w =ᶠ[𝓝 y] q := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      exact hwe (ball_subset_closedBall hz)
    exact (InnerProductSpace.laplacian_congr_nhds hh).eq_of_nhds
  have hm := radialSmoothMean_eqOn hR hwe.symm
  have heq : radialSmoothMean R q =ᶠ[𝓝 x] radialSmoothMean R w := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact hm hy
  rw [(InnerProductSpace.laplacian_congr_nhds heq).eq_of_nhds,radialSmoothMean_eq_convolution,
    diskConvolution_scalar_swap w (radialMeanKernel R),
    diskConvolution_laplacian (radialMeanKernel_smooth R).continuous hw hc,
    diskConvolution_scalar_swap (radialMeanKernel R) (Laplacian.laplacian w)]
  have hb := hbound (Laplacian.laplacian w) (laplacian_continuous hw) c x hx
  rw [Real.norm_eq_abs] at hb
  convert hb using 2
  apply setIntegral_congr_fun measurableSet_ball
  intro y hy
  change |Laplacian.laplacian q y| = |Laplacian.laplacian w y|
  rw [hwl hy]

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
