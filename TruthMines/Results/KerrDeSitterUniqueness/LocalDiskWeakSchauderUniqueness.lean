/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskWeakSchauderGreen
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskLiouville

/-! # Weak whole-plane uniqueness for the positive shifted Laplacian

A bounded continuous weak homogeneous solution has smooth radial means
which solve the actual equation. The nonnegative superharmonic function
B² minus the square of each smooth mean has zero Laplacian by the
existing planar Liouville theorem. The actual probability mean then
converges pointwise to the original continuous solution.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

private theorem laplacian_reflected_translate {f:Plane→ℝ} (hf:ContDiff ℝ ∞ f) (x y:Plane) :
    Laplacian.laplacian (fun z=>f (x-z)) y=Laplacian.laplacian f (x-y) := by
  have hs : ContDiff ℝ ∞ (fun z=>f (x-z)) := hf.comp (contDiff_const.sub contDiff_id)
  rw [weakSchauder_laplacian_eq_sum (hs.of_le (by simp)),weakSchauder_laplacian_eq_sum (hf.of_le (by simp))]
  apply Finset.sum_congr rfl
  intro i _
  have e : partialDeriv i (fun z=>f (x-z))=(fun z=> -partialDeriv i f (x-z)) := by
    funext z
    exact partialDeriv_comp_sub_left x z (hf.differentiable (by simp) _)
  rw [e,partialDeriv_neg,partialDeriv_comp_sub_left x y
    ((partialDeriv_smooth hf i).differentiable (by simp) _),neg_neg]

private theorem reflected_mean_test {r:ℝ} (hr:0<r) (x:Plane) :
    IsSmoothTestOn (univ:Set Plane) (fun y=>radialMeanKernel r (x-y)) := by
  refine ⟨(radialMeanKernel_smooth r).comp (contDiff_const.sub contDiff_id),?_,subset_univ _⟩
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x r)
  intro y hy
  by_contra hn
  have hn' : x-y∉ball (0:Plane) r := by
    intro h
    apply hn
    rw [mem_closedBall,dist_eq_norm]
    exact (by simpa [mem_ball,dist_zero_right,norm_sub_rev] using h : ‖y-x‖<r).le
  exact hy (radialMeanKernel_zero hr hn')

private theorem weak_mean_homogeneous {W:Plane→ℝ} (hW:Continuous W)
    (hw : ∀ φ,IsSmoothTestOn (univ:Set Plane) φ→
      (∫ y,W y*(φ y-Laplacian.laplacian φ y))=0)
    {r:ℝ} (hr:0<r) :
    ContDiff ℝ ∞ (radialSmoothMean r W)∧
      ∀ x,Laplacian.laplacian (radialSmoothMean r W) x=radialSmoothMean r W x := by
  rw [radialSmoothMean_eq_convolution]
  have hk := radialMeanKernel_smooth r
  have hc := radialMeanKernel_compact hr
  refine ⟨diskConvolution_smooth hW hk hc,?_⟩
  intro x
  let φ (y:Plane) := radialMeanKernel r (x-y)
  have hφ : IsSmoothTestOn (univ:Set Plane) φ := reflected_mean_test hr x
  have h := hw φ hφ
  have hi : Integrable (fun y=>W y*φ y) :=
    (hW.mul hφ.continuous).integrable_of_hasCompactSupport hφ.2.1.mul_left
  have hj : Integrable (fun y=>W y*Laplacian.laplacian φ y) :=
    (hW.mul (weakSchauder_laplacian_continuous (hφ.1.of_le (by simp)))).integrable_of_hasCompactSupport
      (weakSchauder_laplacian_compact hφ.2.1).mul_left
  simp_rw [mul_sub] at h
  rw [integral_sub hi hj,sub_eq_zero] at h
  simp_rw [show ∀y,Laplacian.laplacian φ y=Laplacian.laplacian (radialMeanKernel r) (x-y)
    from fun y=>laplacian_reflected_translate hk x y] at h
  rw [diskConvolution_laplacian hW hk hc]
  unfold diskConvolution
  simpa [φ,smul_eq_mul] using h.symm

private theorem abs_integral_radial_kernel_le {r:ℝ} (hr:0<r) {f:Plane→ℝ}
    (hf:Continuous f) {C:ℝ} (hb:∀ y∈ball (0:Plane) r,|f y|≤C) :
    |∫ y,f y*radialMeanKernel r y|≤C := by
  have hi := radialMeanKernel_product_integrable hr hf.abs
  calc
    _ ≤ ∫ y,|f y| * radialMeanKernel r y := by
      have h := norm_integral_le_integral_norm (μ:=(volume:Measure Plane)) (fun y=>f y*radialMeanKernel r y)
      refine (by simpa only [Real.norm_eq_abs] using h : |∫ y,f y*radialMeanKernel r y|≤∫y,|f y*radialMeanKernel r y|).trans_eq ?_
      apply integral_congr_ae
      filter_upwards with y
      rw [abs_mul,abs_of_nonneg (radialMeanKernel_nonneg hr y)]
    _ ≤ ∫ y,C*radialMeanKernel r y := by
      apply integral_mono hi ((radialMeanKernel_integrable hr).const_mul C)
      intro y
      by_cases hy:y∈ball (0:Plane) r
      · exact mul_le_mul_of_nonneg_right (hb y hy) (radialMeanKernel_nonneg hr y)
      · simp [radialMeanKernel_zero hr hy]
    _ = C := by rw [integral_const_mul,radialMeanKernel_integral hr,mul_one]

private theorem bounded_shifted_smooth_zero {v:Plane→ℝ} (hv:ContDiff ℝ ∞ v)
    {C:ℝ} (_hC:0≤C) (hb:∀ x,|v x|≤C)
    (he:∀ x,Laplacian.laplacian v x=v x) (x:Plane) : v x=0 := by
  let a (y:Plane) := C^2-v y^2
  have ha : ContDiff ℝ ∞ a := contDiff_const.sub (hv.pow 2)
  have hn (y:Plane) : 0≤a y := by
    dsimp [a]
    have hq := pow_le_pow_left₀ (abs_nonneg (v y)) (hb y) 2
    rw [sq_abs] at hq
    linarith
  have lap (y:Plane) : Laplacian.laplacian a y=
      -2*(v y^2+∑ i:Fin 2,(partialDeriv i v y)^2) := by
    have hs : ContDiff ℝ 2 v := hv.of_le (by simp)
    rw [weakSchauder_laplacian_eq_sum (ha.of_le (by simp))]
    have e (i:Fin 2) : partialDeriv i a=(fun z=> -(2*v z*partialDeriv i v z)) := by
      funext z
      unfold a
      rw [partialDeriv_sub (differentiableAt_const (C^2)) ((hv.pow 2).differentiable (by simp) z),
        partialDeriv_const,partialDeriv_sq (hv.differentiable (by simp) z),zero_sub]
    have p (i:Fin 2) : partialDeriv i (partialDeriv i a) y=
        -2*(v y*partialDeriv i (partialDeriv i v) y+(partialDeriv i v y)^2) := by
      rw [e,partialDeriv_neg,partialDeriv_mul
        ((contDiff_const.mul hv).differentiable (by simp) y)
        ((partialDeriv_smooth hv i).differentiable (by simp) y),
        partialDeriv_smul (hv.differentiable (by simp) y)]
      ring
    simp_rw [p]
    have H : (∑ i:Fin 2,-2*(v y*partialDeriv i (partialDeriv i v) y+(partialDeriv i v y)^2))=
      -2*(v y*(∑ i:Fin 2,partialDeriv i (partialDeriv i v) y)+∑ i:Fin 2,(partialDeriv i v y)^2) := by
        rw [Finset.mul_sum,←Finset.sum_add_distrib,Finset.mul_sum]
    rw [H,←weakSchauder_laplacian_eq_sum hs,he]
    ring
  have hl (y:Plane) : Laplacian.laplacian a y≤0 := by
    rw [lap]
    nlinarith [Finset.sum_nonneg (s:=Finset.univ) (fun i _=>sq_nonneg (partialDeriv i v y))]
  have H := nonnegative_superharmonic_laplacian_zero ha hn hl x
  rw [lap] at H
  have hs : 0≤∑ i:Fin 2,(partialDeriv i v x)^2 := Finset.sum_nonneg fun _ _=>sq_nonneg _
  nlinarith [sq_nonneg (v x)]

/-- A bounded continuous solution of the positive shifted homogeneous
weak equation is zero on the whole plane. -/
theorem bounded_weak_shifted_poisson_zero {W:Plane→ℝ} (hW:Continuous W)
    {C:ℝ} (hC:0≤C) (hb:∀ x,|W x|≤C)
    (hw : ∀ φ,IsSmoothTestOn (univ:Set Plane) φ→
      (∫ y,W y*(φ y-Laplacian.laplacian φ y))=0) (x:Plane) : W x=0 := by
  have hz (r:ℝ) (hr:0<r) : radialSmoothMean r W x=0 := by
    obtain ⟨hsm,he⟩ := weak_mean_homogeneous hW hw hr
    refine bounded_shifted_smooth_zero hsm hC (fun z=>?_ ) he x
    unfold radialSmoothMean
    exact abs_integral_radial_kernel_le hr (hW.comp (continuous_const.sub continuous_id))
      (fun y _=>hb (z-y))
  by_contra hne
  let ε := |W x|/2
  have hε : 0<ε := by dsimp [ε]; exact div_pos (abs_pos.mpr hne) (by norm_num)
  obtain ⟨r,hr,hclose⟩ := Metric.continuousAt_iff.mp (hW.continuousAt (x:=x)) ε hε
  have h := abs_integral_radial_kernel_le hr
    (show Continuous (fun y:Plane=>W (x-y)-W x) from
      (hW.comp (continuous_const.sub continuous_id)).sub continuous_const)
    (C:=ε) (fun y hy=>by
      have hd : dist (x-y) x<r := by simpa [mem_ball,dist_eq_norm] using hy
      simpa [Real.dist_eq] using (hclose hd).le)
  have hshift : Continuous (fun y:Plane=>W (x-y)) := hW.comp (continuous_const.sub continuous_id)
  have hi := radialMeanKernel_product_integrable hr hshift
  have hj := (radialMeanKernel_integrable hr).const_mul (W x)
  simp_rw [sub_mul] at h
  rw [integral_sub hi hj,integral_const_mul,radialMeanKernel_integral hr,mul_one,
    ←show radialSmoothMean r W x=∫ y,W (x-y)*radialMeanKernel r y from rfl,hz r hr,
    zero_sub,abs_neg] at h
  dsimp [ε] at h
  linarith [abs_pos.mpr hne]

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
