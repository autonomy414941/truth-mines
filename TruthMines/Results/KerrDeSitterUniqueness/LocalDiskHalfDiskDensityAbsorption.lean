/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskHalfPlaneGreenRatio
public import TruthMines.Results.KerrDeSitterUniqueness.NativeMicroscopicQPeriodizationGeometry
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! # Conditional absorption of the flat half-disk density ratio

A smooth scalar vanishing on the diameter has a finite ratio to
the distance from that diameter. The actual kernel estimate then
absorbs a small coefficient in a supplied representation majorant.
The resulting ratio bound passes to its true inward derivative.
The representation majorant is an explicit hypothesis.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter MeasureTheory Function
open scoped Topology ContDiff ENNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

private theorem flatDiameter_norm (t:ℝ):‖microscopicEuclidean (t,0)‖=|t|:=by
  rw [PiLp.norm_eq_of_L2]
  simp [microscopicEuclidean,Fin.sum_univ_two,Real.norm_eq_abs,sq_abs,Real.sqrt_sq_eq_abs]

private theorem flatVertical_difference (z:Plane):
    z-microscopicEuclidean (z 0,0)=(z 1) • stdBasis 1:=by
  ext i
  fin_cases i <;> simp [microscopicEuclidean,stdBasis,PiLp.sub_apply]

/-- The true distance ratio is bounded for each individual smooth
scalar whose actual value on the diameter vanishes. This does not
assert uniform derivative bounds over a family of scalars. -/
theorem flatHalfDisk_density_ratio_bounded {R:ℝ}(hR:0<R)(u:Plane→ℝ)
    (hu:ContDiffOn ℝ ∞ u (ball 0 (2*R)))
    (hzero:∀t∈Icc (-R) R,u (microscopicEuclidean (t,0))=0):
    ∃M≥0,∀z∈flatUpperHalfDisk R,|u z/z 1|≤M:=by
  have hsub:closedBall (0:Plane) R⊆ball 0 (2*R):=closedBall_subset_ball (by linarith)
  have hdiff(z:Plane)(hz:z∈closedBall (0:Plane) R):ContDiffAt ℝ ∞ u z:=
    hu.contDiffAt (isOpen_ball.mem_nhds (hsub hz))
  have hc:ContinuousOn (fderiv ℝ u) (closedBall (0:Plane) R):=by
    intro z hz
    exact ((hdiff z hz).fderiv_right (m:=∞) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨M,hM⟩:=(isCompact_closedBall (0:Plane) R).exists_bound_of_continuousOn hc
  refine ⟨max M 0,le_max_right _ _,?_⟩
  intro z hz
  let v:=microscopicEuclidean (z 0,0)
  have hzB:z∈closedBall (0:Plane) R:=ball_subset_closedBall hz.1
  have ht:|z 0|≤R:=by
    have H:|z 0|≤‖z‖:=by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z (0:Fin 2)
    exact H.trans (by simpa only [mem_closedBall,dist_zero_right] using hzB)
  have hv:v∈closedBall (0:Plane) R:=by
    rw [mem_closedBall,dist_zero_right]
    exact (flatDiameter_norm (z 0)).trans_le ht
  have hval:u v=0:=hzero _ (abs_le.mp ht)
  have hlip:‖u z-u v‖≤max M 0*‖z-v‖:=
    (convex_closedBall (0:Plane) R).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx=>(hdiff x hx).differentiableAt (by simp))
      (fun x hx=>(hM x hx).trans (le_max_left _ _)) hv hzB
  have hd:‖z-v‖=z 1:=by
    rw [show z-v=(z 1) • stdBasis 1 from flatVertical_difference z,norm_smul,Real.norm_eq_abs,
      abs_of_pos hz.2,norm_stdBasis,mul_one]
  rw [hval,sub_zero,hd,Real.norm_eq_abs] at hlip
  rw [abs_div,abs_of_pos (show 0<z 1 from hz.2)]
  exact (div_le_iff₀ hz.2).mpr hlip

private theorem flatHalfDisk_ratio_derivative_trace {R C:ℝ}(hR:0<R)(u:Plane→ℝ)
    (hu:ContDiffOn ℝ ∞ u (ball 0 (2*R)))
    (hzero:∀t∈Icc (-R) R,u (microscopicEuclidean (t,0))=0)
    (hratio:∀z∈flatUpperHalfDisk R,0≤u z/z 1∧u z/z 1≤C)
    {t:ℝ}(ht:t∈Ioo (-R) R):
    0≤fderiv ℝ u (microscopicEuclidean (t,0)) (stdBasis 1)∧
      fderiv ℝ u (microscopicEuclidean (t,0)) (stdBasis 1)≤C:=by
  let γ:ℝ→Plane:=fun s=>microscopicEuclidean (t,s)
  let v:=microscopicEuclidean (t,0)
  have hv:γ 0=v:=rfl
  have hvB:v∈ball (0:Plane) R:=by
    rw [mem_ball,dist_zero_right,flatDiameter_norm]
    exact abs_lt.mpr ht
  have hvB':v∈ball (0:Plane) (2*R):=ball_subset_ball (by linarith) hvB
  have hγeq:γ=fun s=>v+s • stdBasis 1:=by
    funext s
    ext i
    fin_cases i <;> simp [γ,v,microscopicEuclidean,stdBasis]
  have hγ:HasDerivAt γ (stdBasis 1) 0:=by
    rw [hγeq]
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const (stdBasis (1:Fin 2))).const_add v
  have hγc:Continuous γ:=by
    rw [hγeq]
    fun_prop
  have hD:HasDerivAt (u∘γ) (fderiv ℝ u v (stdBasis 1)) 0:=by
    have H:HasFDerivAt u (fderiv ℝ u v) v:=
      ((hu.contDiffAt (isOpen_ball.mem_nhds hvB')).differentiableAt (by simp)).hasFDerivAt
    exact (show HasFDerivAt u (fderiv ℝ u v) (γ 0) from H).comp_hasDerivAt 0 hγ
  have h0:(u∘γ) 0=0:=hzero _ ⟨ht.1.le,ht.2.le⟩
  have hSlope:Tendsto (fun s:ℝ=>(u∘γ) s/s) (𝓝[>] (0:ℝ))
      (𝓝 (fderiv ℝ u v (stdBasis 1))):=by
    have H:=hD.tendsto_slope_zero_right
    simp only [zero_add,smul_eq_mul,h0,sub_zero] at H
    simpa only [div_eq_mul_inv,mul_comm] using H
  have hball:∀ᶠ s in 𝓝 (0:ℝ),γ s∈ball (0:Plane) R:=
    hγc.continuousAt.eventually (isOpen_ball.mem_nhds hvB)
  have hDdomain:∀ᶠ s in 𝓝[>] (0:ℝ),γ s∈flatUpperHalfDisk R:=by
    filter_upwards [hball.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hs hs0
    exact ⟨hs,hs0⟩
  have hB:∀ᶠ s in 𝓝[>] (0:ℝ),0≤(u∘γ) s/s∧(u∘γ) s/s≤C:=by
    filter_upwards [hDdomain] with s hs
    exact hratio (γ s) hs
  exact ⟨le_of_tendsto_of_tendsto tendsto_const_nhds hSlope (hB.mono fun _ h=>h.1),
    le_of_tendsto_of_tendsto hSlope tendsto_const_nhds (hB.mono fun _ h=>h.2)⟩

/-- Absorption with the true flat half-plane Green ratio kernel.
The upper representation inequality is an explicit premise. The
small coefficient alone then yields the actual interior ratio
bound and the true inward normal derivative bound on the diameter. -/
theorem flatHalfPlaneGreen_absorb_density_ratio {R p q C:ℝ}
    (hR:0<R)(hpq:p.HolderConjugate q)(_hC:0≤C)(u Q:Plane→ℝ)
    (hu:ContDiffOn ℝ ∞ u (ball 0 (2*R)))
    (hzero:∀t∈Icc (-R) R,u (microscopicEuclidean (t,0))=0)
    (hpos:∀z∈flatUpperHalfDisk R,0≤u z)
    (hQ:MemLp Q (ENNReal.ofReal p) (volume.restrict (flatUpperHalfDisk R)))
    (hQ0:0≤ᵐ[volume.restrict (flatUpperHalfDisk R)] Q)
    (hcoef:(flatHalfPlaneGreenMomentConstant q)^(1/q:ℝ)*R^(2/q:ℝ)*
      lpNorm Q (ENNReal.ofReal p) (volume.restrict (flatUpperHalfDisk R))≤1/2)
    (hrep:∀z∈flatUpperHalfDisk R,u z/z 1≤C+
      ∫ζ in flatUpperHalfDisk R,flatHalfPlaneGreenRatio z ζ*(Q ζ*(u ζ/ζ 1))):
    (∀z∈flatUpperHalfDisk R,0≤u z/z 1∧u z/z 1≤2*C)∧
      (∀t∈Ioo (-R) R,0≤fderiv ℝ u (microscopicEuclidean (t,0)) (stdBasis 1)∧
        fderiv ℝ u (microscopicEuclidean (t,0)) (stdBasis 1)≤2*C):=by
  let D:=flatUpperHalfDisk R
  let μ:=volume.restrict D
  let ρ:Plane→ℝ:=fun z=>u z/z 1
  have hDm:MeasurableSet D:=flatUpperHalfDisk_measurable R
  have hρ0(z:Plane)(hz:z∈D):0≤ρ z:=div_nonneg (hpos z hz) hz.2.le
  obtain ⟨L,hL,hρ⟩:=flatHalfDisk_density_ratio_bounded hR u hu hzero
  let B:Set ℝ:=ρ '' D
  let M:=sSup B
  have hBd:BddAbove B:=by
    refine ⟨L,?_⟩
    rintro x ⟨z,hz,rfl⟩
    exact (le_abs_self _).trans (hρ z hz)
  let z₀:=microscopicEuclidean (0,R/2)
  have hz₀:z₀∈D:=by
    constructor
    · rw [mem_ball,dist_zero_right,PiLp.norm_eq_of_L2]
      simp [z₀,microscopicEuclidean,Fin.sum_univ_two,Real.norm_eq_abs,sq_abs,Real.sqrt_sq_eq_abs,
        abs_of_pos (show 0<R/2 by positivity)]
      linarith
    · change 0<R/2
      positivity
  have hBne:B.Nonempty:=⟨ρ z₀,⟨z₀,hz₀,rfl⟩⟩
  have hM(z:Plane)(hz:z∈D):ρ z≤M:=le_csSup hBd ⟨z,hz,rfl⟩
  have hM0:0≤M:=(hρ0 z₀ hz₀).trans (hM z₀ hz₀)
  have hρmeas:AEStronglyMeasurable ρ μ:=by
    apply ContinuousOn.aestronglyMeasurable _ hDm
    exact (hu.continuousOn.mono (fun z hz=>ball_subset_ball (by linarith) hz.1)).div
      (PiLp.continuous_apply 2 _ (1:Fin 2)).continuousOn (fun z hz=>hz.2.ne')
  let f:Plane→ℝ:=fun ζ=>Q ζ*ρ ζ
  have hf0:0≤ᵐ[μ] f:=by
    filter_upwards [ae_restrict_mem hDm,hQ0] with ζ hζ hQζ
    exact mul_nonneg hQζ (hρ0 ζ hζ)
  have hf:MemLp f (ENNReal.ofReal p) μ:=by
    apply (hQ.const_mul M).mono' (hQ.aestronglyMeasurable.mul hρmeas)
    filter_upwards [ae_restrict_mem hDm,hQ0] with ζ hζ hQζ
    change ‖Q ζ*ρ ζ‖≤M*Q ζ
    rw [Real.norm_of_nonneg (mul_nonneg hQζ (hρ0 ζ hζ)),mul_comm (Q ζ)]
    exact mul_le_mul_of_nonneg_right (hM ζ hζ) hQζ
  have hAbs(z:Plane)(hz:z∈D):ρ z≤C+M/2:=by
    let k:=flatHalfPlaneGreenRatio z
    have H₁:=flatHalfPlaneGreenRatio_holder hR hpq hz Q hQ hQ0
    have H₂:=flatHalfPlaneGreenRatio_holder hR hpq hz f hf hf0
    have hIntMono:(∫ζ in D,k ζ*f ζ)≤M*(∫ζ in D,k ζ*Q ζ):=by
      rw [←integral_const_mul]
      apply integral_mono_ae H₂.1 (H₁.1.const_mul M)
      filter_upwards [ae_restrict_mem hDm,hQ0] with ζ hζ hQζ
      have hkζ:0≤k ζ:=(flatHalfPlaneGreenRatio_bound hR hz hζ).1
      change k ζ*(Q ζ*ρ ζ)≤M*(k ζ*Q ζ)
      calc
        _=(k ζ*Q ζ)*ρ ζ:=by ring
        _≤(k ζ*Q ζ)*M:=mul_le_mul_of_nonneg_left (hM ζ hζ) (mul_nonneg hkζ hQζ)
        _=_:=by ring
    have H:M*(∫ζ in D,k ζ*Q ζ)≤M/2:=
      (mul_le_mul_of_nonneg_left (H₁.2.trans hcoef) hM0).trans_eq (by ring)
    have hr:=hrep z hz
    change ρ z≤C+∫ζ in D,k ζ*f ζ at hr
    linarith only [hr,hIntMono,H]
  have hSup:M≤C+M/2:=csSup_le hBne (by
    rintro x ⟨z,hz,rfl⟩
    exact hAbs z hz)
  have hFinal(z:Plane)(hz:z∈D):0≤ρ z∧ρ z≤2*C:=
    ⟨hρ0 z hz,(hM z hz).trans (by linarith only [hSup])⟩
  exact ⟨hFinal,fun t ht=>flatHalfDisk_ratio_derivative_trace hR u hu hzero hFinal ht⟩

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
