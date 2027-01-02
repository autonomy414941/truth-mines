/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskPoissonMean

/-! # A uniform limit with vanishing fourth source moment is harmonic

The actual signed radial smoothing theorem and uniform signed Green
error identify a genuine harmonic limit with the given locally
uniform limit. No sign condition or unproved Weyl regularity is used.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function InnerProductSpace
open scoped Topology ContDiff Laplacian ENNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.MeasureTheory.SphereMeasure
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

/-- The given uniform limit on a closed disk is harmonic on a
smaller open disk, if the actual fourth moment of the smooth
signed Laplacian tends to zero on the larger disk. -/
theorem harmonicOnNhd_of_uniform_disk_fourth_source_zero {R:ℝ}(hR:0<R)
    (c:Plane)(q:ℕ→Plane→ℝ)(v:Plane→ℝ)
    (hq:∀n,ContDiff ℝ ∞ (q n))
    (hv:ContinuousOn v (closedBall c (2*R)))
    (hlim:TendstoUniformlyOn q v atTop (closedBall c (2*R)))
    (hsource:Tendsto (fun n=>∫z in ball c (2*R),|Δ (q n) z|^(4:ℕ)) atTop (𝓝 0)):
    InnerProductSpace.HarmonicOnNhd v (ball c (R/2)):=by
  obtain ⟨B,hB⟩:=(isCompact_closedBall c (2*R)).exists_bound_of_continuousOn hv
  obtain ⟨N,hN⟩:=eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.mp hlim 1 zero_lt_one)
  let shift:ℕ→ℕ:=fun n=>N+n
  have hshift:StrictMono shift:=fun _ _ hab=>Nat.add_lt_add_left hab N
  let u:=fun n=>q (shift n)
  let M:=(|B|+1)*volume.real (ball c (2*R))
  have hM:0≤M:=mul_nonneg (by positivity) measureReal_nonneg
  have hmass(n:ℕ):(∫z in ball c (2*R),|u n z|)≤M:=by
    have hI:IntegrableOn (fun z=>|u n z|) (ball c (2*R)):=
      continuous_integrableOn_ball (hq (shift n)).continuous.abs _ _
    have hconst:IntegrableOn (fun _:Plane=>|B|+1) (ball c (2*R)):=
      integrableOn_const measure_ball_lt_top.ne
    have hpt(z:Plane)(hz:z∈ball c (2*R)):|u n z|≤|B|+1:=by
      have ht:=hN (shift n) (Nat.le_add_right N n) z (ball_subset_closedBall hz)
      have hclose:|u n z-v z|≤1:=by
        rw [dist_comm] at ht
        change dist (q (shift n) z) (v z)<1 at ht
        exact (by simpa only [u,Real.dist_eq] using ht.le)
      have hval:|v z|≤B:=by simpa only [Real.norm_eq_abs] using hB z (ball_subset_closedBall hz)
      calc
        _=|(u n z-v z)+v z|:=by congr 1;ring
        _≤|u n z-v z|+|v z|:=abs_add_le _ _
        _≤|B|+1:=by linarith [le_abs_self B]
    calc
      _≤∫z in ball c (2*R),(|B|+1):=setIntegral_mono_on hI hconst measurableSet_ball hpt
      _=M:=by rw [setIntegral_const,smul_eq_mul];dsimp [M];ring
  have hFourth:Tendsto (fun n=>diskFourthNorm (Δ (q n)) c (2*R)) atTop (𝓝 0):=by
    have H:Continuous (fun t:ℝ=>t^(1/4:ℝ)):=Real.continuous_rpow_const (by norm_num)
    have ht:=H.continuousAt (x:=(0:ℝ)) |>.tendsto.comp hsource
    simp only [Function.comp_def,Real.zero_rpow (by norm_num: (1/4:ℝ)≠0)] at ht
    unfold diskFourthNorm
    simpa only [show (4:ℝ)=((4:ℕ):ℝ) by norm_num,Real.rpow_natCast] using ht
  have hL1:Tendsto (fun n=>∫z in ball c (2*R),|Δ (u n) z|) atTop (𝓝 0):=by
    have h:= (hFourth.comp hshift.tendsto_atTop).mul_const ((volume.real (ball c (2*R)))^(3/4:ℝ))
    refine squeeze_zero (g:=fun n=>diskFourthNorm (Δ (u n)) c (2*R)*
      (volume.real (ball c (2*R)))^(3/4:ℝ))
      (fun _=>setIntegral_nonneg measurableSet_ball (fun _ _=>abs_nonneg _))
      (fun n=>disk_abs_integral_le_fourth (laplacian_continuous (hq (shift n))) Subset.rfl) ?_
    simpa only [u,Function.comp_def,zero_mul] using h
  obtain ⟨ψ,hψ,h,_,hh,hlimh⟩:=radialSmoothMean_local_signed_harmonic_subseq hR hM c u
    (fun n=>(hq (shift n)).contDiffOn) hmass hL1
  have hAgree:EqOn v h (ball c (R/2)):=by
    intro x hx
    have hxR:x∈ball c R:=ball_subset_ball (by linarith) hx
    have hx₂:x∈closedBall c (2*R):=ball_subset_closedBall (ball_subset_ball (by linarith) hx)
    have hqAt:Tendsto (fun n=>u (ψ n) x) atTop (𝓝 (v x)):=
      (hlim.tendsto_at hx₂).comp ((hshift.comp hψ).tendsto_atTop)
    have hhAt:=hlimh.tendsto_at (ball_subset_closedBall hx)
    let K:ℝ:=2*Real.sqrt surfaceMass*R/surfaceMass*
      (volume.real (ball c (2*R)))^(1/4:ℝ)
    have herr:Tendsto (fun n=>u (ψ n) x-radialSmoothMean R (u (ψ n)) x) atTop (𝓝 0):=by
      rw [tendsto_zero_iff_abs_tendsto_zero]
      refine squeeze_zero (g:=fun n=>K*diskFourthNorm (Δ (u (ψ n))) c (2*R))
        (fun _=>abs_nonneg _) (fun n=>radialSmoothMean_signed_error
          (hq (shift (ψ n))) hR c hxR) ?_
      simpa only [u,Function.comp_def,mul_zero] using
        (hFourth.comp ((hshift.comp hψ).tendsto_atTop)).const_mul K
    have hzero:v x-h x=0:=tendsto_nhds_unique (hqAt.sub hhAt) herr
    linarith
  intro x hx
  have heq:v=ᶠ[𝓝 x] h:=by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact hAgree hy
  exact (harmonicAt_congr_nhds heq).2 (hh x hx)

/-- Compact-local uniform convergence and vanishing actual fourth
Laplacian moments on compact subsets of an open set imply a harmonic
limit there. Each point uses one genuine interior disk. -/
theorem harmonicOnNhd_of_compact_uniform_fourth_source_zero {U:Set Plane}(hU:IsOpen U)
    (q:ℕ→Plane→ℝ)(v:Plane→ℝ)(hq:∀n,ContDiff ℝ ∞ (q n))
    (hv:ContinuousOn v U)
    (hlim:∀K:Set Plane,IsCompact K→K⊆U→TendstoUniformlyOn q v atTop K)
    (hsource:∀K:Set Plane,IsCompact K→K⊆U→
      Tendsto (fun n=>∫z in K,|Δ (q n) z|^(4:ℕ)) atTop (𝓝 0)):
    InnerProductSpace.HarmonicOnNhd v U:=by
  intro x hx
  obtain ⟨r,hr,hrU⟩:=Metric.isOpen_iff.mp hU x hx
  let R:=r/4
  have hR:0<R:=by positivity
  let K:=closedBall x (2*R)
  have hKU:K⊆U:=(closedBall_subset_ball (by dsimp [R];linarith)).trans hrU
  have hKc:IsCompact K:=isCompact_closedBall _ _
  have hsourceB:Tendsto (fun n=>∫z in ball x (2*R),|Δ (q n) z|^(4:ℕ)) atTop (𝓝 0):=by
    refine squeeze_zero (g:=fun n=>∫z in K,|Δ (q n) z|^(4:ℕ))
      (fun _=>setIntegral_nonneg measurableSet_ball (fun _ _=>pow_nonneg (abs_nonneg _) _))
      (fun n=>?_ ) (hsource K hKc hKU)
    have hI:IntegrableOn (fun z=>|Δ (q n) z|^(4:ℕ)) K:=
      ((laplacian_continuous (hq n)).abs.pow 4).continuousOn.integrableOn_compact hKc
    exact setIntegral_mono_set hI (Eventually.of_forall fun _=>pow_nonneg (abs_nonneg _) _)
      (Eventually.of_forall ball_subset_closedBall)
  exact (harmonicOnNhd_of_uniform_disk_fourth_source_zero hR x q v hq (hv.mono hKU)
    (hlim K hKc hKU) hsourceB) x (mem_ball_self (by positivity))

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
