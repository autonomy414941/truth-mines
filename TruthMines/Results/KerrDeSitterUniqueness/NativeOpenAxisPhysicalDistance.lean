/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisDistancePotential
import all TruthMines.Results.KerrDeSitterUniqueness.NativeAxisSuperharmonic
import all TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisNormalDensity

/-! # Actual ordinary-axis physical distance estimate (5.6)

The three local distance estimates in the genuine ordinary-axis chart
give the original physical orbit expression. The flat distance to
the four rods is no larger than the chosen inward axis distance.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Function Filter
open scoped ContDiff ENNReal NNReal Laplacian BigOperators
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The true physical-coordinate estimate near an ordinary axis, with
both the chosen inward axis distance and the literal flat distance
to the four rods. No coverage of horizon or remote regions is claimed. -/
theorem nativeOpenAxis_physical_distance_estimate {Λ J A r0 δ B Mmax:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)
    (hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hMmax:0≤Mmax):
    ∃ρ>0,ρ≤(r0/2048)/16∧∃K≥0,∀(S:Space)(T:GlobalTwist S)(north:Bool)(c:ℝ),
      nativeOpenAxisAdmissible Λ J A r0 δ B Mmax S T c →
      ∀d_axis∈Ioo (0:ℝ) ρ,
      let z:=microscopicEuclidean (0,d_axis)
      let q:=nativeOpenAxisChart S north c z
      let A₀:=actualTargetBackground S T
      let s:=min (min (S.μ*q.1) (S.μ*(Real.pi-q.1))) (min q.2 (Real.pi-q.2))
      let F:=Real.sqrt (2*targetPotential A₀ q)+
        Real.sqrt (∑i:Fin 2,(d S.μ i A₀.p q)^2)+
        Real.sqrt (targetTwistEnergy S.μ A₀ q)+
        Real.sqrt (∑i:Fin 2,(d S.μ i (fun w=>Real.log (A₀.ρ w)) q)^2)
      q∈Exterior∧d_axis*F≤K∧s*F≤K :=by
  obtain ⟨rQ,hrQ,hrQr,Q,hQ,HQ⟩:=nativeOpenAxis_halfPlane_distance_potential_bound
    (A:=A) hΛ hJ hr hry hrδ hδ hδπ hB hMmax
  obtain ⟨rE,hrE,hrEr,E,hE,HE⟩:=nativeOpenAxis_halfPlane_distance_energy_bound
    (A:=A) hΛ hJ hr hry hrδ hδ hδπ hB hMmax
  obtain ⟨rG,hrG,hrGr,G,hG,HG⟩:=nativeOpenAxis_normalized_density_distance_log_gradient_bound
    (A:=A) hΛ hJ hr hry hrδ hδ hδπ hB hMmax
  let ρ:=min (min rQ rE) rG
  have hρ:0<ρ:=lt_min (lt_min hrQ hrE) hrG
  have hρQ:ρ≤rQ:=(min_le_left _ _).trans (min_le_left _ _)
  have hρE:ρ≤rE:=(min_le_left _ _).trans (min_le_right _ _)
  have hρG:ρ≤rG:=min_le_right _ _
  have hρr:ρ≤(r0/2048)/16:=hρQ.trans hrQr
  let K:=Real.sqrt Q+2*E+G
  refine ⟨ρ,hρ,hρr,K,by positivity,?_⟩
  intro S T north c hpar d_axis hd z q A₀ s F
  have hz0:z 0=0:=rfl
  have hz1:z 1=d_axis:=rfl
  have hzn:‖z‖≤d_axis:=by
    simpa only [abs_zero,zero_add,abs_of_pos hd.1] using microscopicEuclidean_norm_le ((0,d_axis):OrbitPlane)
  have hzQ:z∈ball (0:E₂) rQ:=mem_ball_zero_iff.mpr (hzn.trans_lt (hd.2.trans_le hρQ))
  have hzE:z∈ball (0:E₂) rE:=mem_ball_zero_iff.mpr (hzn.trans_lt (hd.2.trans_le hρE))
  have hdπ:d_axis<Real.pi:=by linarith [hd.2,hρr,hry,Real.pi_pos]
  have hqcoord:q=(c/S.μ,if north then d_axis else Real.pi-d_axis):=by
    change nativeOpenAxisChart S north c z=_
    rw [nativeOpenAxisChart_coords,hz0,hz1,add_zero]
  have hq:q∈Exterior:=by
    rw [hqcoord]
    have hc0:0<c:=by linarith [hpar.2.2.2.2.2.1,hr]
    have hc1:c<S.μ*Real.pi:=by linarith [hpar.2.2.2.2.2.2.1,hr]
    refine ⟨⟨div_pos hc0 S.μ_pos,(div_lt_iff₀ S.μ_pos).mpr (by simpa only [mul_comm] using hc1)⟩,?_⟩
    cases north <;> simp <;> constructor <;> linarith [hdπ,hd.1]
  have hz:z∈nativeOpenAxisHalfPlaneDomain S north c:=hq
  have hs:0≤s:=by
    change 0≤min (min (S.μ*q.1) (S.μ*(Real.pi-q.1))) (min q.2 (Real.pi-q.2))
    exact le_min (le_min (mul_nonneg S.μ_pos.le hq.1.1.le)
      (mul_nonneg S.μ_pos.le (sub_nonneg.mpr hq.1.2.le)))
      (le_min hq.2.1.le (sub_nonneg.mpr hq.2.2.le))
  have hsD:s≤d_axis:=by
    have H:s≤min q.2 (Real.pi-q.2):=min_le_right _ _
    rw [hqcoord] at H
    cases north
    · exact H.trans (by simp)
    · exact H.trans (by simp)
  let P:=∑i:Fin 2,(d S.μ i A₀.p q)^2
  let T₀:=targetTwistEnergy S.μ A₀ q
  let V:=2*targetPotential A₀ q
  let f:=∑i:Fin 2,(d S.μ i (fun w=>Real.log (A₀.ρ w)) q)^2
  have hP:0≤P:=Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hT:0≤T₀:=by unfold T₀;rw [targetTwistEnergy_eq_sum_B];exact Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hf:0≤f:=Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hV:0≤V:=by
    unfold V A₀
    rw [actualTargetPotential_eq]
    exact mul_nonneg (by norm_num) (mul_nonneg S.Λ_pos.le (Real.exp_nonneg _))
  have hQeq:nativeOpenAxisPhysicalPotential S north c z=V:=by
    unfold V A₀
    rw [actualTargetPotential_eq]
    change 2*S.Λ*Real.exp (2*S.a q)=2*(S.Λ*Real.exp (2*S.a q))
    ring
  have hQb:=HQ S T north c hpar z hzQ (by rw [hz1];exact hd.1)
  rw [hz1,hQeq] at hQb
  have hVB:d_axis*Real.sqrt V≤Real.sqrt Q:=by
    apply (Real.le_sqrt (mul_nonneg hd.1.le (Real.sqrt_nonneg _)) hQ).2
    rw [mul_pow,Real.sq_sqrt hV]
    exact hQb
  have hSys:=nativeOpenAxis_halfPlane_system S T north c hz
  let p:=A₀.p∘nativeOpenAxisChart S north c
  let Y:=A₀.Y∘nativeOpenAxisChart S north c
  have hEeq:hyperbolicEnergy p Y z=P+T₀:=by
    rw [hyperbolicEnergy,hSys.2.2.1,hSys.2.2.2.1,dot_eq_dsum]
    change (∑i:Fin 2,d S.μ i A₀.p q*d S.μ i A₀.p q)+T₀=P+T₀
    simp only [P,pow_two]
  have hEB:=HE S T north c hpar z hzE (by rw [hz1];exact hd.1)
  change z 1*Real.sqrt (hyperbolicEnergy p Y z)≤E at hEB
  rw [hz1,hEeq] at hEB
  have hPB:d_axis*Real.sqrt P≤E:=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hd.1.le).trans hEB
  have hTB:d_axis*Real.sqrt T₀≤E:=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hd.1.le).trans hEB
  let w:=microscopicEuclidean (d_axis,0)
  have hwN:‖w‖≤d_axis:=by
    simpa only [abs_zero,add_zero,abs_of_pos hd.1] using microscopicEuclidean_norm_le ((d_axis,0):OrbitPlane)
  have hw:w∈closedBall (0:E₂) rG:=by rw [mem_closedBall,dist_zero_right];exact hwN.trans (hd.2.le.trans hρG)
  have hw0:0<w 0:=hd.1
  have hswap:axisNormalSwap w=z:=by
    rw [axisNormalSwap_apply]
    rfl
  have hF:= (HG S T north c hpar w hw hw0).2
  rw [hswap] at hF
  let g:=fun w:OrbitPlane=>Real.log (A₀.ρ w)
  let u:=nativeOpenAxisAffine north c z
  have hq':physicalTargetPoint S u=q:=rfl
  have hρ:0<A₀.ρ q:=native_axis_rho_pos S T hq
  have hg:ContDiffAt ℝ ∞ g q:=(nativeRegularFields S T).rho_smooth.contDiffAt.log hρ.ne'
  have hgrad:‖fderiv ℝ (fun w=>Real.log (nativeCurrentDensity S (physicalTargetPoint S w))) u‖=Real.sqrt f:=by
    have heq:(fun w=>Real.log (nativeCurrentDensity S (physicalTargetPoint S w)))=physicalTargetScalar S g:=by
      rw [nativeCurrentDensity_eq S T]
      rfl
    rw [heq]
    have hh:‖fderiv ℝ (physicalTargetScalar S g) u‖^2=f:=by
      have hsq:=gradientMagnitude_sq_eq_gradSq (physicalTargetScalar S g) u
      change ‖fderiv ℝ (physicalTargetScalar S g) u‖^2=gradSq (physicalTargetScalar S g) u at hsq
      rw [hsq,gradSq]
      have hg':DifferentiableAt ℝ g (physicalTargetPoint S u):=by
        rw [hq']; exact hg.differentiableAt (by simp)
      simp_rw [physicalTargetScalar_partial S hg',hq']
      rfl
    rw [←hh,Real.sqrt_sq (norm_nonneg _)]
  have hfB:d_axis*Real.sqrt f≤G:=by
    change d_axis*‖fderiv ℝ (fun w=>Real.log (nativeCurrentDensity S (physicalTargetPoint S w))) u‖≤G at hF
    rwa [hgrad] at hF
  have hD:d_axis*F≤K:=by
    change d_axis*(Real.sqrt V+Real.sqrt P+Real.sqrt T₀+Real.sqrt f)≤_
    dsimp [K]
    linarith [hVB,hPB,hTB,hfB]
  have hF0:0≤F:=by dsimp [F];positivity
  exact ⟨hq,hD,(mul_le_mul_of_nonneg_right hsD hF0).trans hD⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
