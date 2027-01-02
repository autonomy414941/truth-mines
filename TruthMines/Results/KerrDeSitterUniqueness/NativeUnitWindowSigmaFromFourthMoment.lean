/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualAxialHolderComplete
public import TruthMines.Results.KerrDeSitterUniqueness.NativeUnitWindowStage0Moments
public import TruthMines.Results.KerrDeSitterUniqueness.NativeAwayAxisSigmaUpper
import all TruthMines.Results.KerrDeSitterUniqueness.NativeMicroscopicStripEquations
import Mathlib.Tactic

/-! # Actual full conformal value bound from the fourth axial moment

The established Stage-0 reflected physical moments, actual regular
axial and twist bounds, and the half-plane Green cancellation give
the conformal value bound on the closed orbit rectangle. The uniform
ordinary fourth moment of the actual axial gradient is the explicit
remaining input (Theorem F); it is not inferred here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff ENNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
open TruthMines.Results.KerrDeSitterUniqueness.SmoothAxisDivision

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- A real even reflected profile takes its value at some point of
the original closed orbit rectangle. -/
private theorem reflected_value_in_rectangle {f:OrbitPlane→ℝ}
    (h:IsReflectedEven2D f)(p:OrbitPlane):
    ∃q∈closedOrbitRect2,f p=f q:=by
  obtain ⟨x,hx,ex⟩:=reflected_fold (f:=fun x=>f (x,p.2))
    (fun x=>(h x p.2).1) (fun x=>(h x p.2).2.1) p.1
  obtain ⟨y,hy,ey⟩:=reflected_fold (f:=fun y=>f (x,y))
    (fun y=>(h x y).2.2.1) (fun y=>(h x y).2.2.2) p.2
  exact ⟨(x,y),⟨hx,hy⟩,ex.symm.trans ey.symm⟩

private theorem actual_twistEnergy_even_reflected (S:Space)(T:GlobalTwist S):
    IsReflectedEven2D (twistEnergy S T):=by
  have X:SignedPeriodic (fun p=>(compactnessTwistX S T p)^2) 1 1:=by
    simpa only [one_pow,neg_one_sq] using (twistX_signed S T).pow 2
  have Y:SignedPeriodic (fun p=>(compactnessTwistY S T p)^2) 1 1:=by
    simpa only [one_pow,neg_one_sq] using (twistY_signed S T).pow 2
  have H:SignedPeriodic (twistEnergy S T) 1 1:=by
    rw [funext (compactness_twist_energy S T)]
    exact X.add Y
  intro x y
  have HX:twistEnergy S T (-x,y)=twistEnergy S T (x,y):=by rw [H.signX,one_mul]
  have HY:twistEnergy S T (x,-y)=twistEnergy S T (x,y):=by rw [H.signY,one_mul]
  have HR:=H.px (-x,y)
  have HT:=H.py (x,-y)
  change twistEnergy S T (-x+2*Real.pi,y+0)=twistEnergy S T (-x,y) at HR
  change twistEnergy S T (x+0,-y+2*Real.pi)=twistEnergy S T (x,-y) at HT
  rw [add_zero,show -x+2*Real.pi=2*Real.pi-x by ring] at HR
  rw [add_zero,show -y+2*Real.pi=2*Real.pi-y by ring] at HT
  exact ⟨HX,HR.trans HX,HY,HT.trans HY⟩

private theorem halfDisk_subset_of_radius {r R:ℝ}(h:r≤R):
    flatUpperHalfDisk r⊆flatUpperHalfDisk R:=fun _ hz=>⟨ball_subset_ball h hz.1,hz.2⟩

private theorem native_sineRatio_signed_log_bound {R:ℝ}(hR:0<R)(hRπ:R<Real.pi):
    ∃B≥0,∀t∈Icc (-R) R,|Real.log (sineRatio t)|≤B:=by
  have hp(t:ℝ)(ht:t∈Icc (-R) R):0<sineRatio t:=by
    by_cases h:0≤t
    · exact sineRatio_pos ⟨h,ht.2.trans_lt hRπ⟩
    · rw [←sineRatio_even]
      exact sineRatio_pos ⟨by linarith,by linarith [ht.1]⟩
  have hc:ContinuousOn (fun t=>|Real.log (sineRatio t)|) (Icc (-R) R):=
    ((sineRatio_smooth.continuous.continuousOn.log (fun t ht=>(hp t ht).ne'))).abs
  obtain ⟨t,ht,hmax⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by linarith)) hc
  exact ⟨|Real.log (sineRatio t)|,abs_nonneg _,fun s hs=>hmax hs⟩

/-- Theorem G conditional on the physical fourth axial moment in
Theorem F. The input is uniform on the actual translated upper
half-disks, including centers at the physical horizons. The result
is the genuine full conformal bound, including both axes and all
corners; no modulus ceiling or higher derivative bound is used. -/
theorem fixedSpin_unitWindow_sigma_bound_of_fourth_axial_moment {Λ J A δ RF NF:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2)(hRF:0<RF)(hNF:0≤NF)
    (hF:∀(S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀(north:Bool)(c:ℝ),c∈Icc 0 (S.μ*Real.pi)→
      let f:=nativeUnitWindowAxialLog S north c
      let D:=flatUpperHalfDisk RF
      IntegrableOn (fun z=>‖fderiv ℝ f z‖^(4:ℝ)) D ∧
        (∫z in D,‖fderiv ℝ f z‖^(4:ℝ))≤NF):
    ∃C≥0,∀(S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀p∈closedOrbitRect2,|S.a p|≤C:=by
  obtain ⟨R0,hR0,hR0π,M,hM,Np,hNp,Hstage⟩:=
    fixedSpin_unitWindow_axis_stage0_moments_with_axialLog (A:=A) hΛ hJ hδ hδπ
  obtain ⟨B0,hB0,HB0⟩:=fixedSpin_regularLogV_uniform_bound (A:=A) hΛ hJ hδ hδπ
  obtain ⟨K,hK,HK⟩:=fixedSpin_actual_twist_cap (A:=A) hΛ hJ hδ hδπ
  obtain ⟨ε,hε,_Hfloor⟩:=fixedSpin_modulus_floor hΛ hJ
  let R:=min R0 (min RF (min (ε/8) (Real.pi/8)))
  have hR:0<R:=by dsimp [R];positivity
  have hRR0:R≤R0:=min_le_left _ _
  have hRRF:R≤RF:=(min_le_right _ _).trans (min_le_left _ _)
  have hR8:R≤Real.pi/8:=(min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))
  have hRπ:2*R<Real.pi:=by linarith [Real.pi_pos]
  obtain ⟨Bs,hBs,HBs⟩:=native_sineRatio_signed_log_bound hR (by linarith [Real.pi_pos])
  let B:=B0+Bs
  let D:=flatUpperHalfDisk R
  let Nt:=K^(3/2:ℝ)*(volume:Measure E₂).real D
  have hNt:0≤Nt:=by dsimp [Nt];positivity
  obtain ⟨C,hC,HC⟩:=nativeUnitWindow_axis_sigma_bound hR hRπ
    (B:=B) (M:=M) (Nv:=NF) (Nt:=Nt) (Np:=Np) (by dsimp [B];positivity)
    hM hNF hNt hNp
  have hlocal(S:Space)(T:GlobalTwist S)(hS:S.Λ=Λ)(hT:T.J=J)
      (hAl:S.horizonAreaLeft≤A)(hAr:S.horizonAreaRight≤A)
      (north:Bool)(c:ℝ)(hc:c∈Icc 0 (S.μ*Real.pi)):
      ∀z∈ball (0:E₂) (R/8),0≤z 1→|nativeOpenAxisReflectedSigma S north c z|≤C:=by
    let v:=nativeUnitWindowAxialLog S north c
    let σ:=nativeOpenAxisReflectedSigma S north c
    let Q:=nativeUnitWindowPotential S north c
    let Tkin:=nativeUnitWindowTwistEnergy S T north c
    obtain ⟨hwI,hwM,hQI,hQM,_,_⟩:=Hstage S T hS hT hAl hAr north c hc
    obtain ⟨hgradI,hgradM⟩:=hF S T hS hT hAl hAr north c hc
    have hDsub:D⊆flatUpperHalfDisk R0:=halfDisk_subset_of_radius hRR0
    have hDsubF:D⊆flatUpperHalfDisk RF:=halfDisk_subset_of_radius hRRF
    have hw:(∫z in D,z 1*|σ z+v z|)≤M:=by
      change (∫z in D,z 1*|nativeUnitWindowSigmaSum S north c z|)≤M
      refine (setIntegral_mono_set hwI ?_ hDsub.eventuallySubset).trans hwM
      filter_upwards [ae_restrict_mem (flatUpperHalfDisk_measurable R0)] with z hz
      exact mul_nonneg hz.2.le (abs_nonneg _)
    have hQ:(∫z in D,Q z^(3/2:ℝ))≤Np:=
      (setIntegral_mono_set hQI (Eventually.of_forall fun z=>Real.rpow_nonneg
        (nativeUnitWindowPotential_pos S north c z).le _) hDsub.eventuallySubset).trans hQM
    have hgrad:(∫z in D,‖fderiv ℝ v z‖^(4:ℝ))≤NF:=
      (setIntegral_mono_set hgradI (Eventually.of_forall fun z=>Real.rpow_nonneg
        (norm_nonneg _) _) hDsubF.eventuallySubset).trans hgradM
    have hv(z:E₂)(hz:z∈closedBall (0:E₂) R):|v z|≤B:=by
      let p:=nativeOpenAxisChart S north c z
      obtain ⟨q,hq,he⟩:=reflected_value_in_rectangle (regularLogV_reflected S) p
      have hv0:|regularLogV S p|≤B0:=by rw [he];exact HB0 S T hS hT hAl hAr q hq
      have hz1:|z 1|≤R:=(by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z (1:Fin 2) : |z 1|≤‖z‖).trans
        (by simpa only [mem_closedBall,dist_zero_right] using hz)
      have hsin:=HBs (z 1) (abs_le.mp hz1)
      change |regularLogV S p+Real.log (sineRatio (z 1))|≤B
      exact (abs_add_le _ _).trans (add_le_add hv0 hsin)
    have hT0(z:E₂):0≤Tkin z:=nativeUnitWindowTwistEnergy_nonneg S T north c z
    have hTK(z:E₂):Tkin z≤K:=by
      let p:=nativeOpenAxisChart S north c z
      obtain ⟨q,hq,he⟩:=reflected_value_in_rectangle (actual_twistEnergy_even_reflected S T) p
      change twistEnergy S T p≤K
      rw [he]
      exact HK S T hS hT hAl hAr q hq
    have hTi:IntegrableOn (fun z=>Tkin z^(3/2:ℝ)) D:=
      (((nativeUnitWindowTwistEnergy_smooth S T north c).continuous.rpow_const
        (fun _=>Or.inr (by norm_num))).continuousOn.integrableOn_compact
        (isCompact_closedBall (0:E₂) R)).mono_set (fun _ hz=>ball_subset_closedBall hz.1)
    have hConst:IntegrableOn (fun _ :E₂=>K^(3/2:ℝ)) D:=
      continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall (0:E₂) R)
        |>.mono_set (fun _ hz=>ball_subset_closedBall hz.1)
    have hTm:(∫z in D,Tkin z^(3/2:ℝ))≤Nt:=by
      calc
        _≤∫z in D,K^(3/2:ℝ):=setIntegral_mono_on hTi hConst
          (flatUpperHalfDisk_measurable R)
          (fun z _=>Real.rpow_le_rpow (hT0 z) (hTK z) (by norm_num))
        _=Nt:=by unfold Nt;rw [integral_const,smul_eq_mul,measureReal_restrict_apply_univ];ring
    exact HC S T north c hv hw hgrad hTm hQ
  let η:=R/16
  have hη:0<η:=by dsimp [η];positivity
  have hηπ:η<Real.pi/2:=by dsimp [η];linarith [Real.pi_pos]
  obtain ⟨Ca,hCa,HA⟩:=fixedSpin_awayAxis_sigma_bounds (A:=A) hΛ hJ hη hηπ
  refine ⟨max C Ca,hC.trans (le_max_left _ _),?_⟩
  intro S T hS hT hAl hAr p hp
  have hnear(north:Bool)(d:ℝ)(hd:0≤d)(hds:d≤η)
      (hy:p.2=(if north then d else Real.pi-d)) : |S.a p|≤C:=by
    let c:=S.μ*p.1
    let z:=microscopicEuclidean (0,d)
    have hc:c∈Icc 0 (S.μ*Real.pi):=
      ⟨mul_nonneg S.μ_pos.le hp.1.1,mul_le_mul_of_nonneg_left hp.1.2 S.μ_pos.le⟩
    have hn:‖z‖=d:=by
      apply (sq_eq_sq₀ (norm_nonneg _) hd).1
      rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
      change (0:ℝ)^2+d^2=d^2
      ring
    have hz:z∈ball (0:E₂) (R/8):=by
      rw [mem_ball,dist_zero_right,hn]
      dsimp [η] at hds
      linarith
    have he:nativeOpenAxisChart S north c z=p:=by
      rw [nativeOpenAxisChart_coords]
      apply Prod.ext
      · change (c+0)/S.μ=p.1
        dsimp [c]
        field_simp [S.μ_pos.ne']
        ring
      · exact hy.symm
    have H:=hlocal S T hS hT hAl hAr north c hc z hz hd
    change |S.a (nativeOpenAxisChart S north c z)|≤C at H
    rwa [he] at H
  by_cases h0:p.2≤η
  · exact (hnear true p.2 hp.2.1 h0 (by simp)).trans (le_max_left _ _)
  by_cases h1:Real.pi-η≤p.2
  · exact (hnear false (Real.pi-p.2) (by linarith [hp.2.2]) (by linarith)
      (by simp)).trans (le_max_left _ _)
  · exact (HA S T hS hT hAl hAr p ⟨hp.1,⟨le_of_not_ge h0,le_of_not_ge h1⟩⟩).trans
      (le_max_right _ _)

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
