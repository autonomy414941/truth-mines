/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeQuarterAngularMeridianEstimate
public import TruthMines.Results.KerrDeSitterUniqueness.NativeNearAngularAdaptiveCover
import Mathlib.Tactic

/-! # Actual near-axis Theorem D on the adaptive quarter patches

The uniform near-axis input theorem supplies the true angular oscillation
C d². The cutoff scale is selected below both actual absorption
thresholds, before the fields are chosen. Both genuine patch types
give the scaled kinetic bound K d⁴ on their closed half meridians
and the ordinary fourth derivative moment on the open meridian.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric
open scoped ENNReal ContDiff Topology Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

def NearAngularDLocal (S:Space)(T:GlobalTwist S)(i right north:Bool)
    (c d R K L4:ℝ):Prop:=
  let D:=angularMeridianBall i (1/2)
  let w:=quarterAngularPull (nearAngularLog S i right north c d R)
  (∀z∈closedBall (0:E₂) (1/2),(i=true→0≤z 0)→
    let p:=nearAngularOrbitMap S i right north c d (R/4) z
    0≤twistEnergy S T p ∧ (R/4)^2*twistEnergy S T p≤K*d^4) ∧
  IntegrableOn (fun z=>‖fderiv ℝ w z‖^4) D ∧ (∫z in D,‖fderiv ℝ w z‖^4)≤L4

private theorem quarterHorizon_section_moment_eq (f:E₂→ℝ):
    (fun z=>‖fderiv ℝ (quarterAngularPull (f∘radialSignedFlatProjection 0)∘staticRegularSection3) z‖^4)
      =ᵐ[volume.restrict (angularMeridianBall true (1/2))]
    fun z=>‖fderiv ℝ (quarterAngularPull f) z‖^4:=by
  filter_upwards [ae_restrict_mem (angularMeridianBall_measurable true _),
    ae_restrict_of_ae (euclidean_coordinate_ae_ne_zero_all (0:Fin 2))] with z hz hn
  have hp:0<z 0:=lt_of_le_of_ne (hz.2 rfl) (Ne.symm hn)
  have ho:IsOpen {x:E₂|0<x 0}:=isOpen_lt continuous_const (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2)).continuous
  have H:(quarterAngularPull (f∘radialSignedFlatProjection 0)∘staticRegularSection3)
      =ᶠ[𝓝 z]quarterAngularPull f:=by
    filter_upwards [ho.mem_nhds hp] with x hx
    rw [quarterAngularPull_horizon_projection]
    change quarterAngularPull f (radialSignedFlatProjection 0 (staticRegularSection3 x))=_
    rw [staticRegularSection3_flatProjection_eq x hx.le]
  rw [H.fderiv_eq]

theorem fixedSpin_nearAngular_D_local {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2):
    ∃dmax>0,2*dmax≤min δ (1/4) ∧ ∃K≥0,∃L4≥0,
      ∀(S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
        S.horizonAreaLeft≤A→S.horizonAreaRight≤A→∀i right north:Bool,∀c d R:ℝ,
          0<d→d≤dmax→0<R→R≤d/8→
          (i=true → c=0 ∧ R<S.μ*Real.pi)→
          (i=false → right=false ∧ 2*R≤c ∧ c+2*R≤S.μ*Real.pi)→
          NearAngularDLocal S T i right north c d R K L4:=by
  obtain ⟨d0,hd0,hd0cap,m,hm,U,hU,C,hC,Nb,hNb,NQ,hNQ,H⟩:=
    fixedSpin_nearAngular_flat_inputs (A:=A) hΛ hJ hδ hδπ
  obtain ⟨κ,hκ,hker⟩:=radialSignedFlatProjection_kernel_bounds 0
  obtain ⟨εI,hεI,KI,hKI,LI,hLI,HI⟩:=quarterAngular_meridian_estimate hm
    (planar_unitAngular_coupledEstimate (M:=NQ/4) (NB:=Nb/64) (by positivity) (by positivity) hU hm)
  obtain ⟨εH,hεH,KH,hKH,LH,hLH,HH⟩:=quarterAngular_meridian_estimate hm
    (projected_unitAngular_coupledEstimate (p:=1) (projection:=radialSignedFlatProjection 0)
      (M:=NQ/4) (NB:=Nb/64) (by norm_num) (radialSignedFlatProjection_measurable 0)
      hκ.le (by positivity) (by positivity) hU hm hker)
  let εcap:=min εI εH
  have hεcap:0<εcap:=lt_min hεI hεH
  let dmax:=min d0 (Real.sqrt (εcap/(C+1)))
  have hdmax:0<dmax:=by dsimp[dmax];positivity
  have hdmaxcap:2*dmax≤min δ (1/4):=
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans hd0cap
  let K:=max KI KH*C^2
  let L4:=max LI LH
  have hK:0≤K:=by dsimp[K];exact mul_nonneg (hKI.trans (le_max_left _ _)) (sq_nonneg _)
  have hL4:0≤L4:=hLI.trans (le_max_left _ _)
  refine ⟨dmax,hdmax,hdmaxcap,K,hK,L4,hL4,?_⟩
  intro S T hS hT hL hR i right north c d R hd hdm hR0 hRd hH hI
  have Hmax:2*d≤1/4:=(mul_le_mul_of_nonneg_left hdm (by norm_num:0≤(2:ℝ))).trans
    (hdmaxcap.trans (min_le_right _ _))
  have hd8:d≤1/8:=by linarith only [Hmax]
  have hε:C*d^2≤εcap:=by
    have hh:=pow_le_pow_left₀ hd.le (hdm.trans (min_le_right _ _)) 2
    rw [Real.sq_sqrt (by positivity)] at hh
    have HH: d^2*(C+1)≤εcap:=(le_div_iff₀ (by positivity)).1 hh
    nlinarith only [HH,sq_nonneg d]
  have hε0:0≤C*d^2:=by positivity
  have HF:=H S T hS hT hL hR i right north c d R hd (hdm.trans (min_le_left _ _)) hR0 hRd
    (fun h=>(hH h).2) (fun h=>(hI h).2)
  cases i with
  | false=>
    have hr: right=false:=(hI rfl).1
    subst right
    have hcp:R<c:=by linarith [(hI rfl).2.1]
    have hcp':c+R<S.μ*Real.pi:=by linarith [(hI rfl).2.2]
    have HQ:=HF.interior_quarter hd hd8 hR0 hRd hcp hcp' hm
    have Hsec:∀z∈closedBall (0:E₂) (1/2),(false=true→0≤z 0)→
        (ContinuousLinearMap.id ℝ E₂) z∈closedBall (0:E₂) (1/2) ∧
          (id:E₂→E₂) ((ContinuousLinearMap.id ℝ E₂) z)=z:=by
      intro z hz _;exact ⟨hz,rfl⟩
    obtain ⟨hTkin,hMI,hMM⟩:=HI false (ContinuousLinearMap.id ℝ E₂)
      (ContinuousLinearMap.norm_id_le (𝕜:=ℝ)) Hsec _ _ _ _ _ _ _ _ (d^2) (Real.log d) (C*d^2)
      (sq_pos_of_pos hd) hε0 (hε.trans (min_le_left _ _)) HQ
    refine ⟨?_,?_,?_⟩
    · intro z hz hn
      have Hpt:=hTkin z hz hn
      change 0≤quarterAngularSource (fun y=>R^2*twistEnergy S T
        (nearAngularOrbitMap S false false north c d R y)) z ∧
        quarterAngularSource (fun y=>R^2*twistEnergy S T
          (nearAngularOrbitMap S false false north c d R y)) z≤KI*(C*d^2)^2 at Hpt
      rw [nearAngularQuarter_Tkin] at Hpt
      have hp:0<(R/4)^2:=by positivity
      have h0:=nonneg_of_mul_nonneg_right Hpt.1 hp
      refine ⟨h0,Hpt.2.trans ?_⟩
      calc
        KI*(C*d^2)^2=(KI*C^2)*d^4:=by ring
        _≤K*d^4:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg C)) (by positivity)
    · simpa [Function.comp_def] using hMI
    · exact (by simpa [Function.comp_def] using hMM : _≤LI).trans (le_max_left _ _)
  | true=>
    have hc:c=0:=(hH rfl).1
    subst c
    have HQ:=HF.horizon_quarter hd hd8 hR0 hRd (hH rfl).2 hm
    have Hsec:∀z∈closedBall (0:E₂) (1/2),(true=true→0≤z 0)→
        staticRegularSection3 z∈closedBall (0:E₃) (1/2) ∧ radialSignedFlatProjection 0 (staticRegularSection3 z)=z:=by
      intro z hz hn
      exact ⟨mem_closedBall_zero_iff.mpr (by rw [staticRegularSection3_norm];exact mem_closedBall_zero_iff.mp hz),staticRegularSection3_flatProjection_eq z (hn rfl)⟩
    obtain ⟨hTkin,hMI,hMM⟩:=HH true staticRegularSection3 staticRegularSection3_opNorm_le_one Hsec
      _ _ _ _ _ _ _ _ (d^2) (Real.log d) (C*d^2) (sq_pos_of_pos hd)
      hε0 (hε.trans (min_le_right _ _)) HQ
    have E(z:E₂)(hz:0≤z 0):
        quarterAngularSource (fun y:E₃=>R^2*twistEnergy S T
          (nearAngularOrbitMap S true right north 0 d R (radialSignedFlatProjection 0 y)))
          (staticRegularSection3 z)=
        (R/4)^2*twistEnergy S T (nearAngularOrbitMap S true right north 0 d (R/4) z):=by
      change (quarterAngularSource ((fun y:E₂=>R^2*twistEnergy S T
        (nearAngularOrbitMap S true right north 0 d R y))∘radialSignedFlatProjection 0))
        (staticRegularSection3 z)=_
      rw [quarterAngularSource_horizon_projection]
      change quarterAngularSource _ (radialSignedFlatProjection 0 (staticRegularSection3 z))=_
      rw [staticRegularSection3_flatProjection_eq z hz,nearAngularQuarter_Tkin]
    refine ⟨?_,hMI.congr (quarterHorizon_section_moment_eq _),?_⟩
    · intro z hz hn
      have Hpt:=hTkin z hz hn
      rw [E z (hn rfl)] at Hpt
      have hp:0<(R/4)^2:=by positivity
      refine ⟨nonneg_of_mul_nonneg_right Hpt.1 hp,Hpt.2.trans ?_⟩
      calc
        KH*(C*d^2)^2=(KH*C^2)*d^4:=by ring
        _≤K*d^4:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg C)) (by positivity)
    · rw [←integral_congr_ae (quarterHorizon_section_moment_eq (nearAngularLog S true right north 0 d R))]
      exact hMM.trans (le_max_right _ _)

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
