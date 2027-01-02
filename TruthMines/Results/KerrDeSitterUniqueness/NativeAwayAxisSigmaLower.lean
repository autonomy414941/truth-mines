/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeAwayAxisQSource
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskPositivePotentialMean
import Mathlib.Tactic

/-! True local superharmonic mean bounds for the physical conformal
logarithm q give its lower bound up to the horizons. The already
proved uniform axial radius upper bound then yields the uniform
lower bound on sigma away from the polar rods. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Function MeasureTheory
open scoped Topology ContDiff BigOperators Laplacian
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

private theorem physicalQ_abs_le_density (S:Space)(T:GlobalTwist S)(z:E₂):
    |physicalCoord S T 2 z|≤compactnessInteriorDensity S T (physicalTargetPoint S z):=by
  let A:=actualTargetBackground S T
  let w:=physicalTargetPoint S z
  have hG:0≤conformalDot S.μ A.p A.p w:=by
    unfold conformalDot
    exact add_nonneg (mul_nonneg (sq_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
  have hV:0≤targetPotential A w:=mul_nonneg S.Λ_pos.le (Real.exp_pos _).le
  have hB:0≤∑i:Fin 2,(targetB S.μ A i w)^2:=Finset.sum_nonneg fun _ _=>sq_nonneg _
  change |A.q w|≤_
  unfold compactnessInteriorDensity
  linarith [abs_nonneg (A.p w)]

theorem nativeInterior_Q_disk_mass {Λ J δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδ':δ<Real.pi/2):
    ∃ R>0,∃ M≥0, R≤δ/8 ∧
      ∀ (S:Space)(T:GlobalTwist S)(c:E₂),S.Λ=Λ→T.J=J→
        c 0∈Icc δ (S.μ*Real.pi-δ)→c 1∈Icc δ (Real.pi-δ)→
        ball c (4*R)⊆interiorDomain2 S ∧
        let q:=physicalCoord S T 2
        ContDiffOn ℝ ∞ q (ball c (4*R)) ∧
        IntegrableOn (fun z=>|q z|) (ball c (3*R)) ∧
        (∫ z in ball c (3*R),|q z|)≤M:=by
  obtain ⟨R,hR,M,hM,hsmall,H⟩:=nativeInterior_density_disk_bounds hΛ hJ hδ hδ'
  refine ⟨R,hR,M,hM,hsmall,?_⟩
  intro S T c hS hT hc0 hc1
  obtain ⟨hU,hi,hm⟩:=H S T c hS hT hc0 hc1
  let q:=physicalCoord S T 2
  have hs:ContDiffOn ℝ ∞ q (ball c (4*R)):=(physicalCoord_smoothOn S T 2).mono hU
  have hcl:closedBall c (3*R)⊆ball c (4*R):=closedBall_subset_ball (by linarith)
  have hIq:IntegrableOn (fun z=>|q z|) (ball c (3*R)):=
    ((hs.continuousOn.abs.mono hcl).integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hqB:(∫ z in ball c (3*R),|q z|)≤M:=(setIntegral_mono_on hIq hi measurableSet_ball
    (fun z _=>physicalQ_abs_le_density S T z)).trans hm
  exact ⟨hU,hs,hIq,hqB⟩

/-- The direct lower estimate from the existing signed local
superharmonic disk-mean theorem and the ordinary absolute mass. -/
private theorem q_center_lower_of_mass {q:E₂→ℝ}{c:E₂}{r R M:ℝ}
    (hr:0<r)(hrR:r<R)(_hM:0≤M)(hs:ContDiffOn ℝ ∞ q (ball c R))
    (hn:∀z∈ball c r,Δ q z≤0)
    (hi:IntegrableOn (fun z=>|q z|) (ball c r))
    (hB:(∫z in ball c r,|q z|)≤M):
    -(M/((surfaceMass/2)*r^2))≤q c:=by
  have hMean:=superharmonic_disk_mean_le_center hr hrR hs hn
  have hI:IntegrableOn q (ball c r):=
    ((hs.continuousOn.mono (closedBall_subset_ball hrR)).integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hL: -M≤∫ z in ball c r,q z:=by
    have H: -(∫ z in ball c r,|q z|)≤∫ z in ball c r,q z:=by
      rw [←integral_neg]
      exact setIntegral_mono_on hi.neg hI measurableSet_ball (fun z _=>by linarith [neg_le_abs (q z)])
    linarith
  have hm:0<(surfaceMass/2)*r^2:=by have H:=surfaceMass_pos;positivity
  rw [←neg_div,div_le_iff₀ hm]
  linarith

theorem nativeInterior_Q_lower {Λ J δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδ':δ<Real.pi/2):
    ∃ C≥0,∀ (S:Space)(T:GlobalTwist S)(c:E₂),S.Λ=Λ→T.J=J→
      c 0∈Icc δ (S.μ*Real.pi-δ)→c 1∈Icc δ (Real.pi-δ)→
      -C≤physicalCoord S T 2 c:=by
  obtain ⟨R,hR,M,hM,hRδ,H⟩:=nativeInterior_Q_disk_mass hΛ hJ hδ hδ'
  refine ⟨M/((surfaceMass/2)*R^2),by have H:=surfaceMass_pos;positivity,?_⟩
  intro S T c hΛS hJT hc0 hc1
  obtain ⟨hU,hs,hi,hM0⟩:=H S T c hΛS hJT hc0 hc1
  let q:=physicalCoord S T 2
  have hb:ball c R⊆ball c (3*R):=ball_subset_ball (by linarith)
  have hneg(z:E₂)(hz:z∈ball c R):Δ q z≤0:=by
    have hz':z∈interiorDomain2 S:=hU (ball_subset_ball (by linarith) hz)
    have hv:0<S.V (physicalTargetPoint S z):=V_pos S (physicalTargetPoint_mem_exterior S hz')
    exact neg_nonneg.mp (physicalQ_laplacian_bound S T (by rw [hJT];exact hJ) hz'
      (sq_pos_of_pos hv) le_rfl).1
  have hMass:(∫z in ball c R,|q z|)≤M:=
    (setIntegral_mono_set hi (Eventually.of_forall fun z=>abs_nonneg (q z))
      hb.eventuallySubset).trans hM0
  exact q_center_lower_of_mass hR (by linarith) hM hs hneg (hi.mono_set hb) hMass

theorem nativeOpenHorizon_Q_lower_local {Λ J δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδ':δ<Real.pi/2):
    ∃ R>0,∃ C≥0,∀ (S:Space)(T:GlobalTwist S)(right:Bool)(c:ℝ),
      S.Λ=Λ→T.J=J→c∈Icc δ (Real.pi-δ)→
      ∀z∈ball (0:E₂) R,-C≤nativeOpenHorizonQ S T right c z:=by
  obtain ⟨R,hR,M,hM,H⟩:=nativeOpenHorizon_disk_bounds_local hΛ hJ hδ hδ'
  refine ⟨R,hR,M/((surfaceMass/2)*R^2),by have H:=surfaceMass_pos;positivity,?_⟩
  intro S T right c hΛS hJT hc z hz
  obtain ⟨_,hqs,hqneg,_,hIq,_,_,hqMass,_,_⟩:=H S T right c hΛS hJT hc
  let q:=nativeOpenHorizonQ S T right c
  have hsub:ball z R⊆ball (0:E₂) (3*R):=by
    intro w hw
    rw [mem_ball] at *
    linarith [dist_triangle w z (0:E₂)]
  have hsub':ball z (2*R)⊆ball (0:E₂) (4*R):=by
    intro w hw
    rw [mem_ball] at *
    linarith [dist_triangle w z (0:E₂)]
  have hMass:(∫w in ball z R,|q w|)≤M:=
    (setIntegral_mono_set hIq (Eventually.of_forall fun w=>abs_nonneg (q w))
      hsub.eventuallySubset).trans hqMass
  exact q_center_lower_of_mass hR (by linarith) hM (hqs.mono hsub')
    (fun w hw=>hqneg w (hsub hw)) (hIq.mono_set hsub) hMass

theorem fixedSpin_awayAxis_Q_lower {Λ J δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδ':δ<Real.pi/2):
    ∃ C≥0,∀ (S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      ∀p∈Icc 0 Real.pi ×ˢ Icc δ (Real.pi-δ),-C≤(actualTargetBackground S T).q p:=by
  obtain ⟨R,hR,L,hL,HL⟩:=nativeOpenHorizon_Q_lower_local hΛ hJ hδ hδ'
  let b:=min δ (R/2)
  have hb:0<b:=lt_min hδ (by positivity)
  have hbδ:b≤δ:=min_le_left _ _
  have hbR:b≤R/2:=min_le_right _ _
  obtain ⟨U,hU,HU⟩:=nativeInterior_Q_lower hΛ hJ hb (hbδ.trans_lt hδ')
  let C:=max L U
  refine ⟨C,hL.trans (le_max_left _ _),?_⟩
  intro S T hS hT p hp
  let right:=nativeNearestHorizonRight p.1
  let d:=nativeOpenHorizonInwardDistance S right p.1
  have hd:0≤d:=nativeOpenHorizonInwardDistance_nonneg S right hp.1
  by_cases h:b≤d
  · let w:=physicalPointOfOrbit S p
    have hdist:=nativeNearestHorizonInward_le S p.1
    have hx:w 0∈Icc b (S.μ*Real.pi-b):=by
      change S.μ*p.1∈_
      exact ⟨h.trans hdist.1,by dsimp [d,right] at h; nlinarith only [h,hdist.2]⟩
    have hy:w 1∈Icc b (Real.pi-b):=by
      change p.2∈_
      exact ⟨hbδ.trans hp.2.1,by linarith [hp.2.2]⟩
    have H0:=HU S T w hS hT hx hy
    have he:physicalCoord S T 2 w=(actualTargetBackground S T).q p:=by
      change (actualTargetBackground S T).q (physicalTargetPoint S w)=_
      rw [show physicalTargetPoint S w=p from physicalTargetPoint_ofOrbit S p]
    rw [he] at H0
    exact (neg_le_neg (le_max_right L U)).trans H0
  · have hdb:d<b:=lt_of_not_ge h
    let z:=microscopicEuclidean (d,0)
    have hz:z∈ball (0:E₂) R:=by
      have H:=microscopicEuclidean_norm_le (d,0)
      simp only [abs_zero,add_zero,abs_of_nonneg hd] at H
      rw [mem_ball,dist_zero_right]
      exact H.trans_lt (by linarith)
    have H0:=HL S T right p.2 hS hT hp.2 z hz
    have he:nativeOpenHorizonQ S T right p.2 z=(actualTargetBackground S T).q p:=by
      change (actualTargetBackground S T).q (horizonOrbit S right (d,p.2+0))=_
      rw [add_zero]
      exact congrArg (actualTargetBackground S T).q (nativeOpenHorizonInwardDistance_eq S right p.1 p.2)
    rw [he] at H0
    exact (neg_le_neg (le_max_left L U)).trans H0

theorem fixedSpin_awayAxis_sigma_lower {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδ':δ<Real.pi/2):
    ∃ C≥0,∀ (S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀p∈Icc 0 Real.pi ×ˢ Icc δ (Real.pi-δ),-C≤S.a p:=by
  obtain ⟨L,hL,HL⟩:=fixedSpin_awayAxis_Q_lower hΛ hJ hδ hδ'
  obtain ⟨U,hU,HU⟩:=fixedSpin_awayAxis_axial_bounds (A:=A) hΛ hJ hδ hδ'
  let P:=Real.log (max U 1)
  have hP:0≤P:=Real.log_nonneg (le_max_right _ _)
  refine ⟨L+P,add_nonneg hL hP,?_⟩
  intro S T hS hT hLeft hRight p hp
  have hY:p.2∈Ioo 0 Real.pi:=⟨hδ.trans_le hp.2.1,by linarith [hp.2.2]⟩
  have hv:0<S.V p:=mul_pos (Real.sin_pos_of_pos_of_lt_pi hY.1 hY.2) (vProfile_pos S _)
  have hU':=(HU S T hS hT hLeft hRight p hp).2
  have hP':Real.log (S.V p)≤P:=Real.log_le_log hv (hU'.trans (le_max_left _ _))
  have H:=HL S T hS hT p hp
  have he:(actualTargetBackground S T).q p=S.a p+Real.log (S.V p):=
    congrFun (nativeRegularFields_conformalLogField S T) p
  rw [he] at H
  linarith

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
