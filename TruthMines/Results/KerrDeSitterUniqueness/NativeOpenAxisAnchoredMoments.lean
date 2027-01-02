/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeRectangleReferenceThreeHalvesBound
public import TruthMines.Results.KerrDeSitterUniqueness.NativeRectangleReferenceSqBound
public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisReferenceMeans
public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisRegularEnergy
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerScalarProductGeometry
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskWhitneyScaling
public import TruthMines.Core.Analysis.HolderSpaces.CompactExtension

/-! # Anchored ordinary-axis value moments on a fixed signed square

The actual positive reference disk lies inside a smaller signed
physical square. The true reference means fix the additive levels
of W, sigma and the regular lapse. Ordinary derivative moments
control the actual value moments by the product chart and the
existing positive-area reference estimates.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter MeasureTheory Function
open scoped Topology ContDiff
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def nativeOpenAxisPackedSquare (R:ℝ):Set E₂:=
  cornerPackedRect (-R/2) (R/2) (-R/2) (R/2)

private theorem nativeOpenAxisPackedSquare_subset_ball {R:ℝ}(hR:0<R):
    nativeOpenAxisPackedSquare R⊆ball (0:E₂) R:=by
  intro z hz
  have hx:|z 0|≤R/2:=abs_le.mpr ⟨by linarith [hz.1.1],hz.1.2⟩
  have hy:|z 1|≤R/2:=abs_le.mpr ⟨by linarith [hz.2.1],hz.2.2⟩
  have hx2:(z 0)^2≤(R/2)^2:=by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hy2:(z 1)^2≤(R/2)^2:=by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hy 2
  have H:‖z‖^2=(z 0)^2+(z 1)^2:=by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
    simp [Real.norm_eq_abs,sq_abs]
  rw [mem_ball,dist_zero_right]
  by_contra! h
  have hh: R^2≤‖z‖^2:=(sq_le_sq₀ hR.le (norm_nonneg _)).mpr h
  nlinarith only [H,hx2,hy2,hh,sq_pos_of_pos hR]

private theorem nativeOpenAxis_anchorDisk_subset_square {R:ℝ}(hR:0<R):
    closedBall (microscopicEuclidean (0,R/8)) (R/32)⊆nativeOpenAxisPackedSquare R:=by
  intro z hz
  let v:=microscopicEuclidean (0,R/8)
  have hn:‖z-v‖≤R/32:=by
    simpa only [mem_closedBall,dist_eq_norm] using (show z∈closedBall v (R/32) from hz)
  have hx:|z 0|≤R/32:=by
    have H:|z 0|≤‖z-v‖:=by
      simpa [v,microscopicEuclidean,PiLp.sub_apply,Real.norm_eq_abs] using PiLp.norm_apply_le (z-v) (0:Fin 2)
    exact H.trans hn
  have hy:|z 1-R/8|≤R/32:=by
    have H:|z 1-R/8|≤‖z-v‖:=by
      simpa [v,microscopicEuclidean,PiLp.sub_apply,Real.norm_eq_abs] using PiLp.norm_apply_le (z-v) (1:Fin 2)
    exact H.trans hn
  obtain ⟨hx0,hx1⟩:=abs_le.mp hx
  obtain ⟨hy0,hy1⟩:=abs_le.mp hy
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

private theorem nativeOpenAxis_packed_square_anchor {R s N C:ℝ}
    (hR:0<R)(hs:s=2∨s=3/2)(hN:0≤N)(hC:0≤C):
    ∃Kbound≥0,∀q:Plane→ℝ,ContDiffOn ℝ ∞ q (ball 0 (4*R))→
      let K:=nativeOpenAxisPackedSquare R
      let D:=closedBall (microscopicEuclidean (0,R/8)) (R/32)
      IntegrableOn (fun z=>‖planarGradient q z‖^s) K→
      (∫z in K,‖planarGradient q z‖^s)≤N→
      ∀m:ℝ, |(∫z in D,q z)/volume.real D-m|≤C→
      IntegrableOn (fun z=>|q z-m|^s) K∧(∫z in K,|q z-m|^s)≤Kbound:=by
  let a:= -R/2
  let b:=R/2
  let l:=-R/2
  let ell:=R
  let K:=nativeOpenAxisPackedSquare R
  let D:=closedBall (microscopicEuclidean (0,R/8)) (R/32)
  let F:=cornerProductChart l
  let P:=NativeStrip.rect a b ell
  let E:=F ⁻¹' D
  let v0:=Real.pi*(R/32)^2
  have hab:a<b:=by dsimp [a,b]; linarith
  have hell:0<ell:=hR
  have hs0:0<s:=by rcases hs with h|h <;> rw [h] <;> norm_num
  have hv0:0<v0:=by dsimp [v0]; positivity
  have hKrep:K=cornerPackedRect a b l (l+ell):=by
    change cornerPackedRect (-R/2) (R/2) (-R/2) (R/2)=_
    rw [show l+ell=R/2 by dsimp [l,ell]; ring]
  have hK:IsCompact K:=by rw [hKrep]; exact cornerPackedRect_compact _ _ _ _
  have hD:IsCompact D:=isCompact_closedBall _ _
  have hDK:D⊆K:=nativeOpenAxis_anchorDisk_subset_square hR
  have hKU:K⊆ball 0 (4*R):=(nativeOpenAxisPackedSquare_subset_ball hR).trans (ball_subset_ball (by linarith))
  have hvolD:v0≤volume.real D:=by
    dsimp [v0]
    rw [←plane_ball_real_volume (microscopicEuclidean (0,R/8)) (by positivity :0≤R/32)]
    exact measureReal_mono ball_subset_closedBall hD.measure_ne_top
  have hE:MeasurableSet E:=hD.measurableSet.preimage F.measurable
  have hER:E⊆P:=by
    change F ⁻¹' D⊆NativeStrip.rect a b ell
    rw [←cornerProductChart_preimage_rect a b l ell,←hKrep]
    exact preimage_mono hDK
  have hvolE:volume.real E=volume.real D:=by
    unfold E
    rw [measureReal_def,measureReal_def,
      (cornerProductChart_preserving l).measure_preimage hD.measurableSet.nullMeasurableSet]
  have hAnchor:
      ∃Kbound≥0,∀u:OrbitPlane→ℝ,ContDiff ℝ ∞ u→
       (∫p in P,|orbD 0 u p|^s)+(∫p in P,|orbD 1 u p|^s)≤2*N→
       ∀m:ℝ,|NativeStrip.referenceMean E u-m|≤C→
       IntegrableOn (fun p=>|u p-m|^s) P∧(∫p in P,|u p-m|^s)≤Kbound:=by
    rcases hs with h|h
    · obtain ⟨Kbound,hKbound,H⟩:=NativeStrip.fixed_rectangle_sq_bound_of_reference_mean
        hab hell (show 0≤2*N by positivity) hC hv0
      refine ⟨Kbound,hKbound,?_⟩
      intro u hu hgrad m hm
      have hgrad':(∫p in P,(orbD 0 u p)^2)+(∫p in P,(orbD 1 u p)^2)≤2*N:=by
        simpa only [h,Real.rpow_two,sq_abs] using hgrad
      have H':=H u hu hgrad' E m hE hER (hvolE.symm ▸ hvolD) hm
      simpa only [h,Real.rpow_two,sq_abs] using H'
    · obtain ⟨Kbound,hKbound,H⟩:=NativeStrip.fixed_rectangle_threeHalves_bound_of_reference_mean
        hab hell (show 0≤2*N by positivity) hC hv0
      refine ⟨Kbound,hKbound,?_⟩
      intro u hu hgrad m hm
      have H':=H u hu (by simpa only [h] using hgrad) E m hE hER (hvolE.symm ▸ hvolD) hm
      simpa only [h] using H'
  obtain ⟨Kbound,hKbound,H⟩:=hAnchor
  refine ⟨Kbound,hKbound,?_⟩
  intro q hq _K _D hgi hgrad m hm
  obtain ⟨Q,hQ,_,eqQ⟩:=exists_compact_smooth_extension hK isOpen_ball hKU
    (fun z hz=>hq.contDiffAt (isOpen_ball.mem_nhds hz))
  let u:=Q∘F
  have hu:ContDiff ℝ ∞ u:=hQ.comp (cornerProductChart_smooth l)
  have hder(i:Fin 2)(z:E₂)(hz:z∈K):partialDeriv i Q z=partialDeriv i q z:=by
    unfold partialDeriv
    rw [(eqQ z hz).fderiv_eq]
  have hI(i:Fin 2):IntegrableOn (fun z=>|partialDeriv i Q z|^s) K:=
    ((partialDeriv_smooth hQ i).continuous.abs.rpow_const (fun _=>Or.inr hs0.le)).continuousOn.integrableOn_compact hK
  have hcomp(i:Fin 2):(∫p in P,|orbD i u p|^s)≤N:=by
    have hpt(z:E₂)(hz:z∈K):|partialDeriv i Q z|^s≤‖planarGradient q z‖^s:=by
      rw [hder i z hz]
      apply Real.rpow_le_rpow (abs_nonneg _) _ hs0.le
      simpa [planarGradient] using microscopic_coordinate_abs_le (planarGradient q z) i
    calc
      _=∫p in P,|partialDeriv i Q (F p)|^s:=by
        apply setIntegral_congr_fun (isCompact_Icc.prod isCompact_Icc).measurableSet
        intro p _
        change |orbD i (Q∘cornerProductChart l) p|^s=|partialDeriv i Q (cornerProductChart l p)|^s
        rw [cornerProductChart_orbD l ((hQ.differentiable (by simp)) _) i]
      _=∫z in K,|partialDeriv i Q z|^s:=by
        rw [hKrep]
        exact (cornerPackedRect_integral (fun z=>|partialDeriv i Q z|^s) a b l ell).symm
      _≤_ := (setIntegral_mono_on (hI i) hgi hK.measurableSet hpt).trans hgrad
  have hgrad':(∫p in P,|orbD 0 u p|^s)+(∫p in P,|orbD 1 u p|^s)≤2*N:=by
    linarith [hcomp 0,hcomp 1]
  have hmeanEq:NativeStrip.referenceMean E u=(∫z in D,q z)/volume.real D:=by
    unfold NativeStrip.referenceMean
    rw [hvolE]
    congr 1
    calc
      (∫p in E,u p)=(∫z in D,Q z):=by
        conv_rhs=>rw [←(cornerProductChart_preserving l).map_eq,setIntegral_map_equiv]
        rfl
      _=(∫z in D,q z):=setIntegral_congr_fun hD.measurableSet (fun z hz=>(eqQ z (hDK hz)).eq_of_nhds)
  have hm':|NativeStrip.referenceMean E u-m|≤C:=by rwa [hmeanEq]
  obtain ⟨hi,hbound⟩:=H u hu hgrad' m hm'
  have he(z:E₂)(hz:z∈K):|Q z-m|^s=|q z-m|^s:=by rw [(eqQ z hz).eq_of_nhds]
  have hi':IntegrableOn (fun z=>|Q z-m|^s) K:=by
    rw [hKrep]
    exact (cornerPackedRect_integrableOn (fun z=>|Q z-m|^s) a b l ell).mpr hi
  refine ⟨hi'.congr_fun he hK.measurableSet,?_⟩
  calc
    _=∫z in K,|Q z-m|^s:=(setIntegral_congr_fun hK.measurableSet he).symm
    _=∫p in P,|u p-m|^s:=by
      rw [hKrep]
      exact cornerPackedRect_integral (fun z=>|Q z-m|^s) a b l ell
    _≤_:=hbound

/-- Actual ordinary-axis W and conformal field three-halves moments,
and regular-lapse quadratic moment, anchored at the genuine shared
interior density mean. No normalization of the conformal or orbit
fields beyond subtraction of the indicated scalar level is used. -/
theorem nativeOpenAxis_anchored_square_moments {Λ J A r0 δ B Mmax:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)
    (hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hMmax:0≤Mmax):
    ∃N≥0,∀ (S:Space)(T:GlobalTwist S)(north:Bool)(c:ℝ),
      S.Λ=Λ→T.J=J→S.horizonAreaLeft≤A→S.horizonAreaRight≤A→(r0≤S.μ*Real.pi/2)→
      r0/4≤c→c≤S.μ*Real.pi-r0/4→
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B)→
      nativePolarNormalization S T r0 δ B (r0/4)≤Mmax→
      let R:=r0/128
      let K:=nativeOpenAxisPackedSquare R
      let D:=nativeOpenAxisReferenceDisk (r0/4)
      let W:=nativeOpenAxisReflectedW S T north c B
      let σ:=nativeOpenAxisReflectedSigma S north c
      let a:=nativeAxisLogLapse S∘nativeOpenAxisChart S north c
      let f:=(fun z=>Real.log (S.U z*S.V z))∘nativeOpenAxisChart S north c
      let m:=(∫z in D,f z)/volume.real D
      IntegrableOn (fun z=>|W z-m|^(3/2:ℝ)) K∧(∫z in K,|W z-m|^(3/2:ℝ))≤N∧
      IntegrableOn (fun z=>|σ z|^(3/2:ℝ)) K∧(∫z in K,|σ z|^(3/2:ℝ))≤N∧
      IntegrableOn (fun z=>(a z-m)^2) K∧(∫z in K,(a z-m)^2)≤N:=by
  let R:=r0/128
  have hR:0<R:=by dsimp [R]; positivity
  have hr':0<r0/4:=by positivity
  have hry':r0/4≤Real.pi/2:=by linarith
  have hrδ':r0/4≤δ:=by linarith
  obtain ⟨C,hC,Hmean⟩:=nativeOpenAxis_reference_mean_matching
    (A := A) (r0 := r0/4) hΛ hJ hr' hry' hrδ' hδ hδπ hB
  obtain ⟨N₀,hN₀,Hraw⟩:=nativeOpenAxis_raw_disk_moments hr hry hrδ hδ hδπ hB hMmax
  obtain ⟨N₁,hN₁,Hregular⟩:=nativeOpenAxis_regular_disk_energy_bounds hr hry hrδ hδ hδπ hB hMmax
  obtain ⟨Nthree,hNthree,Hthree⟩:=nativeOpenAxis_packed_square_anchor hR (s:=3/2)
    (Or.inr rfl) hN₀ hC
  obtain ⟨Nsq,hNsq,Hsq⟩:=nativeOpenAxis_packed_square_anchor hR (s:=2)
    (Or.inl rfl) hN₁ hC
  let N:=max Nthree Nsq
  refine ⟨N,hNthree.trans (le_max_left _ _),?_⟩
  intro S T north c hS hT hAL hAR hrx hc hc' hb hMM
  let K:=nativeOpenAxisPackedSquare R
  let D:=nativeOpenAxisReferenceDisk (r0/4)
  let W:=nativeOpenAxisReflectedW S T north c B
  let σ:=nativeOpenAxisReflectedSigma S north c
  let a:=nativeAxisLogLapse S∘nativeOpenAxisChart S north c
  let f:=(fun z=>Real.log (S.U z*S.V z))∘nativeOpenAxisChart S north c
  let m:=(∫z in D,f z)/volume.real D
  have hDeq:D=closedBall (microscopicEuclidean (0,R/8)) (R/32):=by
    dsimp only [D,nativeOpenAxisReferenceDisk]
    rw [show ((r0/4)/128)/2=R/8 by dsimp [R]; ring,
      show ((r0/4)/128)/8=R/32 by dsimp [R]; ring]
  have hrx':r0/4≤S.μ*Real.pi/2:=by linarith
  have hcsmall:c∈Icc ((r0/4)/4) (S.μ*Real.pi-(r0/4)/4):=⟨by linarith,by linarith⟩
  have Hm:=Hmean S T hS hT hAL hAR hrx' north c hcsmall (hb north)
  obtain ⟨_,_,_,_,_,_,_,hWmean,hamean,hσmean,_⟩:=Hm
  have hWanchor:|(∫z in closedBall (microscopicEuclidean (0,R/8)) (R/32),W z)/
      volume.real (closedBall (microscopicEuclidean (0,R/8)) (R/32))-m|≤C:=by
    rw [←hDeq]
    exact hWmean
  have haanchor:|(∫z in closedBall (microscopicEuclidean (0,R/8)) (R/32),a z)/
      volume.real (closedBall (microscopicEuclidean (0,R/8)) (R/32))-m|≤C:=by
    rw [←hDeq]
    exact hamean
  have hσanchor:|(∫z in closedBall (microscopicEuclidean (0,R/8)) (R/32),σ z)/
      volume.real (closedBall (microscopicEuclidean (0,R/8)) (R/32))-0|≤C:=by
    rw [←hDeq,sub_zero]
    exact hσmean
  have hKsub:K⊆ball 0 R:=nativeOpenAxisPackedSquare_subset_ball hR
  have hKsub':K⊆ball 0 (3*R):=hKsub.trans (ball_subset_ball (by linarith))
  obtain ⟨hW,hσ,_,_,_,_,⟨iW,bW⟩,⟨iσ,bσ⟩⟩:=Hraw S T north c hrx hc hc' hb hMM
  obtain ⟨ha,_,_,ia,_,_,_,ba,_,_⟩:=Hregular S T north c hrx hc hc' hb hMM
  have hWg:(∫z in K,‖planarGradient W z‖^(3/2:ℝ))≤N₀:=
    (setIntegral_mono_set iW (Eventually.of_forall fun _=>Real.rpow_nonneg (norm_nonneg _) _)
      hKsub.eventuallySubset).trans bW
  have hσg:(∫z in K,‖planarGradient σ z‖^(3/2:ℝ))≤N₀:=
    (setIntegral_mono_set iσ (Eventually.of_forall fun _=>Real.rpow_nonneg (norm_nonneg _) _)
      hKsub.eventuallySubset).trans bσ
  have hag:(∫z in K,‖planarGradient a z‖^2)≤N₁:=
    (setIntegral_mono_set ia (Eventually.of_forall fun _=>sq_nonneg _) hKsub'.eventuallySubset).trans ba
  have HW:=Hthree W hW (iW.mono_set hKsub) hWg m hWanchor
  have Hσ:=Hthree σ hσ.contDiffOn (iσ.mono_set hKsub) hσg 0 hσanchor
  have Ha:=Hsq a ha (by simpa only [Real.rpow_two] using ia.mono_set hKsub')
    (by simpa only [Real.rpow_two] using hag) m haanchor
  change IntegrableOn (fun z=>|W z-m|^(3/2:ℝ)) K∧_ at HW
  change IntegrableOn (fun z=>|σ z-0|^(3/2:ℝ)) K∧_ at Hσ
  simp only [sub_zero] at Hσ
  change IntegrableOn (fun z=>|a z-m|^(2:ℝ)) K∧_ at Ha
  simp only [Real.rpow_two,sq_abs] at Ha
  exact ⟨HW.1,HW.2.trans (le_max_left _ _),Hσ.1,Hσ.2.trans (le_max_left _ _),
    Ha.1,Ha.2.trans (le_max_right _ _)⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
