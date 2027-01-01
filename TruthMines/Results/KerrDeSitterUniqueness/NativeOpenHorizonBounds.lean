/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenHorizonGeometry
public import TruthMines.Results.KerrDeSitterUniqueness.NativeModulusFloor
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskSubcriticalArea
import Mathlib.Tactic

/-! # Open-horizon disk and trace bounds

The physical interior window controls the entire reflected disk by the
two half-disk restrictions. The genuine horizon area controls the
exponential diameter trace. These are the precise inputs to the local
subcritical atom estimate, away from the polar endpoints. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology BigOperators Laplacian Interval
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

abbrev nativeOpenHorizonP (S:Space)(T:GlobalTwist S)(right:Bool)(c:ℝ):E₂→ℝ:=
  nativeOpenHorizonPull S right c (actualTargetBackground S T).p

abbrev nativeOpenHorizonQ (S:Space)(T:GlobalTwist S)(right:Bool)(c:ℝ):E₂→ℝ:=
  nativeOpenHorizonPull S right c (actualTargetBackground S T).q

private theorem openHorizon_coords_bound {R δ c:ℝ}(hR:0<R)(_hδ:0<δ)
    (hsmall:4*R<δ/2)(hc:c∈Icc δ (Real.pi-δ)){z:E₂}(hz:z∈ball 0 (4*R)):
    c+z 1∈Ioo (0:ℝ) Real.pi ∧ c+z 1∈Icc (δ/2) (Real.pi-δ/2):=by
  have hzN:‖z‖<4*R:=by simpa [mem_ball,dist_zero_right] using hz
  have hy:=abs_lt.mp ((microscopic_coordinate_abs_le z 1).trans_lt hzN)
  exact ⟨⟨by linarith [hc.1],by linarith [hc.2]⟩,
    ⟨by linarith [hc.1],by linarith [hc.2]⟩⟩

private theorem openHorizonPoint_interior (S:Space)(right:Bool)(c:ℝ){z:E₂}
    (hx:0<z 0)(hx':z 0<S.μ*Real.pi)(hy:c+z 1∈Ioo 0 Real.pi):
    nativeOpenHorizonPoint S right c z∈interiorDomain2 S:=by
  have H:=horizonAffine_coords (if right then S.μ*Real.pi else 0) c right z
  change euclideanPlane (nativeOpenHorizonPoint S right c z)∈Ioo 0 (S.μ*Real.pi)×ˢIoo 0 Real.pi
  rw [euclideanPlane_apply]
  unfold nativeOpenHorizonPoint
  rw [H.1,H.2]
  cases right <;> simp_all

private theorem openHorizonPoint_closed (S:Space)(right:Bool)(c:ℝ){z:E₂}{δ w:ℝ}
    (hx:0≤z 0)(hx':z 0≤w)
    (hy:c+z 1∈Icc (δ/2) (Real.pi-δ/2)):
    physicalTargetPoint S (nativeOpenHorizonPoint S right c z)∈
      Icc (if right then Real.pi-w/S.μ else 0) (if right then Real.pi else w/S.μ) ×ˢ
        Icc (δ/2) (Real.pi-δ/2):=by
  have H:=horizonAffine_coords (if right then S.μ*Real.pi else 0) c right z
  change ((nativeOpenHorizonPoint S right c z) 0/S.μ,
      (nativeOpenHorizonPoint S right c z) 1)∈_
  unfold nativeOpenHorizonPoint
  rw [H.1,H.2]
  have h1:0≤z 0/S.μ:=div_nonneg hx S.μ_pos.le
  have h2:z 0/S.μ≤w/S.μ:=(div_le_div_iff_of_pos_right S.μ_pos).2 hx'
  cases right
  · simpa using (show (0≤z 0/S.μ ∧ δ/2≤c+z 1) ∧ z 0/S.μ≤w/S.μ ∧
      c+z 1≤Real.pi-δ/2 from ⟨⟨h1,hy.1⟩,h2,hy.2⟩)
  · have E:(S.μ*Real.pi+-z 0)/S.μ=Real.pi-z 0/S.μ:=by
      field_simp [S.μ_pos.ne']; ring
    simp only [ite_true,E,mem_prod,mem_Icc]
    exact ⟨⟨by linarith,by linarith⟩,hy⟩

theorem nativeOpenHorizon_disk_smooth (S:Space)(T:GlobalTwist S)(right:Bool)(c:ℝ)
    {R δ:ℝ}(hR:0<R)(hδ:0<δ)(hsmall:4*R<δ/2)(hc:c∈Icc δ (Real.pi-δ)):
    ContDiffOn ℝ ∞ (nativeOpenHorizonP S T right c) (ball 0 (4*R)) ∧
      ContDiffOn ℝ ∞ (nativeOpenHorizonQ S T right c) (ball 0 (4*R)):=by
  constructor <;> intro z hz
  · exact (nativeOpenHorizonPQ_smoothAt S T right c
      (openHorizon_coords_bound hR hδ hsmall hc hz).1).1.contDiffWithinAt
  · exact (nativeOpenHorizonPQ_smoothAt S T right c
      (openHorizon_coords_bound hR hδ hsmall hc hz).1).2.contDiffWithinAt

theorem nativeOpenHorizon_Q_superharmonic (S:Space)(T:GlobalTwist S)(right:Bool)(c:ℝ)
    {R δ:ℝ}(hR:0<R)(hδ:0<δ)(hsmall:4*R<δ/2)(hwidth:4*R<S.μ*Real.pi)
    (hc:c∈Icc δ (Real.pi-δ)):
    ∀ z∈ball (0:E₂) (3*R), Δ (nativeOpenHorizonQ S T right c) z≤0:=by
  let q:=nativeOpenHorizonQ S T right c
  let N:=horizonAffine 0 0 true
  have hpq:=nativeOpenHorizon_disk_smooth S T right c hR hδ hsmall hc
  have hs:ContDiffOn ℝ ∞ q (ball 0 (4*R)):=hpq.2
  have hNcoord(z:E₂):(N z) 0= -z 0 ∧ (N z) 1=z 1:=by
    simpa [N] using horizonAffine_coords 0 0 true z
  have hNnorm(z:E₂):‖N z‖=‖z‖:=by
    rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq,Fin.sum_univ_two,Fin.sum_univ_two,
      (hNcoord z).1,(hNcoord z).2]
    simp
  have hpos(z:E₂)(hz:z∈ball 0 (4*R))(hx:0<z 0):Δ q z≤0:=by
    have hzN:‖z‖<4*R:=by simpa [mem_ball,dist_zero_right] using hz
    have hx':z 0<S.μ*Real.pi:=by
      have ht:|z 0|≤‖z‖:=microscopic_coordinate_abs_le z 0
      rw [abs_of_pos hx] at ht
      linarith
    have hy:=(openHorizon_coords_bound hR hδ hsmall hc hz).1
    have hI:=openHorizonPoint_interior S right c hx hx' hy
    have hq:ContDiffAt ℝ ∞ (physicalCoord S T 2) (nativeOpenHorizonPoint S right c z):=
      ((physicalCoord_smoothOn S T 2).contDiffAt ((interiorDomain2_open S).mem_nhds hI))
    change Δ (nativeOpenHorizonPull S right c (actualTargetBackground S T).q) z≤0
    rw [nativeOpenHorizonPull_eq]
    change Δ (physicalCoord S T 2∘horizonAffine _ _ right) z≤0
    rw [horizonAffine_laplacian _ _ right hq]
    have E:=(physicalCoord_equations S T hI).2.2.1
    change Δ (physicalCoord S T 2) (nativeOpenHorizonPoint S right c z) =
      -physicalGradientDot (physicalCoord S T 1) (physicalCoord S T 1) _ -
      (∑ i:Fin 2,(hyperbolicZ (physicalCoord S T 1) (physicalCoord S T 3) i _)^2) -
      S.Λ*Real.exp (2*(physicalCoord S T 2 _-physicalCoord S T 1 _)) at E
    have hG:0≤physicalGradientDot (physicalCoord S T 1) (physicalCoord S T 1)
        (nativeOpenHorizonPoint S right c z):=Finset.sum_nonneg fun i _=>mul_self_nonneg _
    have hE:0≤∑ i:Fin 2,(hyperbolicZ (physicalCoord S T 1) (physicalCoord S T 3) i
        (nativeOpenHorizonPoint S right c z))^2:=Finset.sum_nonneg fun _ _=>sq_nonneg _
    have hV:=mul_nonneg S.Λ_pos.le (Real.exp_nonneg (2 *
      (physicalCoord S T 2 (nativeOpenHorizonPoint S right c z)-
        physicalCoord S T 1 (nativeOpenHorizonPoint S right c z))))
    change Δ (physicalCoord S T 2) (nativeOpenHorizonPoint S right c z)≤0
    linarith only [E,hG,hE,hV]
  have hnonzero(z:E₂)(hz:z∈ball 0 (4*R))(hx:z 0≠0):Δ q z≤0:=by
    rcases lt_or_gt_of_ne hx with hn|hp
    · have hnB:N z∈ball 0 (4*R):=by
        simpa [mem_ball,dist_zero_right,hNnorm] using hz
      have hp':0<(N z) 0:=by rw [(hNcoord z).1]; linarith
      have H:=hpos (N z) hnB hp'
      have hq:=hs.contDiffAt (isOpen_ball.mem_nhds hnB)
      have E:=horizonAffine_laplacian 0 0 true hq
      rw [(nativeOpenHorizonPQ_even S T right c).2] at E
      exact E.trans_le H
    · exact hpos z hz hp
  intro z hz
  have hz':z∈ball (0:E₂) (4*R):=ball_subset_ball (by linarith) hz
  by_cases hx:z 0=0
  · obtain ⟨v,hv,_,he⟩:=exists_smooth_disk_extension (by linarith:0<3*R)
      (by linarith:3*R<4*R) hs
    have hE:Δ v z=Δ q z:=he hz
    by_contra! hn
    have hcV:Continuous (Δ v):=laplacian_continuous hv
    have hnb:∀ᶠ w in 𝓝 z, 0<Δ v w:=hcV.continuousAt.eventually
      (lt_mem_nhds (hE.symm ▸ hn))
    have hnb':∀ᶠ w in 𝓝 z,w∈ball (0:E₂) (3*R):=isOpen_ball.mem_nhds hz
    obtain ⟨ε,hε,heps⟩:=Metric.mem_nhds_iff.mp (hnb.and hnb')
    let w:=z+(ε/2)•stdBasis 0
    have hw:w∈ball z ε:=by
      rw [mem_ball,dist_eq_norm]
      dsimp [w]
      rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity:0<ε/2),
        norm_stdBasis,mul_one]
      linarith
    have hw0:w 0≠0:=by
      simp [w,hx,stdBasis]
      positivity
    have h:=heps hw
    have H:=hnonzero w (ball_subset_ball (by linarith) h.2) hw0
    exact (not_lt_of_ge H) ((he h.2) ▸ h.1)
  · exact hnonzero z hz' hx

private theorem openHorizon_density_bound (S:Space)(T:GlobalTwist S)(right:Bool)(c:ℝ)
    {z:E₂}(hy:c+z 1∈Ioo 0 Real.pi):
    |nativeOpenHorizonP S T right c z|+|nativeOpenHorizonQ S T right c z|+
      gradSq (nativeOpenHorizonP S T right c) z≤
      compactnessInteriorDensity S T (physicalTargetPoint S (nativeOpenHorizonPoint S right c z)):=by
  let A:=actualTargetBackground S T
  let w:=nativeOpenHorizonPoint S right c z
  have hY:w 1∈Ioo 0 Real.pi:=by
    change (horizonAffine _ _ right z) 1∈_
    rw [(horizonAffine_coords _ _ right z).2]
    exact hy
  have hp:ContDiffAt ℝ ∞ (physicalCoord S T 1) w:=(nativePhysicalPQ_smoothAt S T hY).1
  have hg:=horizonAffine_gradSq (if right then S.μ*Real.pi else 0) c right
    (f:=physicalCoord S T 1) (z:=z) (hp.differentiableAt (by simp))
  have hfd: DifferentiableAt ℝ A.p (physicalTargetPoint S w):=by
    rw [show A.p=fun z=>Real.log (S.V z) from nativeOpenHorizon_target_p_eq S T]
    have hV:0<S.V (physicalTargetPoint S w):=
      mul_pos (Real.sin_pos_of_pos_of_lt_pi hY.1 hY.2) (vProfile_pos S _)
    exact (((V_smooth S).contDiffAt.log hV.ne').differentiableAt (by simp))
  have he:gradSq (physicalCoord S T 1) w=conformalDot S.μ A.p A.p (physicalTargetPoint S w):=by
    change gradSq (physicalTargetScalar S A.p) w=_
    unfold gradSq conformalDot
    rw [Fin.sum_univ_two,physicalTargetScalar_partial S hfd 0,physicalTargetScalar_partial S hfd 1]
    simp only [d0,d1,show dxConformal=orbD 0 from rfl,show dyConformal=orbD 1 from rfl]
    ring
  change |nativeOpenHorizonPull S right c A.p z|+|nativeOpenHorizonPull S right c A.q z|+
    gradSq (nativeOpenHorizonPull S right c A.p) z≤_
  rw [nativeOpenHorizonPull_eq,nativeOpenHorizonPull_eq]
  change |A.p (physicalTargetPoint S w)|+|A.q (physicalTargetPoint S w)|+
    gradSq (physicalCoord S T 1∘horizonAffine _ _ right) z≤_
  rw [hg]
  change |A.p (physicalTargetPoint S w)|+|A.q (physicalTargetPoint S w)|+
    gradSq (physicalCoord S T 1) w≤_
  rw [he]
  unfold compactnessInteriorDensity
  have hN:0≤∑ i:Fin 2,(targetB S.μ A i (physicalTargetPoint S w))^2:=
    Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hV:0≤targetPotential A (physicalTargetPoint S w):=
    mul_nonneg S.Λ_pos.le (Real.exp_nonneg _)
  linarith only [hN,hV]

/-- Uniform literal disk inputs, valid for either selected horizon. -/
theorem nativeOpenHorizon_disk_bounds_local {Λ J δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδ':δ<Real.pi/2):
    ∃ R>0,∃ M≥0,∀ (S:Space)(T:GlobalTwist S)(right:Bool)(c:ℝ),
      S.Λ=Λ→T.J=J→c∈Icc δ (Real.pi-δ)→
      let p:=nativeOpenHorizonP S T right c
      let q:=nativeOpenHorizonQ S T right c
      ContDiffOn ℝ ∞ p (ball 0 (4*R)) ∧ ContDiffOn ℝ ∞ q (ball 0 (4*R)) ∧
      (∀ z∈ball (0:E₂) (3*R),Δ q z≤0) ∧
      IntegrableOn (fun z=>|p z|) (ball 0 (3*R)) ∧
      IntegrableOn (fun z=>|q z|) (ball 0 (3*R)) ∧
      IntegrableOn (gradSq p) (ball 0 (3*R)) ∧
      (∫ z in ball (0:E₂) (3*R),|p z|)≤M ∧
      (∫ z in ball (0:E₂) (3*R),|q z|)≤M ∧
      (∫ z in ball (0:E₂) (3*R),gradSq p z)≤M ∧
      R<δ/8:=by
  obtain ⟨ε,hε,hfloor⟩:=fixedSpin_modulus_floor hΛ hJ
  let R:=min ε δ/16
  have hR:0<R:=by dsimp [R]; positivity
  have hsmall:4*R<δ/2:=by
    have H:=min_le_right ε δ
    dsimp [R]; linarith
  have hε':4*R<ε:=by
    have H:=min_le_left ε δ
    dsimp [R]; linarith
  obtain ⟨C,hC,hE⟩:=compactness_interior_unit_window hΛ hJ
    (by linarith:0<δ/2) (by linarith:δ/2≤Real.pi-δ/2) (by linarith:Real.pi-δ/2<Real.pi)
  let M:=2*C*(1+4*R)
  refine ⟨R,hR,M,by dsimp [M]; positivity,?_⟩
  intro S T right c hΛS hJT hc
  have hJ':actualSpin S=T.J:=T.komar _ ⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩
  have hwidth':4*R<S.μ*Real.pi:=hε'.trans_le (hfloor S hΛS (hJ'.trans hJT))
  let p:=nativeOpenHorizonP S T right c
  let q:=nativeOpenHorizonQ S T right c
  let B:=ball (0:E₂) (3*R)
  let U:=ball (0:E₂) (4*R)
  let Bplus:=B∩{z:E₂|0≤z 0}
  let Bminus:=B\Bplus
  let N:=horizonAffine 0 0 true
  let H:=nativeOpenHorizonPoint S right c
  let lo:ℝ:=if right then Real.pi-4*R/S.μ else 0
  let hi:ℝ:=if right then Real.pi else 4*R/S.μ
  let D:=Icc lo hi×ˢIcc (δ/2) (Real.pi-δ/2)
  have hdiv:4*R/S.μ≤Real.pi:=(div_le_iff₀ S.μ_pos).2 (by linarith [hwidth'])
  have hdiv0:0≤4*R/S.μ:=div_nonneg (by positivity) S.μ_pos.le
  have hlo:0≤lo:=by cases right <;> simp [lo,hdiv]
  have hmid:lo≤hi:=by cases right <;> simp [lo,hi,hdiv0]
  have hhi:hi≤Real.pi:=by cases right <;> simp [hi,hdiv]
  have hlength:S.μ*(hi-lo)=4*R:=by
    cases right <;> simp [lo,hi] <;> field_simp [S.μ_pos.ne'] <;> ring
  let E:=fun z:E₂=>compactnessInteriorDensity S T (physicalTargetPoint S z)
  let F:=fun z:E₂=>|p z|+|q z|+gradSq p z
  have hpq:=nativeOpenHorizon_disk_smooth S T right c hR hδ hsmall hc
  have hp:ContDiffOn ℝ ∞ p U:=hpq.1
  have hq:ContDiffOn ℝ ∞ q U:=hpq.2
  have hg:ContinuousOn (gradSq p) U:=by
    unfold gradSq
    apply continuousOn_finsetSum
    intro i _
    exact (((hp.fderiv_of_isOpen isOpen_ball (m:=∞) (by simp)).clm_apply contDiffOn_const).continuousOn).pow 2
  have hBclosed:closedBall (0:E₂) (3*R)⊆U:=closedBall_subset_ball (by linarith)
  have kB:IsCompact (closedBall (0:E₂) (3*R)):=isCompact_closedBall _ _
  have hIp:IntegrableOn (fun z=>|p z|) B:=
    ((hp.continuousOn.abs.mono hBclosed).integrableOn_compact kB).mono_set ball_subset_closedBall
  have hIq:IntegrableOn (fun z=>|q z|) B:=
    ((hq.continuousOn.abs.mono hBclosed).integrableOn_compact kB).mono_set ball_subset_closedBall
  have hIg:IntegrableOn (gradSq p) B:=
    ((hg.mono hBclosed).integrableOn_compact kB).mono_set ball_subset_closedBall
  have hIF:IntegrableOn F B:=(hIp.add hIq).add hIg
  have hEint:IntegrableOn E (physicalTargetPoint S ⁻¹' D):=
    physicalTargetPoint_integrableOn S ((compactnessInterior_strip_integrable S T
      (by linarith:0<δ/2) (by linarith:Real.pi-δ/2<Real.pi)).mono_set
        (fun z hz=>⟨⟨hlo.trans hz.1.1,hz.1.2.trans hhi⟩,hz.2⟩))
  have hEbound:(∫ z in physicalTargetPoint S ⁻¹' D,E z)≤C*(1+4*R):=by
    rw [physicalTargetPoint_integral S (compactnessInteriorDensity S T) D]
    have h:=hE S T hΛS hJT lo hi hlo hmid hhi
    rw [hlength] at h
    exact h
  have hHmp:MeasurePreserving H volume volume:=horizonAffine_preserving _ _ right
  have hHme:MeasurableEmbedding H:=(horizonAffineEquiv _ _ right).measurableEmbedding
  have hNmp:MeasurePreserving N volume volume:=horizonAffine_preserving 0 0 true
  have hNme:MeasurableEmbedding N:=(horizonAffineEquiv 0 0 true).measurableEmbedding
  have hI1:IntegrableOn (E∘H) (H⁻¹'(physicalTargetPoint S ⁻¹' D)):=
    (hHmp.integrableOn_comp_preimage hHme).mpr hEint
  have hI2:IntegrableOn (E∘(H∘N)) ((H∘N)⁻¹'(physicalTargetPoint S ⁻¹' D)):=
    ((hHmp.comp hNmp).integrableOn_comp_preimage (hHme.comp hNme)).mpr hEint
  have hNcoord(z:E₂):(N z) 0= -z 0 ∧ (N z) 1=z 1:=by
    simpa [N] using horizonAffine_coords 0 0 true z
  have hNnorm(z:E₂):‖N z‖=‖z‖:=by
    rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq,Fin.sum_univ_two,Fin.sum_univ_two,
      (hNcoord z).1,(hNcoord z).2]
    simp
  have h1(z:E₂)(hz:z∈B)(hx:0≤z 0):
      z∈H⁻¹'(physicalTargetPoint S ⁻¹' D) ∧ F z≤E (H z):=by
    have hzU:z∈U:=ball_subset_ball (by linarith) hz
    have hy:=openHorizon_coords_bound hR hδ hsmall hc hzU
    have hzN:‖z‖<4*R:=by simpa [U,mem_ball,dist_zero_right] using hzU
    have hx':z 0≤4*R:=by
      have ht:|z 0|≤‖z‖:=microscopic_coordinate_abs_le z 0
      rw [abs_of_nonneg hx] at ht
      linarith
    exact ⟨openHorizonPoint_closed S right c hx hx' hy.2,
      openHorizon_density_bound S T right c hy.1⟩
  have hFsym(z:E₂)(hz:z∈B):F (N z)=F z:=by
    have hnB:N z∈B:=by simpa [B,mem_ball,dist_zero_right,hNnorm] using hz
    have hnU:N z∈U:=ball_subset_ball (by linarith) hnB
    have he:=nativeOpenHorizonPQ_even S T right c
    have hpv: p (N z)=p z:=congrFun he.1 z
    have hqv: q (N z)=q z:=congrFun he.2 z
    have hg:=horizonAffine_gradSq 0 0 true
      ((hp.contDiffAt (isOpen_ball.mem_nhds hnU)).differentiableAt (by simp))
    change gradSq (p∘N) z=gradSq p (N z) at hg
    rw [he.1] at hg
    have hg' : gradSq p z=gradSq p (N z):=hg
    unfold F
    rw [hpv,hqv,←hg']
  have hsub1:Bplus⊆H⁻¹'(physicalTargetPoint S ⁻¹' D):=fun z hz=>(h1 z hz.1 hz.2).1
  have hsub2:Bminus⊆(H∘N)⁻¹'(physicalTargetPoint S ⁻¹' D):=by
    intro z hz
    have hnB:N z∈B:=by simpa [B,mem_ball,dist_zero_right,hNnorm] using hz.1
    have hneg:¬0≤z 0:=fun h=>hz.2 ⟨hz.1,h⟩
    have hpN:0≤(N z) 0:=by rw [(hNcoord z).1]; linarith
    exact (h1 (N z) hnB hpN).1
  have hm1:MeasurableSet Bplus:=measurableSet_ball.inter
    (isClosed_le continuous_const (EuclideanSpace.proj (𝕜:=ℝ) 0).continuous).measurableSet
  have hm2:MeasurableSet Bminus:=measurableSet_ball.diff hm1
  have hpos:(∫ z in Bplus,F z)≤C*(1+4*R):=by
    calc
      _ ≤ ∫ z in Bplus,(E∘H) z:=setIntegral_mono_on
        (hIF.mono_set inter_subset_left) (hI1.mono_set hsub1) hm1
        (fun z hz=>(h1 z hz.1 hz.2).2)
      _ ≤ ∫ z in H⁻¹'(physicalTargetPoint S ⁻¹' D),(E∘H) z:=
        setIntegral_mono_set hI1 (Eventually.of_forall fun _=>compactnessInteriorDensity_nonneg S T _)
          hsub1.eventuallySubset
      _ = ∫ z in physicalTargetPoint S ⁻¹' D,E z:=hHmp.setIntegral_preimage_emb hHme _ _
      _ ≤ _ := hEbound
  have hneg:(∫ z in Bminus,F z)≤C*(1+4*R):=by
    calc
      _ ≤ ∫ z in Bminus,(E∘(H∘N)) z:=by
        apply setIntegral_mono_on (hIF.mono_set sdiff_subset) (hI2.mono_set hsub2) hm2
        intro z hz
        have hnB:N z∈B:=by simpa [B,mem_ball,dist_zero_right,hNnorm] using hz.1
        have hn:¬0≤z 0:=fun h=>hz.2 ⟨hz.1,h⟩
        have hpN:0≤(N z) 0:=by rw [(hNcoord z).1]; linarith
        exact (hFsym z hz.1).symm.trans_le (h1 (N z) hnB hpN).2
      _ ≤ ∫ z in (H∘N)⁻¹'(physicalTargetPoint S ⁻¹' D),(E∘(H∘N)) z:=
        setIntegral_mono_set hI2 (Eventually.of_forall fun _=>compactnessInteriorDensity_nonneg S T _)
          hsub2.eventuallySubset
      _ = ∫ z in physicalTargetPoint S ⁻¹' D,E z:=(hHmp.comp hNmp).setIntegral_preimage_emb
        (hHme.comp hNme) _ _
      _ ≤ _ := hEbound
  have hsplit:(∫ z in B,F z)= (∫ z in Bplus,F z)+(∫ z in Bminus,F z):=by
    have hu:Bplus∪Bminus=B:=union_sdiff_cancel (show Bplus⊆B from inter_subset_left)
    rw [←hu,setIntegral_union (disjoint_sdiff_right) hm2
      (hIF.mono_set inter_subset_left) (hIF.mono_set sdiff_subset)]
  have hFB:(∫ z in B,F z)≤M:=by rw [hsplit]; dsimp [M]; linarith
  have h0g(z:E₂):0≤gradSq p z:=Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hpB:(∫ z in B,|p z|)≤M:=(setIntegral_mono_on hIp hIF measurableSet_ball
    (fun z _=>by dsimp [F]; linarith [abs_nonneg (q z),h0g z])).trans hFB
  have hqB:(∫ z in B,|q z|)≤M:=(setIntegral_mono_on hIq hIF measurableSet_ball
    (fun z _=>by dsimp [F]; linarith [abs_nonneg (p z),h0g z])).trans hFB
  have hgB:(∫ z in B,gradSq p z)≤M:=(setIntegral_mono_on hIg hIF measurableSet_ball
    (fun z _=>by dsimp [F]; linarith [abs_nonneg (p z),abs_nonneg (q z)])).trans hFB
  exact ⟨hp,hq,nativeOpenHorizon_Q_superharmonic S T right c hR hδ hsmall hwidth' hc,
    hIp,hIq,hIg,hpB,hqB,hgB,by linarith⟩

theorem nativeOpenHorizon_disk_bounds {Λ J L δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hL:0<L)(hδ:0<δ)(hδ':δ<Real.pi/2):
    ∃ R>0,∃ M≥0,∀ (S:Space)(T:GlobalTwist S)(right:Bool)(c:ℝ),
      S.Λ=Λ→T.J=J→S.μ*Real.pi≤L→c∈Icc δ (Real.pi-δ)→
      let p:=nativeOpenHorizonP S T right c
      let q:=nativeOpenHorizonQ S T right c
      ContDiffOn ℝ ∞ p (ball 0 (4*R)) ∧ ContDiffOn ℝ ∞ q (ball 0 (4*R)) ∧
      (∀ z∈ball (0:E₂) (3*R),Δ q z≤0) ∧
      IntegrableOn (fun z=>|p z|) (ball 0 (3*R)) ∧
      IntegrableOn (fun z=>|q z|) (ball 0 (3*R)) ∧
      IntegrableOn (gradSq p) (ball 0 (3*R)) ∧
      (∫ z in ball (0:E₂) (3*R),|p z|)≤M ∧
      (∫ z in ball (0:E₂) (3*R),|q z|)≤M ∧
      (∫ z in ball (0:E₂) (3*R),gradSq p z)≤M ∧
      R<δ/8:=by
  have _hL:=hL
  obtain ⟨R,hR,M,hM,H⟩:=nativeOpenHorizon_disk_bounds_local hΛ hJ hδ hδ'
  exact ⟨R,hR,M,hM,fun S T right c hΛS hJT _ hc=>H S T right c hΛS hJT hc⟩

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
