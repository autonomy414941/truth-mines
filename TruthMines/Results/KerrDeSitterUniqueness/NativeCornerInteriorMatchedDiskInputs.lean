/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerInteriorDifferencePointwise
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerMatchedEdgeSubcritical
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerInteriorDifferencePointwise
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerMatchedMeansFromAnchors
import Mathlib.Tactic

/-! # Interior-centered actual matched disk inputs

Each disk in the fixed interior substrip fits one of the two anchored
patches. The true Euclidean translation preserves ordinary measure,
the flat Laplacian and the regular Dirichlet density. This supplies
the absolute moments and the actual source identity for the small
source exponential estimate. -/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Filter Function
open scoped Topology ContDiff Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The same corner chart, centered at an interior point of the
translated window. The angular center is not snapped to an edge. -/
def cornerInteriorCenterEquiv (t:ℝ)(c:E₂):E₂≃ᵐOrbitPlane:=
  (horizonAffineEquiv (c 0) (c 1) false).trans (cornerShiftEquiv t)

theorem cornerInteriorCenterEquiv_apply (t:ℝ)(c z:E₂):
    cornerInteriorCenterEquiv t c z=(t+(c 0+z 0),c 1+z 1):=by
  change cornerShiftEquiv t (horizonAffine (c 0) (c 1) false z)=_
  rw [cornerShiftEquiv_apply]
  have h:=horizonAffine_coords (c 0) (c 1) false z
  simp only [Bool.false_eq_true,ite_false] at h
  exact Prod.ext (congrArg (t+·) h.1) h.2

theorem cornerInteriorCenterEquiv_plane (t:ℝ)(c z:E₂):
    cornerInteriorCenterEquiv t c z=euclideanPlane (horizonAffine t 0 false c+z):=by
  rw [cornerInteriorCenterEquiv_apply,euclideanPlane_apply]
  have h:=horizonAffine_coords t 0 false c
  simp only [Bool.false_eq_true,ite_false,zero_add] at h
  apply Prod.ext
  · simp [h.1];ring
  · simp [h.2]

theorem cornerInteriorCenter_pull (t:ℝ)(c:E₂)(f:OrbitPlane→ℝ):
    f∘cornerInteriorCenterEquiv t c=cornerNormalizedPull 1 t f∘horizonAffine (c 0) (c 1) false:=by
  funext z
  change f (cornerShiftEquiv t (horizonAffine (c 0) (c 1) false z))=
    f (cornerShiftEquiv t (horizonAffine (c 0) (c 1) false z))/1
  simp

def cornerInteriorUpper (c:E₂):Bool:=decide (Real.pi/4<c 1)

def nativeCornerInteriorQ (S:Space)(T:GlobalTwist S)(left north:Bool)(r0 B t:ℝ)(c:E₂):E₂→ℝ:=
  fun z=>cornerRetainedOrbitW S T left north (cornerInteriorUpper c) r0 B
    (cornerInteriorCenterEquiv t c z)-nativeCornerRetainedReference S T left north r0 t

def nativeCornerInteriorP (S:Space)(T:GlobalTwist S)(left north:Bool)(r0 t:ℝ)(c:E₂):E₂→ℝ:=
  fun z=>cornerRetainedOrbitA S T left north (cornerInteriorUpper c) r0
    (cornerInteriorCenterEquiv t c z)-nativeCornerRetainedReference S T left north r0 t/2

def nativeCornerInteriorSigma (S:Space)(T:GlobalTwist S)(left north:Bool)(r0 t:ℝ)(c:E₂):E₂→ℝ:=
  logCornerMatchedSigma S left north r0 (nativeCornerRetainedReference S T left north r0 t)∘cornerInteriorCenterEquiv t c

private theorem center_affine_eq_add (c z:E₂):horizonAffine (c 0) (c 1) false z=c+z:=by
  have h:=horizonAffine_coords (c 0) (c 1) false z
  ext i
  fin_cases i
  · simpa using h.1
  · simpa using h.2

private theorem center_disk_moment {f:E₂→ℝ}{K:Set E₂}{R N:ℝ}(c:E₂)
    (hsub:ball c R⊆K)(hn:∀z,0≤f z)
    (hi:IntegrableOn f K)(hb:(∫z in K,f z)≤N):
    IntegrableOn (f∘horizonAffine (c 0) (c 1) false) (ball 0 R)∧
      (∫z in ball 0 R,f (horizonAffine (c 0) (c 1) false z))≤N:=by
  let A:=horizonAffineEquiv (c 0) (c 1) false
  have hp:MeasurePreserving A volume volume:=horizonAffine_preserving _ _ _
  have hpre:A⁻¹' ball c R=ball 0 R:=by
    ext z
    change dist (horizonAffine (c 0) (c 1) false z) c<R↔dist z 0<R
    rw [center_affine_eq_add,dist_eq_norm,dist_zero_right]
    rw [show c+z-c=z by abel]
  have hInt:IntegrableOn (f∘A) (A⁻¹' ball c R):=
    (hp.integrableOn_comp_preimage A.measurableEmbedding).mpr (hi.mono_set hsub)
  rw [hpre] at hInt
  have hcv:(∫z in A⁻¹' ball c R,f (A z))=∫z in ball c R,f z:=by
    conv_rhs=>rw [←hp.map_eq,setIntegral_map_equiv]
  rw [hpre] at hcv
  refine ⟨hInt,?_⟩
  exact hcv.trans_le ((setIntegral_mono_set hi (Eventually.of_forall hn) (Eventually.of_forall hsub)).trans hb)

theorem nativeCorner_interior_matched_disk_inputs {Λ r0 δ B d Mmax η R:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)
    (hη:0<η)(hR:0<R)(hRη:4*R≤η/2)(hR1:4*R≤1/2)(hRπ:4*R≤Real.pi/24):
    ∃tmin≥2,∃N≥0,∀(S:Space)(T:GlobalTwist S)(left north:Bool)(t:ℝ),
      tmin≤t → S.Λ=Λ → r0≤S.μ*Real.pi/2 →
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B) →
      nativePolarNormalization S T r0 δ B d≤Mmax →
      ∀c∈cornerPackedRect (-1/2) (1/2) η (Real.pi/2-η),
      let q:=nativeCornerInteriorQ S T left north r0 B t c
      let p:=nativeCornerInteriorP S T left north r0 t c
      ContDiffOn ℝ ∞ p (ball 0 (4*R))∧ContDiffOn ℝ ∞ q (ball 0 (4*R))∧
      (∀z∈ball 0 (4*R),Δ q z≤0)∧
      (∫z in ball 0 (2*R),|q z|)≤N∧(∫z in ball 0 R,|p z|)≤N∧
      diskDirichletEnergy p 0 R≤N∧
      (∀z∈ball 0 (4*R),-Δ q z=
        if cornerInteriorUpper c then logCornerHorizonSourcePlane S T left north r0 (horizonAffine t 0 false c+z)
        else logCornerAxisSourcePlane S T left north r0 B (horizonAffine t 0 false c+z))∧
      (∀z∈ball 0 (4*R),nativeCornerInteriorSigma S T left north r0 t c z≤q z-p z+retainedCorrectionBound B):=by
  obtain ⟨tmin,htmin,N0,hN0,H⟩:=nativeCorner_normalized_window_uniform hΛ hr hry hrδ hδ hδπ hB hd hMmax
  let N:=N0+volume.real (ball (0:E₂) (2*R))
  refine ⟨tmin,htmin,N,by dsimp [N];positivity,?_⟩
  intro S T left north t ht hS hrx hb hM c hc q p
  let upper:=cornerInteriorUpper c
  let W:=cornerRetainedOrbitW S T left north upper r0 B
  let A:=cornerRetainedOrbitA S T left north upper r0
  let m:=nativeCornerRetainedReference S T left north r0 t
  let K:=cornerPackedRect (-1) 1 (cornerAnchorLower upper)
    (cornerAnchorLower upper+cornerAnchorWidth upper)
  let Φ:=horizonAffine (c 0) (c 1) false
  let q0:=cornerNormalizedPull 1 t W
  let p0:=cornerNormalizedPull 1 t A
  have ht2:2≤t:=htmin.trans ht
  have hx:r0<S.μ*Real.pi:=by linarith [mul_pos S.μ_pos Real.pi_pos]
  have hy:r0<Real.pi:=by linarith [Real.pi_pos]
  have bcoord(z:E₂)(hz:z∈closedBall 0 (4*R)):
      (Φ z)∈K∧0≤(cornerInteriorCenterEquiv t c z).1∧
      (cornerInteriorCenterEquiv t c z).2∈Ioo 0 (Real.pi/2):=by
    have hnorm:‖z‖≤4*R:=by simpa [mem_closedBall,dist_zero_right] using hz
    have h0:=abs_le.mp ((microscopic_coordinate_abs_le z 0).trans hnorm)
    have h1:=abs_le.mp ((microscopic_coordinate_abs_le z 1).trans hnorm)
    have hc0:c 0∈Icc (-1/2:ℝ) (1/2):=hc.1
    have hc1:c 1∈Icc η (Real.pi/2-η):=hc.2
    have HΦ:=horizonAffine_coords (c 0) (c 1) false z
    simp only [Bool.false_eq_true,ite_false] at HΦ
    rw [cornerInteriorCenterEquiv_apply]
    refine ⟨?_,by dsimp;linarith [hc0.1,h0.1],⟨by dsimp;linarith [hc1.1,h1.1],by dsimp;linarith [hc1.2,h1.2]⟩⟩
    change (Φ z) 0∈Icc (-1:ℝ) 1 ∧ (Φ z) 1∈Icc (cornerAnchorLower upper) (cornerAnchorLower upper+cornerAnchorWidth upper)
    rw [HΦ.1,HΦ.2]
    refine ⟨⟨by linarith [h0.1,hc0.1],by linarith [h0.2,hc0.2]⟩,?_⟩
    by_cases hθ:Real.pi/4<c 1
    · have e:upper=true:=by simp [upper,cornerInteriorUpper,hθ]
      rw [e]
      exact ⟨by simp [cornerAnchorLower];linarith [h1.1,Real.pi_pos],by simp [cornerAnchorLower,cornerAnchorWidth];linarith [h1.2,hc1.2]⟩
    · have e:upper=false:=by simp [upper,cornerInteriorUpper,hθ]
      rw [e]
      exact ⟨by simp [cornerAnchorLower];linarith [h1.1,hc1.1],
        by simp [cornerAnchorLower,cornerAnchorWidth];linarith [h1.2,le_of_not_gt hθ,Real.pi_pos]⟩
  have hsub:ball c (4*R)⊆K:=by
    intro z hz
    have he:Φ (z-c)=z:=by
      change horizonAffine (c 0) (c 1) false (z-c)=z
      rw [center_affine_eq_add];abel
    have hmem:z-c∈closedBall (0:E₂) (4*R):=by
      rw [mem_closedBall,dist_zero_right]
      have H:‖z-c‖<4*R:=by simpa [mem_ball,dist_eq_norm] using hz
      exact H.le
    rw [←he]
    exact (bcoord (z-c) hmem).1
  have hfields(z:E₂)(hz:z∈closedBall 0 (4*R)):
      let x:=cornerInteriorCenterEquiv t c z
      ContDiffAt ℝ ∞ W x∧ContDiffAt ℝ ∞ A x∧
      logCornerMap S.μ left north r0 x∈Exterior∧
      |logCornerB S T left north r0 x|≤B:=by
    let x:=cornerInteriorCenterEquiv t c z
    have hc':=bcoord z hz
    have hdom:=logCornerMap_interior S.μ_pos hr hx hy left north hc'.2.1 hc'.2.2
    have hcol:=logCornerMap_mem_collar S left north hr hx hy (z:=x) hc'.2.1 hc'.2.2
    have hb':|logCornerB S T left north r0 x|≤B:=by
      apply hb north _
      cases north <;> simp [relativeAxisCollar,relativeAxisCollarLower,relativeAxisCollarUpper] at hcol ⊢
      · exact ⟨hcol.1,by linarith [hcol.2.1],hcol.2.2⟩
      · exact ⟨hcol.1,hcol.2.1,hcol.2.2.trans hrδ⟩
    refine ⟨?_,?_,hdom,hb'⟩
    · by_cases e:upper=true
      · simpa [W,cornerRetainedOrbitW,e] using (logCornerw_reflected_smoothAt S T left north hr hx hy hc'.2.1
          ⟨hc'.2.2.1,hc'.2.2.2.trans (by linarith [Real.pi_pos])⟩)
      · simpa [W,cornerRetainedOrbitW,e] using (logCornerW_reflected_smoothAt S T left north hr hx hy (axisSquareEta B) hc'.2.1
          ⟨by linarith [hc'.2.2.1,Real.pi_pos],hc'.2.2.2⟩)
    · by_cases e:upper=true
      · simpa [A,cornerRetainedOrbitA,e] using (logCornerP_reflected_smoothAt S T left north hr hx hy hc'.2.1
          ⟨hc'.2.2.1,hc'.2.2.2.trans (by linarith [Real.pi_pos])⟩)
      · simpa [A,cornerRetainedOrbitA,e] using (logCornerA_reflected_smoothAt S T left north hr hx hy hc'.2.1
          ⟨by linarith [hc'.2.2.1,Real.pi_pos],hc'.2.2.2⟩)
  have hqeq:q=fun z=>q0 (Φ z)-m:=by
    funext z
    change W (cornerInteriorCenterEquiv t c z)-m=q0 (Φ z)-m
    simp [cornerInteriorCenterEquiv,q0,cornerNormalizedPull,Φ]
    rfl
  have hpeq:p=fun z=>p0 (Φ z)-m/2:=by
    funext z
    change A (cornerInteriorCenterEquiv t c z)-m/2=p0 (Φ z)-m/2
    simp [cornerInteriorCenterEquiv,p0,cornerNormalizedPull,Φ]
    rfl
  have hqs(z:E₂)(hz:z∈closedBall 0 (4*R)):ContDiffAt ℝ ∞ q z:=by
    rw [hqeq]
    exact ((cornerNormalizedPull_smoothAt 1 t (hfields z hz).1).comp z
      (horizonAffine_smooth (c 0) (c 1) false).contDiffAt).sub contDiffAt_const
  have hps(z:E₂)(hz:z∈closedBall 0 (4*R)):ContDiffAt ℝ ∞ p z:=by
    rw [hpeq]
    exact ((cornerNormalizedPull_smoothAt 1 t (hfields z hz).2.1).comp z
      (horizonAffine_smooth (c 0) (c 1) false).contDiffAt).sub contDiffAt_const
  obtain ⟨hQ,hDQ,hP,hDP,hSg,hDS,hExp⟩:=H S T left north upper t ht hS hrx hb hM
  have qmoment:=center_disk_moment c (R:=2*R) (K:=K) (N:=N0)
    (fun z hz=>hsub (ball_subset_ball (by linarith) hz))
    (fun z=>Real.rpow_nonneg (abs_nonneg (q0 z-m)) _) hQ.1 hQ.2
  have pmoment:=center_disk_moment c (R:=R) (K:=K) (N:=N0)
    (fun z hz=>hsub (ball_subset_ball (by linarith) hz))
    (fun z=>sq_nonneg (p0 z-m/2)) hP.1 hP.2
  have gmoment:=center_disk_moment c (R:=3*R) (K:=K) (N:=N0)
    (fun z hz=>hsub (ball_subset_ball (by linarith) hz))
    (fun z=>sq_nonneg ‖planarGradient p0 z‖) hDP.1 hDP.2
  have eqQ:(fun z=>|q z|^(3/2:ℝ))=(fun z=>|q0 z-m|^(3/2:ℝ))∘Φ:=by funext z;rw [hqeq];rfl
  have eqP:(fun z=>(p z)^2)=(fun z=>(p0 z-m/2)^2)∘Φ:=by funext z;rw [hpeq];rfl
  rw [←eqQ] at qmoment
  rw [←eqP] at pmoment
  have hqMoment:(∫z in ball (0:E₂) (2*R),|q z|^(3/2:ℝ))≤N0:=by simpa only [hqeq,Φ] using qmoment.2
  have hpMoment:(∫z in ball (0:E₂) R,p z^2)≤N0:=by simpa only [hpeq,Φ] using pmoment.2
  have hqOn:ContDiffOn ℝ ∞ q (ball 0 (4*R)):=fun z hz=>(hqs z (ball_subset_closedBall hz)).contDiffWithinAt
  have hpOn:ContDiffOn ℝ ∞ p (ball 0 (4*R)):=fun z hz=>(hps z (ball_subset_closedBall hz)).contDiffWithinAt
  have hqInt:IntegrableOn (fun z=>|q z|) (ball 0 (2*R)):=
    ((hqOn.continuousOn.mono (closedBall_subset_ball (by linarith))).abs.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hpInt:IntegrableOn (fun z=>|p z|) (ball 0 R):=
    ((hpOn.continuousOn.mono (closedBall_subset_ball (by linarith))).abs.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hqM:(∫z in ball 0 (2*R),|q z|)≤N:=by
    have hi:IntegrableOn (fun _:E₂=>(1:ℝ)) (ball 0 (2*R)):=integrableOn_const measure_ball_lt_top.ne
    have J:=setIntegral_mono_on hqInt (hi.add qmoment.1) measurableSet_ball
      (fun z _=>abs_le_one_add_threeHalves (q z))
    change (∫z in ball 0 (2*R),|q z|)≤∫z in ball 0 (2*R),1+|q z|^(3/2:ℝ) at J
    rw [integral_add hi qmoment.1,integral_const,smul_eq_mul,mul_one] at J
    simp only [measureReal_def,Measure.restrict_apply_univ] at J
    dsimp [N,measureReal_def]
    linarith [J,hqMoment]
  have hpM:(∫z in ball 0 R,|p z|)≤N:=by
    have hi:IntegrableOn (fun _:E₂=>(1:ℝ)) (ball 0 R):=integrableOn_const measure_ball_lt_top.ne
    have J:=setIntegral_mono_on hpInt (hi.add pmoment.1) measurableSet_ball
      (fun z _=>by change |p z|≤1+(p z)^2;rw [←sq_abs];nlinarith [sq_nonneg (|p z|-1/2)])
    change (∫z in ball 0 R,|p z|)≤∫z in ball 0 R,1+(p z)^2 at J
    rw [integral_add hi pmoment.1,integral_const,smul_eq_mul,mul_one] at J
    have hv:volume.real (ball (0:E₂) R)≤volume.real (ball (0:E₂) (2*R)):=
      measureReal_mono (ball_subset_ball (show R≤2*R by linarith)) (measure_ball_lt_top.ne)
    simp only [measureReal_def,Measure.restrict_apply_univ] at J hv
    dsimp [N,measureReal_def]
    linarith [J,hpMoment,hv]
  have hg(z:E₂)(hz:z∈ball 0 (3*R)):gradSq p z=‖planarGradient p0 (Φ z)‖^2:=by
    have hz4: z∈closedBall (0:E₂) (4*R):=ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)) hz
    have hP0:ContDiffAt ℝ ∞ p0 (Φ z):=cornerNormalizedPull_smoothAt 1 t (hfields z hz4).2.1
    have hP1:ContDiffAt ℝ ∞ (p0∘Φ) z:=hP0.comp z (horizonAffine_smooth (c 0) (c 1) false).contDiffAt
    rw [hpeq]
    have E:gradSq (fun w=>p0 (Φ w)-m/2) z=gradSq (p0∘Φ) z:=by
      unfold gradSq
      apply Finset.sum_congr rfl
      intro i _
      unfold partialDeriv
      change (fderiv ℝ (fun w:E₂=>(p0∘Φ) w-m/2) z (stdBasis i))^2=
        (fderiv ℝ (p0∘Φ) z (stdBasis i))^2
      rw [fderiv_sub_const]
    rw [E,horizonAffine_gradSq _ _ _ (hP0.differentiableAt (by simp))]
    exact (planarGradient_sq_eq_gradSq p0 (Φ z)).symm
  have hgM:diskDirichletEnergy p 0 R≤N:=by
    rw [diskDirichletEnergy_eq_gradSq,setIntegral_congr_fun measurableSet_ball hg]
    exact gmoment.2.trans (by dsimp [N];linarith [measureReal_nonneg (μ:=volume) (s:=ball (0:E₂) (2*R))])
  have hLap(z:E₂)(hz:z∈ball 0 (4*R)):
      Δ q z=conformalLaplacian 1 W (cornerInteriorCenterEquiv t c z):=by
    have hW0:ContDiffAt ℝ ∞ q0 (Φ z):=cornerNormalizedPull_smoothAt 1 t (hfields z (ball_subset_closedBall hz)).1
    have hW1:ContDiffAt ℝ ∞ (q0∘Φ) z:=hW0.comp z (horizonAffine_smooth (c 0) (c 1) false).contDiffAt
    rw [hqeq]
    change Laplacian.laplacian ((q0∘Φ)-(fun _ :E₂=>m)) z=_
    rw [(hW1.of_le (by simp)).laplacian_sub (contDiffAt_const (c:=m)),
      InnerProductSpace.laplacian_const,Pi.zero_apply,sub_zero,
      horizonAffine_laplacian _ _ _ hW0]
    have hw:ContDiffAt ℝ ∞ W (cornerShiftEquiv t (Φ z)):=(hfields z (ball_subset_closedBall hz)).1
    have H:=cornerNormalizedPull_laplacian 1 t hw
    change Δ (cornerNormalizedPull 1 t W) (Φ z)=conformalLaplacian 1 W (cornerShiftEquiv t (Φ z))
    simpa only [div_one] using H
  have hSource(z:E₂)(hz:z∈ball 0 (4*R)):-Δ q z=
      if upper then logCornerHorizonSourcePlane S T left north r0 (horizonAffine t 0 false c+z)
        else logCornerAxisSourcePlane S T left north r0 B (horizonAffine t 0 false c+z):=by
    rw [hLap z hz]
    have hf:ContDiffAt ℝ ∞ W (euclideanPlane (horizonAffine t 0 false c+z)):=by
      rw [←cornerInteriorCenterEquiv_plane]
      exact (hfields z (ball_subset_closedBall hz)).1
    by_cases e:upper=true
    · simp only [e,ite_true]
      have ew:W=logCornerw S T left north r0:=by simp [W,cornerRetainedOrbitW,e]
      unfold logCornerHorizonSourcePlane
      rw [←ew,cornerPacked_laplacian hf,←cornerInteriorCenterEquiv_plane]
    · simp only [e,ite_false]
      have ew:W=logCornerW S T left north r0 (axisSquareEta B):=by simp [W,cornerRetainedOrbitW,e]
      unfold logCornerAxisSourcePlane
      rw [←ew,cornerPacked_laplacian hf,←cornerInteriorCenterEquiv_plane]
  refine ⟨hpOn,hqOn,?_,hqM,hpM,hgM,hSource,?_⟩
  · intro z hz
    have hf:=hfields z (ball_subset_closedBall hz)
    have hdom: (horizonAffine t 0 false c+z)∈logCornerDifferenceDomain S left north r0:=by
      change logCornerMap S.μ left north r0 (euclideanPlane (horizonAffine t 0 false c+z))∈Exterior
      rw [←cornerInteriorCenterEquiv_plane]
      exact hf.2.2.1
    have hBt:|logCornerTwistPlane S T left north r0 (horizonAffine t 0 false c+z)|≤B:=by
      change |logCornerB S T left north r0 (euclideanPlane (horizonAffine t 0 false c+z))|≤B
      rw [←cornerInteriorCenterEquiv_plane]
      exact hf.2.2.2
    have hs:=logCorner_packed_sources_upper S T left north hr hB hdom hBt
    rw [←neg_nonneg,hSource z hz]
    by_cases e:upper=true
    · simp only [e,ite_true];exact hs.2.1
    · simp only [e,ite_false];exact hs.1
  · intro z hz
    have hf:=hfields z (ball_subset_closedBall hz)
    let x:=cornerInteriorCenterEquiv t c z
    change logCornerSigma S left north r0 x-m/2≤W x-m-(A x-m/2)+retainedCorrectionBound B
    by_cases e:upper=true
    · simp only [W,A,cornerRetainedOrbitW,cornerRetainedOrbitA,e,ite_true]
      rw [logCornerw_eq]
      linarith [retainedCorrectionBound_nonneg B]
    · simp [W,A,cornerRetainedOrbitW,cornerRetainedOrbitA,e]
      rw [logCornerW_eq]
      have hcB:=logCornerAxisCorrection_bound S T left north hf.2.2.2
      unfold logCornerAxisCorrection at hcB
      linarith [le_abs_self (Real.log (1+(logCornerB S T left north r0 x)^2)+axisSquareEta B*(logCornerB S T left north r0 x)^2),hcB]

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
