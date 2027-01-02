/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerMatchedEdgeGeometry
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerMatchedMeansFromAnchors
import Mathlib.Tactic

/-! # Actual uniform matched edge disk moments

Reflect the actual one-sided matched rectangle moments across the
appropriate physical edge. The constant shift in the regular field
preserves its genuine Dirichlet density. These are the disk inputs
to the strict trace-mass threshold, except for the trace integral
itself, which must be obtained by the boundary current argument.
-/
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

theorem nativeCornerMatchedEdge_disk_bounds {Λ r0 δ B d Mmax:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax):
    ∃tmin≥2,∃N≥0,∀(S:Space)(T:GlobalTwist S)(left north upper:Bool)(t:ℝ),
      tmin≤t → S.Λ=Λ → r0≤S.μ*Real.pi/2 →
      (∀north p,p∈relativeAxisCollar north δ → |nativeAxisNormalizedTwist S T north p|≤B) →
      nativePolarNormalization S T r0 δ B d≤Mmax →
      let R:=Real.pi/64
      let q:=nativeCornerMatchedEdgeQ S T left north upper r0 B t
      let p:=nativeCornerMatchedEdgeP S T left north upper r0 t
      ContDiffOn ℝ ∞ q (ball 0 (4*R)) ∧ ContDiffOn ℝ ∞ p (ball 0 (4*R)) ∧
      (∀z∈ball 0 (3*R),Δ q z≤0)∧
      (IntegrableOn (fun z=>|q z|) (ball 0 (3*R)) ∧ (∫z in ball 0 (3*R),|q z|)≤N)∧
      (IntegrableOn (fun z=>|p z|) (ball 0 (3*R)) ∧ (∫z in ball 0 (3*R),|p z|)≤N)∧
      (IntegrableOn (gradSq p) (ball 0 (3*R)) ∧ (∫z in ball 0 (3*R),gradSq p z)≤N):=by
  obtain ⟨tmin,htmin,N0,hN0,H⟩:=nativeCorner_normalized_window_uniform hΛ hr hry hrδ hδ hδπ hB hd hMmax
  let R:=Real.pi/64
  have hR:0<R:=by dsimp [R];positivity
  have hsmall:4*R≤Real.pi/16:=by dsimp [R];ring_nf;exact le_rfl
  have hsmall':3*R≤Real.pi/16:=by dsimp [R];linarith [Real.pi_pos]
  let U:=ball (0:E₂) (3*R)
  let N:=volume.real U+2*N0
  refine ⟨tmin,htmin,N,by dsimp [N];positivity,?_⟩
  intro S T left north upper t ht hS hrx hb hM
  have ht2:2≤t:=htmin.trans ht
  have hx:r0<S.μ*Real.pi:=by linarith [mul_pos S.μ_pos Real.pi_pos]
  have hy:r0<Real.pi:=by linarith [Real.pi_pos]
  have hbr:∀p∈relativeAxisCollar north r0,|nativeAxisNormalizedTwist S T north p|≤B:=by
    intro p hp
    apply hb north p
    cases north <;> simp [relativeAxisCollar,relativeAxisCollarLower,relativeAxisCollarUpper] at hp ⊢
    · exact ⟨hp.1,by linarith [hp.2.1],hp.2.2⟩
    · exact ⟨hp.1,hp.2.1,hp.2.2.trans hrδ⟩
  let q:=nativeCornerMatchedEdgeQ S T left north upper r0 B t
  let p:=nativeCornerMatchedEdgeP S T left north upper r0 t
  let A:=cornerRetainedOrbitA S T left north upper r0
  let W:=cornerRetainedOrbitW S T left north upper r0 B
  let m:=nativeCornerRetainedReference S T left north r0 t
  let l:=cornerAnchorLower upper
  let u:=l+cornerAnchorWidth upper
  let K:=cornerPackedRect (-1) 1 l u
  let I:=Icc (t-1) (t+1)×ˢ Icc l u
  let e:=cornerNormalOffset upper
  let Fq:=fun v:OrbitPlane=>|W v-m|^(3/2:ℝ)
  let Fp:=fun v:OrbitPlane=>(A v-m/2)^2
  let Fg:=fun v:OrbitPlane=>conformalDot 1 A A v
  have hfs(z:E₂)(hz:z∈closedBall 0 (4*R)):=
    nativeCornerMatchedEdge_fields S T left north upper hr hx hy hB hbr hsmall ht2 hz
  have hq:ContDiffOn ℝ ∞ q (ball 0 (4*R)):=fun z hz=>(hfs z (ball_subset_closedBall hz)).2.1.contDiffWithinAt
  have hp:ContDiffOn ℝ ∞ p (ball 0 (4*R)):=fun z hz=>(hfs z (ball_subset_closedBall hz)).1.contDiffWithinAt
  have hsub:ball (0:E₂) (3*R)⊆closedBall 0 (4*R):=ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  obtain ⟨hQ,hDQ,hP,hDP,hSg,hDS,hExp⟩:=H S T left north upper t ht hS hrx hb hM
  have hWr:W∘cornerThetaReflect e=W:=by
    cases upper
    · exact logCornerW_reflect_axis S T left north r0 (axisSquareEta B)
    · exact logCornerw_reflect_horizon S T left north r0
  have hAr:A∘cornerThetaReflect e=A:=by
    cases upper
    · exact logCornerA_reflect_axis S T left north r0
    · exact logCornerP_reflect_horizon S T left north r0
  have eqQ:cornerNormalizedPull 1 t Fq=(fun z=>|cornerNormalizedPull 1 t W z-m|^(3/2:ℝ)):=by
    funext z
    simp [cornerNormalizedPull,Fq]
  have eqP:cornerNormalizedPull 1 t Fp=(fun z=>(cornerNormalizedPull 1 t A z-m/2)^2):=by
    funext z
    simp [cornerNormalizedPull,Fp]
  have hQm:=cornerMatchedEdge_disk_moment upper t Fq (R:=3*R) (N:=N0) (by positivity) hsmall'
    (fun v _=>by
      have E:W (cornerThetaReflect (cornerNormalOffset upper) v)=W v:=congrFun hWr v
      dsimp [Fq];rw [E]) (fun _=>Real.rpow_nonneg (abs_nonneg _) _)
    (by rw [eqQ];exact hQ.1) (by simp only [eqQ];exact hQ.2)
  have hPm:=cornerMatchedEdge_disk_moment upper t Fp (R:=3*R) (N:=N0) (by positivity) hsmall'
    (fun v _=>by
      have E:A (cornerThetaReflect (cornerNormalOffset upper) v)=A v:=congrFun hAr v
      dsimp [Fp];rw [E]) (fun _=>sq_nonneg _)
    (by rw [eqP];exact hP.1) (by simp only [eqP];exact hP.2)
  have hAs(v:OrbitPlane)(hv:v∈I):ContDiffAt ℝ ∞ A v:=by
    have ht':0≤v.1:=by linarith [hv.1.1]
    cases upper
    · have hθ:v.2∈Icc 0 (Real.pi/3):=by simpa [l,u,cornerAnchorLower,cornerAnchorWidth] using hv.2
      exact logCornerA_reflected_smoothAt S T left north hr hx hy ht'
        ⟨by linarith [hθ.1,Real.pi_pos],by linarith [hθ.2,Real.pi_pos]⟩
    · have hθ:v.2∈Icc (Real.pi/10) (Real.pi/2):=by
        have hu:u=Real.pi/2:=by simp [u,l,cornerAnchorLower,cornerAnchorWidth]
        simpa [l,hu,cornerAnchorLower] using hv.2
      exact logCornerP_reflected_smoothAt S T left north hr hx hy ht'
        ⟨by linarith [hθ.1,Real.pi_pos],by linarith [hθ.2,Real.pi_pos]⟩
  have hAsr(v:OrbitPlane)(hv:v∈I):ContDiffAt ℝ ∞ A (cornerThetaReflect e v):=by
    have ht':0≤(cornerThetaReflect e v).1:=by change 0≤v.1;linarith [hv.1.1]
    cases upper
    · have hθ:v.2∈Icc 0 (Real.pi/3):=by simpa [l,u,cornerAnchorLower,cornerAnchorWidth] using hv.2
      apply logCornerA_reflected_smoothAt S T left north hr hx hy ht'
      change 2*0-v.2∈Ioo (-(Real.pi/2)) (Real.pi/2)
      exact ⟨by linarith [hθ.2,Real.pi_pos],by linarith [hθ.1,Real.pi_pos]⟩
    · have hθ:v.2∈Icc (Real.pi/10) (Real.pi/2):=by
        have hu:u=Real.pi/2:=by simp [u,l,cornerAnchorLower,cornerAnchorWidth]
        simpa [l,hu,cornerAnchorLower] using hv.2
      apply logCornerP_reflected_smoothAt S T left north hr hx hy ht'
      change 2*(Real.pi/2)-v.2∈Ioo 0 Real.pi
      exact ⟨by linarith [hθ.2,Real.pi_pos],by linarith [hθ.1,Real.pi_pos]⟩
  have hgpar(v:OrbitPlane)(hv:v∈I):Fg (cornerThetaReflect e v)=Fg v:=by
    have E:=cornerThetaReflect_dot e ((hAsr v hv).differentiableAt (by simp))
    rw [hAr] at E
    exact E.symm
  have hpre:cornerShiftEquiv t ⁻¹' I=K:=by
    simpa only [I,K,sub_eq_add_neg] using cornerShift_preimage_packedRect t (-1) 1 l u
  have eqG(z:E₂)(hz:z∈K):
      cornerNormalizedPull 1 t Fg z=‖planarGradient (cornerNormalizedPull 1 t A) z‖^2:=by
    have hv:cornerShiftEquiv t z∈I:=by rw [←hpre] at hz;exact hz
    rw [cornerNormalizedPull_planarGradient_sq 1 t ((hAs _ hv).differentiableAt (by simp))]
    simp [cornerNormalizedPull,Fg]
  have hK:MeasurableSet K:=(cornerPackedRect_compact _ _ _ _).measurableSet
  have hgI:IntegrableOn (cornerNormalizedPull 1 t Fg) K:=
    hDP.1.congr_fun (fun z hz=>(eqG z hz).symm) hK
  have hgB:(∫z in K,cornerNormalizedPull 1 t Fg z)≤N0:=by
    rw [setIntegral_congr_fun hK eqG]
    exact hDP.2
  have hGm:=cornerMatchedEdge_disk_moment upper t Fg (R:=3*R) (N:=N0) (by positivity) hsmall'
    hgpar (fun _=>conformalGradientEnergy_nonneg 1 A _) hgI hgB
  have hQeq:cornerMatchedEdgePull upper t Fq=(fun z=>|q z|^(3/2:ℝ)):=rfl
  have hPeq:cornerMatchedEdgePull upper t Fp=(fun z=>(p z)^2):=rfl
  rw [hQeq] at hQm
  rw [hPeq] at hPm
  have hGeq(z:E₂)(hz:z∈U):cornerMatchedEdgePull upper t Fg z=gradSq p z:=
    ((hfs z (hsub hz)).2.2.2).symm
  have hGi:IntegrableOn (gradSq p) U:=hGm.1.congr_fun hGeq measurableSet_ball
  have hGb:(∫z in U,gradSq p z)≤2*N0:=by rw [←setIntegral_congr_fun measurableSet_ball hGeq];exact hGm.2
  have hclosed:closedBall (0:E₂) (3*R)⊆ball 0 (4*R):=closedBall_subset_ball (by linarith)
  have hqi:IntegrableOn (fun z=>|q z|) U:=
    ((hq.continuousOn.mono hclosed).abs.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hpi:IntegrableOn (fun z=>|p z|) U:=
    ((hp.continuousOn.mono hclosed).abs.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hone:IntegrableOn (fun _:E₂=>(1:ℝ)) U:=integrableOn_const (measure_ball_lt_top.ne)
  have hqb:(∫z in U,|q z|)≤N:=by
    calc
      _≤∫z in U,1+|q z|^(3/2:ℝ):=setIntegral_mono_on hqi (hone.add hQm.1) measurableSet_ball
        (fun z _=>abs_le_one_add_threeHalves (q z))
      _=volume.real U+(∫z in U,|q z|^(3/2:ℝ)):=by
        rw [integral_add hone hQm.1,integral_const,smul_eq_mul,mul_one];simp [measureReal_def]
      _≤N:=add_le_add_right hQm.2 _
  have hpb:(∫z in U,|p z|)≤N:=by
    calc
      _≤∫z in U,1+(p z)^2:=setIntegral_mono_on hpi (hone.add hPm.1) measurableSet_ball
        (fun z _=>by rw [←sq_abs];nlinarith [sq_nonneg (|p z|-1/2)])
      _=volume.real U+(∫z in U,(p z)^2):=by
        rw [integral_add hone hPm.1,integral_const,smul_eq_mul,mul_one];simp [measureReal_def]
      _≤N:=add_le_add_right hPm.2 _
  exact ⟨hq,hp,fun z hz=>(hfs z (hsub hz)).2.2.1,⟨hqi,hqb⟩,⟨hpi,hpb⟩,
    ⟨hGi,hGb.trans (by dsimp [N];linarith [measureReal_nonneg (μ:=volume) (s:=U)])⟩⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
