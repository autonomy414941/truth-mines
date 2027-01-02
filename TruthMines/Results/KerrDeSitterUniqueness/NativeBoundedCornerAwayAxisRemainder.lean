/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeAwayAxisPhysicalQSourceBounds
public import TruthMines.Results.KerrDeSitterUniqueness.NativeAwayAxisSigmaFirstJet
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerAxisTransport
public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisReflectedPotentials
import Mathlib.Tactic

/-! # Bounded logarithmic corner away from its angular axis

On bounded logarithmic time and the closed angular band away from zero,
the physical angular distance from both axes has a uniform positive
floor. Pull back the verified physical Q source and conformal gradient
bounds, including the regular horizon endpoint of the band.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory
open scoped Topology ContDiff Laplacian
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.NativeFiniteConstraint

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- For all members of the fixed class, the actual G source and Sigma
gradient are uniformly bounded on the bounded corner band away from
its angular axis. The source sign includes the regular horizon. -/
theorem fixedSpin_boundedCorner_awayAxis_qSigma_bounds {Λ J A r0 L:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hr:0<r0)(hry:r0≤Real.pi/3)(hL:0≤L):
    ∃ C≥0,∀ (S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A→S.horizonAreaRight≤A → r0≤S.μ*Real.pi/2 →
      ∀ (left north:Bool)(z:E₂),z 0∈Icc 0 L→z 1∈Icc (Real.pi/12) (Real.pi/2)→
      0≤ -conformalLaplacian 1 (logCornerw S T left north r0) (euclideanPlane z) ∧
      -conformalLaplacian 1 (logCornerw S T left north r0) (euclideanPlane z)≤C ∧
      logCornerAxisGradient S left north r0 z≤C:=by
  let rmin:=r0*Real.exp (-L)
  let δ:=rmin*Real.sin (Real.pi/12)/2
  have hrmin:0<rmin:=by dsimp [rmin]; positivity
  have hRmin:rmin≤r0:=by
    dsimp [rmin]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hL)) hr.le
  have hsin:0<Real.sin (Real.pi/12):=Real.sin_pos_of_pos_of_lt_pi
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hδ:0<δ:=by dsimp [δ]; positivity
  have hδR:δ≤r0/2:=by
    have H:=mul_le_mul_of_nonneg_left (Real.sin_le_one (Real.pi/12)) hrmin.le
    dsimp [δ]
    linarith
  have hδ':δ<Real.pi/2:=by linarith [Real.pi_pos]
  obtain ⟨Q,hQ,HQ⟩:=fixedSpin_awayAxis_physical_Q_source_bounds (A:=A) hΛ hJ hδ hδ'
  obtain ⟨B,hB,HB⟩:=fixedSpin_awayAxis_physical_sigma_gradient_bounds (A:=A) hΛ hJ hδ hδ'
  let C:=max (r0^2*Q) (r0*B+1)
  have hC:0≤C:=(mul_nonneg (sq_nonneg _) hQ).trans (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro S T hS hT hLe hRi hrx left north z ht hθ
  let r:=logCornerRadius r0 (euclideanPlane z)
  let x:=logCornerX r0 (euclideanPlane z)
  let y:=logCornerY r0 (euclideanPlane z)
  let p:=logCornerMap S.μ left north r0 (euclideanPlane z)
  let w:=logCornerPhysicalMap S left north r0 z
  let f:OrbitPlane→ℝ:=(actualTargetBackground S T).q
  have hrp:0<r:=logCornerRadius_pos hr _
  have hrU:r≤r0:=logCornerRadius_le hr.le ht.1
  have hrL:rmin≤r:=by
    change r0*Real.exp (-L)≤r0*Real.exp (-z 0)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ht.2)) hr.le
  have hx:0≤x:=by
    change 0≤r*Real.cos (z 1)
    exact mul_nonneg hrp.le (Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [hθ.1,Real.pi_pos],hθ.2⟩)
  have hxR:x≤r:=by
    change r*Real.cos (z 1)≤r
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.cos_le_one (z 1)) hrp.le
  have hsinL:Real.sin (Real.pi/12)≤Real.sin (z 1):=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hθ.2 hθ.1
  have hyL:2*δ≤y:=by
    change 2*δ≤r*Real.sin (z 1)
    have H:=mul_le_mul hrL hsinL hsin.le hrp.le
    dsimp [δ]
    linarith
  have hyR:y≤r:=by
    change r*Real.sin (z 1)≤r
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.sin_le_one (z 1)) hrp.le
  have hX:0≤x/S.μ ∧ x/S.μ≤Real.pi:=
    ⟨div_nonneg hx S.μ_pos.le,(div_le_iff₀ S.μ_pos).mpr (by linarith [hxR,hrU,mul_pos S.μ_pos Real.pi_pos])⟩
  have hp:p∈Icc 0 Real.pi×ˢIcc δ (Real.pi-δ):=by
    change (logCornerSide left+logCornerSign left*x/S.μ,logCornerSide north+logCornerSign north*y)
      ∈Icc 0 Real.pi×ˢIcc δ (Real.pi-δ)
    cases left <;> cases north <;> simp only [logCornerSide,logCornerSign,Bool.false_eq_true,
      ite_false,ite_true,one_mul,zero_add,neg_mul,neg_div] <;> constructor <;> constructor <;>
      linarith [hX.1,hX.2,hrU,hyR,hyL,hδ,hδR,hry,Real.pi_pos]
  have hpY:p.2∈Ioo (0:ℝ) Real.pi:=⟨hδ.trans_le hp.2.1,by linarith [hp.2.2]⟩
  have hw0:w 0∈Icc 0 (S.μ*Real.pi):=by
    change S.μ*p.1∈Icc 0 (S.μ*Real.pi)
    exact ⟨mul_nonneg S.μ_pos.le hp.1.1,mul_le_mul_of_nonneg_left hp.1.2 S.μ_pos.le⟩
  have hw1:w 1∈Icc δ (Real.pi-δ):=hp.2
  have hQw:=HQ S T hS hT hLe hRi w hw0 hw1
  have hV:0<S.V p:=mul_pos (Real.sin_pos_of_pos_of_lt_pi hpY.1 hpY.2) (vProfile_pos S p)
  have hf:ContDiffAt ℝ ∞ f p:=by
    rw [show f=fun v=>S.a v+Real.log (S.V v) from nativeRegularFields_conformalLogField S T]
    exact S.a_smooth.contDiffAt.add ((V_smooth S).contDiffAt.log hV.ne')
  have hLap:conformalLaplacian 1 (logCornerw S T left north r0) (euclideanPlane z)=
      r^2*Δ (physicalCoord S T 2) w:=by
    let m:=logCornerMap S.μ left north r0
    have hfs:ContDiffAt ℝ ∞ (f∘m) (euclideanPlane z):=
      (show ContDiffAt ℝ ∞ f (m (euclideanPlane z)) from hf).comp (euclideanPlane z)
        (logCornerMap_smooth S.μ left north r0).contDiffAt
    have hrs:ContDiffAt ℝ ∞ (fun v=>Real.log (logCornerRadius r0 v)) (euclideanPlane z):=
      (logCorner_logRadius_smooth hr).contDiffAt
    have hlin:conformalLaplacian 1 (fun v=>(f∘m) v+Real.log (logCornerRadius r0 v)) (euclideanPlane z)=
        conformalLaplacian 1 (f∘m) (euclideanPlane z)+
        conformalLaplacian 1 (fun v=>Real.log (logCornerRadius r0 v)) (euclideanPlane z):=by
      simpa only [one_mul] using conformalLap_linear 1 1
        (hfs.of_le (by simp : (2:ℕ∞ω)≤∞)) (hrs.of_le (by simp : (2:ℕ∞ω)≤∞))
    change conformalLaplacian 1 (fun v=>(f∘m) v+Real.log (logCornerRadius r0 v)) (euclideanPlane z)=_
    rw [hlin,logCorner_logRadius_laplacian hr,add_zero,logCornerPull_laplacian S.μ r0 left north hf]
    have hwq:ContDiffAt ℝ ∞ f (physicalTargetPoint S w):=by
      rwa [logCornerPhysicalMap_target]
    have H:=physicalTargetScalar_laplacian_at S hwq
    rw [logCornerPhysicalMap_target] at H
    rw [←H]
    rfl
  have hG:0≤ -conformalLaplacian 1 (logCornerw S T left north r0) (euclideanPlane z) ∧
      -conformalLaplacian 1 (logCornerw S T left north r0) (euclideanPlane z)≤r0^2*Q:=by
    rw [hLap,←mul_neg]
    exact ⟨mul_nonneg (sq_nonneg _) hQw.1,
      mul_le_mul (by nlinarith) hQw.2 hQw.1 (sq_nonneg _)⟩
  have hB' := (HB S T hS hT hLe hRi p hp).2
  have hGrad:nativeOpenAxisGradient S (physicalTargetPoint S w)≤B:=by
    rw [nativeOpenAxisGradient_eq_physical_fderiv]
    exact hB'
  have hGrad' := (logCornerAxisGradient_compare S left north hr z).1
  have hMul:r*nativeOpenAxisGradient S (physicalTargetPoint S w)≤r0*B:=
    (mul_le_mul_of_nonneg_left hGrad hrp.le).trans (mul_le_mul_of_nonneg_right hrU hB)
  change logCornerAxisGradient S left north r0 z≤r*nativeOpenAxisGradient S (physicalTargetPoint S w)+1 at hGrad'
  have hGradB:logCornerAxisGradient S left north r0 z≤r0*B+1:=by linarith
  exact ⟨hG.1,hG.2.trans (le_max_left _ _),hGradB.trans (le_max_right _ _)⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
