/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeTwistHarmonicAffine
public import TruthMines.Results.KerrDeSitterUniqueness.NativeAnalyticTwistContinuation
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLapseTubeGlobalCoordinate
import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.IndexTrace
import Mathlib.Tactic

/-! # From a true split tube and twist independence to spatial independence

Once Y is independent of the horizontal coordinate and has no critical
points, the actual normal trajectories have zero y-velocity. Their
orthogonal tangents then have zero x-velocity. The time-independent
axial radius and tangential metric of the true tube force V and the
physical conformal coefficient to be independent of x in an open
neighborhood. Analytic continuation propagates these genuine
derivative equalities throughout the interior.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Optical

namespace TruthMines.Results.KerrDeSitterUniqueness.RawCircular

variable {S:Space}(T:GlobalTwist S)
variable {β:ℝ→OrbitPlane}{φ:OrbitPlane→OrbitPlane}{δ:ℝ}
variable (F:LapseNormalFamily S β φ δ)
include F

theorem LapseNormalFamily.tube_spatial_xderiv
    (hJ:T.J≠0)(hY:∀p∈Exterior,orbD 0 T.Y p=0)
    (hc:∀s∈Ioo 0 1,lapseFlowMean S T φ (s,0)=0)
    (hm:∀t∈Ioo (-δ) δ,(∫s in (0:ℝ)..1,lapseFlowDensity S T φ (s,0))≤
      ∫s in (0:ℝ)..1,lapseFlowDensity S T φ (s,t))
    {z:OrbitPlane}(hz:z∈Ioo 0 1×ˢIoo (-δ) δ):
    orbD 0 S.V (φ z)=0∧orbD 0 S.a (φ z)=0:=by
  let D:=Ioo (0:ℝ) 1×ˢIoo (-δ) δ
  have Do:IsOpen D:=isOpen_Ioo.prod isOpen_Ioo
  have ht0:(0:ℝ)∈Ioo (-δ) δ:=⟨neg_lt_zero.mpr F.time_pos,F.time_pos⟩
  have reg(q:OrbitPlane)(hq:q∈D):ContDiffAt ℝ 3 φ q:=
    F.regular q ⟨Ioo_subset_Icc_self hq.1,hq.2⟩
  have inv(q:OrbitPlane)(hq:q∈D):=
    F.normal_invariants T hq ((F.minimum_rigidity T hc hm).2 q hq).2.2.2
      ((F.minimum_rigidity T hc hm).2 q hq).2.2.1
  have dt(q:OrbitPlane)(hq:q∈D):
      HasDerivAt (fun t=>φ (q.1,t)) (planeD 1 φ q) q.2:=
    planeD_time_section ((reg q hq).differentiableAt (by norm_num))
  have ds(q:OrbitPlane)(hq:q∈D):
      HasDerivAt (fun s=>φ (s,q.2)) (planeD 0 φ q) q.1:=
    planeD_space_section ((reg q hq).differentiableAt (by norm_num))
  have chain(q:OrbitPlane)(hq:q∈D){f:OrbitPlane→ℝ}(hf:DifferentiableAt ℝ f (φ q)):
      HasDerivAt (fun t=>f (φ (q.1,t)))
        ((planeD 1 φ q).1*orbD 0 f (φ q)+(planeD 1 φ q).2*orbD 1 f (φ q)) q.2:=by
    have H:=hf.hasFDerivAt.comp_hasDerivAt q.2 (dt q hq)
    change HasDerivAt (fun t=>f (φ (q.1,t))) (directional (planeD 1 φ q) f (φ q)) q.2 at H
    rw [directional_components] at H
    exact H
  have ty(q:OrbitPlane)(hq:q∈D):(planeD 1 φ q).2=0:=by
    have H:orbD 1 T.Y (φ q)≠0:=fun e=>RadialLift.nativeOrbitTwist_noncritical S T hJ
      (F.interiorImage hq) ⟨hY _ (F.interiorImage hq),e⟩
    have E:((planeD 1 φ q).1*orbD 0 T.Y (φ q)+(planeD 1 φ q).2*orbD 1 T.Y (φ q))=0:=
      (chain q hq (T.smooth.differentiable (by simp) _)).unique (inv q hq).2
    rw [hY _ (F.interiorImage hq),mul_zero,zero_add] at E
    exact (mul_eq_zero.mp E).resolve_right H
  have tx(q:OrbitPlane)(hq:q∈D):(planeD 1 φ q).1≠0:=by
    intro h
    have E:planeD 1 φ q=0:=Prod.ext h (ty q hq)
    have H:conformalAreaPair S.μ (fun p=>S.a p-Real.log (S.U p)) (φ q) (planeD 1 φ q) (planeD 1 φ q)=1:=
      F.unit q ⟨Ioo_subset_Icc_self hq.1,hq.2⟩
    rw [E] at H
    simp [conformalAreaPair] at H
  have sx(q:OrbitPlane)(hq:q∈D):(planeD 0 φ q).1=0:=by
    have H:conformalAreaPair S.μ (fun p=>S.a p-Real.log (S.U p)) (φ q) (planeD 0 φ q) (planeD 1 φ q)=0:=
      F.orth q ⟨Ioo_subset_Icc_self hq.1,hq.2⟩
    simp only [conformalAreaPair,smul_apply,smul_eq_mul,flatAreaPair_apply,ty q hq,mul_zero,add_zero] at H
    have E:0≠Real.exp (2*(S.a (φ q)-Real.log (S.U (φ q)))):=ne_comm.mp (Real.exp_ne_zero _)
    have h:= (mul_eq_zero.mp H).resolve_left E.symm
    have h':=(mul_eq_zero.mp h).resolve_right (tx q hq)
    exact (mul_eq_zero.mp h').resolve_left (pow_ne_zero _ S.μ_pos.ne')
  have sy(q:OrbitPlane)(hq:q∈D):(planeD 0 φ q).2≠0:=by
    intro h
    exact F.tangent_nonzero q ⟨Ioo_subset_Icc_self hq.1,hq.2⟩ (Prod.ext (sx q hq) h)
  have vx:orbD 0 S.V (φ z)=0:=by
    have E:= (chain z hz ((V_smooth S).differentiable (by simp) _)).unique (inv z hz).1
    rw [ty z hz,zero_mul,add_zero] at E
    exact (mul_eq_zero.mp E).resolve_left (tx z hz)
  have yc(q:OrbitPlane)(hq:q∈D):(φ q).2=(φ (q.1,0)).2:=
    tube_const_time (f:=fun q=>(φ q).2) F.time_pos (fun p hp=>by
      have H:HasDerivAt (fun t=>(φ (p.1,t)).2) (planeD 1 φ p).2 p.2:=(dt p hp).snd
      rw [ty p hp] at H
      exact H) hq
  have syc(q:OrbitPlane)(hq:q∈D):(planeD 0 φ q).2=(planeD 0 φ (q.1,0)).2:=by
    have E:(fun s=>(φ (s,q.2)).2)=ᶠ[𝓝 q.1] fun s=>(φ (s,0)).2:=by
      filter_upwards [isOpen_Ioo.mem_nhds hq.1] with s hs
      exact yc (s,q.2) ⟨hs,hq.2⟩
    have H:HasDerivAt (fun s=>(φ (s,q.2)).2) (planeD 0 φ q).2 q.1:=(ds q hq).snd
    have H₀:HasDerivAt (fun s=>(φ (s,0)).2) (planeD 0 φ (q.1,0)).2 q.1:=(ds (q.1,0) ⟨hq.1,ht0⟩).snd
    exact H.unique (H₀.congr_of_eventuallyEq E)
  have ac(q:OrbitPlane)(hq:q∈D):S.a (φ q)=S.a (φ (q.1,0)):=by
    have H: lapseTubeMetric S φ q 0 0=lapseTubeMetric S φ (q.1,0) 0 0:=
      (F.tube_metric_rigid T hc hm hq).1
    simp only [lapseTubeMetric,conformalAreaPair,smul_apply,smul_eq_mul,flatAreaPair_apply,
      sx q hq,sx (q.1,0) ⟨hq.1,ht0⟩,mul_zero,zero_add,syc q hq] at H
    have L:= (mul_right_cancel₀ (mul_ne_zero (sy (q.1,0) ⟨hq.1,ht0⟩) (sy (q.1,0) ⟨hq.1,ht0⟩)) H)
    have K:=Real.exp_injective L
    linarith
  have E:(fun t=>S.a (φ (z.1,t)))=ᶠ[𝓝 z.2] fun _=>S.a (φ (z.1,0)):=by
    filter_upwards [isOpen_Ioo.mem_nhds hz.2] with t ht
    exact ac (z.1,t) ⟨hz.1,ht⟩
  have Ha:=chain z hz (S.a_smooth.differentiable (by simp) _)
  have Hb:= (hasDerivAt_const z.2 (S.a (φ (z.1,0)))).congr_of_eventuallyEq E
  have e:=Ha.unique Hb
  rw [ty z hz,zero_mul,add_zero] at e
  exact ⟨vx,(mul_eq_zero.mp e).resolve_left (tx z hz)⟩

/-- Propagation of both spatial derivative identities from one actual
open tube via the identity principle. -/
theorem LapseNormalFamily.analytic_spatial_independence
    (hJ:T.J≠0)(hY:∀p∈Exterior,orbD 0 T.Y p=0)
    (hc:∀s∈Ioo 0 1,lapseFlowMean S T φ (s,0)=0)
    (hm:∀t∈Ioo (-δ) δ,(∫s in (0:ℝ)..1,lapseFlowDensity S T φ (s,0))≤
      ∫s in (0:ℝ)..1,lapseFlowDensity S T φ (s,t))
    (hv:AnalyticOnNhd ℝ S.V Exterior)(ha:AnalyticOnNhd ℝ S.a Exterior):
    ∀p∈Exterior,orbD 0 S.V p=0∧orbD 0 S.a p=0:=by
  let z:OrbitPlane:=(1/2,0)
  have hz:z∈Ioo 0 1×ˢIoo (-δ) δ:=⟨by norm_num,⟨neg_lt_zero.mpr F.time_pos,F.time_pos⟩⟩
  have hz':z∈Icc 0 1×ˢIoo (-δ) δ:=⟨Ioo_subset_Icc_self hz.1,hz.2⟩
  obtain ⟨J,Js,Jleft,Jright⟩:=wavefront_local_inverse (F.regular z hz')
    (F.tangent_nonzero z hz') (F.unit z hz') (F.orth z hz')
  have T0:=Js.continuousAt.tendsto
  rw [Jleft.self_of_nhds] at T0
  have H:∀ᶠ p in 𝓝 (φ z),orbD 0 S.V p=0∧orbD 0 S.a p=0:=by
    filter_upwards [T0.eventually ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hz),Jright] with p hp e
    have H:=F.tube_spatial_xderiv T hJ hY hc hm hp
    rwa [e] at H
  have A:AnalyticOnNhd ℝ (orbD 0 S.V) Exterior:=fun p hp=>
    ((ContinuousLinearMap.apply ℝ ℝ (planarBasis 0)).analyticAt _).comp (hv p hp).fderiv
  have B:AnalyticOnNhd ℝ (orbD 0 S.a) Exterior:=fun p hp=>
    ((ContinuousLinearMap.apply ℝ ℝ (planarBasis 0)).analyticAt _).comp (ha p hp).fderiv
  have pre:IsPreconnected Exterior:=((convex_Ioo _ _).prod (convex_Ioo _ _)).isPreconnected
  have A':EqOn (orbD 0 S.V) (fun _=>0) Exterior:=
    A.eqOn_of_preconnected_of_eventuallyEq (fun _ _=>analyticAt_const) pre (F.interiorImage hz) (H.mono fun _ h=>h.1)
  have B':EqOn (orbD 0 S.a) (fun _=>0) Exterior:=
    B.eqOn_of_preconnected_of_eventuallyEq (fun _ _=>analyticAt_const) pre (F.interiorImage hz) (H.mono fun _ h=>h.2)
  exact fun p hp=>⟨A' hp,B' hp⟩

end TruthMines.Results.KerrDeSitterUniqueness.RawCircular
