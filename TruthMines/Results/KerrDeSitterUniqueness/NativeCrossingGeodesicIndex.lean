/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCrossingNegativeIndex
public import TruthMines.Results.KerrDeSitterUniqueness.NativeTwistNoncritical
import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.IndexTrace
import Mathlib.Tactic

/-! # Native strict-negative index on a transverse crossing piece

The genuine Einstein orbit metric is used on the open half. Smoothness
at the nonpolar crossing is sufficient; at a possibly collapsed other
end only continuity and zero radius are required.
-/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric

namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open Optical Bochner

private theorem local_direction_smooth {f:OrbitPlane→ℝ}{p:OrbitPlane}
    (h:ContDiffAt ℝ ∞ f p)(i:Fin 2):
    ContDiffAt ℝ ∞ (orbitD i f) p:=
  directional_contDiffAt (n:=∞) (planarBasis i) (by simpa only [show (∞:ℕ∞ω)+1=∞ by simp] using h)

theorem nativePotential_continuousAt (S:Space)(T:GlobalTwist S)
    {q:ℝ→OrbitPlane}{t:ℝ}(hq:ContDiffAt ℝ ∞ q t)(hV:S.V (q t)≠0):
    ContinuousAt (fun s=>nativeOpticalPotential S T (q s) (deriv q s)) t:=by
  let F:=nativeAreaFields S T
  have L:ContDiffAt ℝ ∞ (logRadius F) (q t):=(V_smooth S).contDiffAt.log hV
  have Q:ContinuousAt (deriv q) t:=(hq.continuousAt_fderiv (by simp)).clm_apply (continuousAt_const (y:=(1:ℝ)))
  have Y (i:Fin 2):ContinuousAt (fun s=>rotationComponent F (q s) i) t:=
    (((orbD_smooth T.smooth i).continuous.continuousAt).comp hq.continuousAt).div
      (((V_smooth S).continuous.continuousAt.comp hq.continuousAt).pow 2) (pow_ne_zero _ hV)
  have A(i:Fin 2):ContinuousAt (fun s=>orbitD i (logRadius F) (q s)) t:=
    (local_direction_smooth L i).continuousAt.comp hq.continuousAt
  unfold nativeOpticalPotential
  dsimp only
  simp only [rotateCov,show (1:Fin 2)≠0 by decide,ite_false]
  change ContinuousAt (fun s=>2*((deriv q s).1*(S.μ*orbitD 1 (logRadius F) (q s))+
    (deriv q s).2*(-S.μ⁻¹*orbitD 0 (logRadius F) (q s)))^2+
    ((deriv q s).1*(S.μ*rotationComponent F (q s) 1)+
      (deriv q s).2*(-S.μ⁻¹*rotationComponent F (q s) 0))^2/2) t
  exact (((Q.fst.mul ((A 1).const_mul _)).add (Q.snd.mul ((A 0).const_mul _))).pow 2 |>.const_mul 2).add
    ((((Q.fst.mul ((Y 1).const_mul _)).add (Q.snd.mul ((Y 0).const_mul _))).pow 2).div_const 2)

theorem nativeGauss_continuousAt (S:Space)(T:GlobalTwist S)
    {q:ℝ→OrbitPlane}{t:ℝ}(hq:ContinuousAt q t)(hV:S.V (q t)≠0):
    ContinuousAt (fun s=>gaussianCurvature S.μ (nativeAreaFields S T) (q s)) t:=by
  let F:=nativeAreaFields S T
  have ks:ContDiffAt ℝ ∞ F.k (q t):=S.a_smooth.contDiffAt.add ((V_smooth S).contDiffAt.log hV)
  have Hd (v:OrbitPlane){f:OrbitPlane→ℝ}(h:ContDiffAt ℝ ∞ f (q t)):
      ContDiffAt ℝ ∞ (directional v f) (q t):=
    directional_contDiffAt (n:=∞) v (by simpa only [show (∞:ℕ∞ω)+1=∞ by simp] using h)
  have N:ContinuousAt (fun p=>conformalLaplacian S.μ F.k p) (q t):=
    (((Hd _ (Hd _ ks)).continuousAt.const_mul _).add (Hd _ (Hd _ ks)).continuousAt)
  have D:ContinuousAt (areaScale F) (q t):=Real.continuous_exp.continuousAt.comp (ks.continuousAt.const_mul 2)
  exact ((N.div D (Real.exp_ne_zero _)).neg).comp hq

theorem native_crossing_negativeIndex (S:Space)(T:GlobalTwist S)(hJ:T.J≠0)
    {r:ℝ}(hr:0<r){q:ℝ→OrbitPlane}
    (hc:ContinuousOn q (Icc 0 r))(reg:ContDiffOn ℝ ∞ q (Ioo 0 r))
    (hin:MapsTo q (Ioo 0 r) Exterior)
    (unit:∀t∈Ioo 0 r,areaMetric S.μ (nativeAreaFields S T) (q t) (deriv q t) (deriv q t)=1)
    (acc:∀t∈Ioo 0 r,∀i:Fin 2,
      HasDerivAt (fun s=>if i=0 then (deriv q s).1 else (deriv q s).2)
        (geoAcceleration S.μ (nativeAreaFields S T) (q t) (deriv q t).1 (deriv q t).2 i) t)
    (hcross:ContDiffAt ℝ ∞ q 0)
    (hx:(q 0).1=0∨(q 0).1=Real.pi)(hy:(q 0).2∈Ioo (0:ℝ) Real.pi)
    (htrans:(deriv q 0).1≠0)
    (h0:orbitRadius (nativeAreaFields S T) (q 0)=0)
    (h1:orbitRadius (nativeAreaFields S T) (q r)=0):
    let F:=nativeAreaFields S T
    ∃a b:ℝ,0<a∧a<b∧2*b<r∧
      (∫t in a..(r-a),(deriv (fun s=>logJacobiCutoff a b r s*orbitRadius F (q s)) t)^2-
        gaussianCurvature S.μ F (q t)*(logJacobiCutoff a b r t*orbitRadius F (q t))^2)<0:=by
  dsimp only
  let F:=nativeAreaFields S T
  let ρ:=fun t=>orbitRadius F (q t)
  let v:=deriv q
  let ρ₁:=fun t=>scalarSpeed (orbitRadius F) (q t) (v t).1 (v t).2
  let K:=fun t=>gaussianCurvature S.μ F (q t)
  let V:=fun t=>nativeOpticalPotential S T (q t) (v t)
  let ρ₂:=fun t=>ρ t*(V t-K t)
  have Q(t:ℝ)(ht:t∈Ioo 0 r):ContDiffAt ℝ ∞ q t:=reg.contDiffAt (isOpen_Ioo.mem_nhds ht)
  have H(t:ℝ)(ht:t∈Ioo 0 r):HasDerivAt q (v t) t:=((Q t ht).differentiableAt (by simp)).hasDerivAt
  have R:ContDiff ℝ ∞ (orbitRadius F):=(U_smooth S).mul (V_smooth S)
  have D(t:ℝ)(ht:t∈Ioo 0 r):HasDerivAt ρ (ρ₁ t) t:=by
    have e:=((R.differentiable (by simp) (q t)).hasFDerivAt.comp_hasDerivAt t (H t ht))
    change HasDerivAt ρ (directional (v t) (orbitRadius F) (q t)) t at e
    rw [directional_components] at e
    exact e
  have D₂(t:ℝ)(ht:t∈Ioo 0 r):HasDerivAt ρ₁ (ρ₂ t) t:=by
    have dx:HasDerivAt (fun s=>(q s).1) (v t).1 t:=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (H t ht)
    have dy:HasDerivAt (fun s=>(q s).2) (v t).2 t:=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (H t ht)
    have da:=acc t ht 0
    have db:=acc t ht 1
    simp only [show (1:Fin 2)≠0 by decide,ite_false] at da db
    exact nativeRadius_speedJacobi S T (hin ht) (unit t ht) dx dy da db
  have Kc:ContinuousOn K (Ioo 0 r):=fun t ht=>
    (nativeGauss_continuousAt S T (Q t ht).continuousAt (V_pos S (hin ht)).ne').continuousWithinAt
  have Vc:ContinuousOn V (Ioo 0 r):=fun t ht=>
    (nativePotential_continuousAt S T (Q t ht) (V_pos S (hin ht)).ne').continuousWithinAt
  have ρc:ContinuousOn ρ (Ioo 0 r):=fun t ht=>(D t ht).continuousAt.continuousWithinAt
  have hpos:0<S.V (q 0):=mul_pos (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2)
    (S.quotient_pos (q 0) ⟨by rcases hx with E|E <;> rw [E] <;> simp [Real.pi_pos.le],Ioo_subset_Icc_self hy⟩).2
  have htY:orbitD 1 T.Y (q 0)≠0:=by
    obtain ⟨H₀,Hπ⟩:=RadialLift.nativeHorizonTwist_both_noncritical S T hJ
    have eq:q 0=((q 0).1,(q 0).2):=rfl
    rw [eq]
    rcases hx with E|E
    · rw [E]
      have h:=H₀ (q 0).2 hy
      unfold BulkVariation.d at h
      simpa [directional_components] using h
    · rw [E]
      have h:=Hπ (q 0).2 hy
      unfold BulkVariation.d at h
      simpa [directional_components] using h
  have V0:0<V 0:=nativeOpticalPotential_horizon_pos S T hx hy htY htrans
  have Vct:ContinuousAt V 0:=nativePotential_continuousAt S T hcross hpos.ne'
  have e:∀ᶠ t in 𝓝 (0:ℝ),0<V t:=Vct.tendsto.eventually (eventually_gt_nhds V0)
  obtain ⟨ε,εp,he⟩:=Metric.mem_nhds_iff.mp e
  let s:=min (r/2) (ε/2)
  have sp:0<s:=lt_min (by positivity) (by positivity)
  have sr:s<r:=(min_le_left _ _).trans_lt (by linarith)
  have se:s<ε:=(min_le_right _ _).trans_lt (by linarith)
  have hs':s∈Metric.ball (0:ℝ) ε:=by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos sp];exact se
  obtain ⟨C,C0,BC⟩:=nativeRadiusSq_endpoint_bound S T hr hc
    (fun t ht=>(H t ht).differentiableAt) (fun t ht=>hin ht) unit h0 h1
  exact exists_negativeJacobi_cutoff hr C0 D D₂ (ρc.mul (Vc.sub Kc)) Kc Vc
    (fun t ht=>mul_pos (U_pos S (hin ht)) (V_pos S (hin ht)))
    (fun t _=>nativeOpticalPotential_nonneg S T _ _)
    (fun t _=>by dsimp [ρ₂];ring) BC ⟨s,⟨sp,sr⟩,he hs'⟩

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
