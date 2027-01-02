/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativePositiveGeodesicJoin
public import TruthMines.Core.Geometry.Lorentzian.GeodesicFlow.Endpoint
import Mathlib.Tactic

/-! # Metric completeness implies geodesic completeness

The positive metric speed is constant on an actual affine geodesic
interval. Its true path length gives a Lipschitz bound for the base
curve in the native Riemannian extended metric. At every finite closure
time, metric completeness gives an actual limit event and the existing
geodesic endpoint extension theorem includes that time in the maximal
domain. This proves Löh, Theorem 3.3.4, implication 4 to 1. -/

@[expose] public noncomputable section
open Set Filter Metric Bundle MeasureTheory Manifold
open scoped Manifold Topology ContDiff Interval ENNReal NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
open TruthMines.Core.Geometry.Lorentzian.GeodesicFlow
namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalRiemannian
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {E M:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M→Type _)
local notation "TM" => TangentBundle I₀ M

/-- The genuine metric contraction of an affine geodesic's velocity
with itself is constant on its open interval of definition. -/
theorem positiveGeodesic_metric_speed_sq_constant
    (g:PseudoRiemannianMetric I₀ M)(D:Conn)(hmet:g.Compatible D)
    {J:Set ℝ}(hJ:IsOpen J)(ord:J.OrdConnected)
    {γ:ℝ→M}(hγ:IsGeodesicOn D γ J){s t:ℝ}(hs:s∈J)(ht:t∈J):
    g.form (γ t) (curveVelocity (I:=I₀) γ t) (curveVelocity (I:=I₀) γ t)=
      g.form (γ s) (curveVelocity (I:=I₀) γ s) (curveVelocity (I:=I₀) γ s):=by
  let V:=curveVelocity (I:=I₀) γ
  let F:=fun q=>g.form (γ q) (V q) (V q)
  have sm(q:ℝ)(hq:q∈J):Jacobi.SmoothAt γ V q:=by
    unfold Jacobi.SmoothAt Jacobi.fieldLift
    have h:=tangentLift_smoothAt (hγ.1.contMDiffAt (hJ.mem_nhds hq))
    rw [modelWithCornersSelf_prod] at h
    exact h
  have rate(q:ℝ)(hq:q∈J):HasDerivAt F 0 q:=by
    have h:=Jacobi.metric_along_deriv g D hmet (hγ.1.contMDiffAt (hJ.mem_nhds hq))
      (sm q hq) (sm q hq)
    change HasDerivAt F
      (g.form (γ q) (Jacobi.alongRate D γ V q) (V q)+
        g.form (γ q) (V q) (Jacobi.alongRate D γ V q)) q at h
    have hz:Jacobi.alongRate D γ V q=0:=Jacobi.alongRate_geodesic_velocity_zero D hγ hJ hq
    rw [hz,map_zero,zero_apply,map_zero,add_zero] at h
    exact h
  exact hJ.is_const_of_deriv_eq_zero ord.isPreconnected
    (fun q hq=>(rate q hq).differentiableAt.differentiableWithinAt) (fun q hq=>(rate q hq).deriv) ht hs

/-- The actual length of a closed subsegment of an affine geodesic is
its constant true speed times its affine time duration. -/
theorem positiveGeodesic_constantSpeed_length
    (g:PseudoRiemannianMetric I₀ M)
    (hpos:∀p:M,∀v:TangentSpace I₀ p,v≠0→0<g.form p v v)
    (D:Conn)(hmet:g.Compatible D){J:Set ℝ}(hJ:IsOpen J)(ord:J.OrdConnected)
    {γ:ℝ→M}(hγ:IsGeodesicOn D γ J){s a b:ℝ}(hs:s∈J)(ha:a∈J)(hb:b∈J)(_hab:a≤b):
    letI:RiemannianBundle (fun p:M=>TangentSpace I₀ p):=positiveRiemannianBundle g hpos
    pathELength I₀ γ a b=
      ENNReal.ofReal (positiveFormRadius (g.form (γ s)) (curveVelocity (I:=I₀) γ s)*(b-a)):=by
  let _:RiemannianBundle (fun p:M=>TangentSpace I₀ p):=positiveRiemannianBundle g hpos
  let V:=curveVelocity (I:=I₀) γ
  let k:=positiveFormRadius (g.form (γ s)) (V s)
  have kpos:0≤k:=Real.sqrt_nonneg _
  have ksq:k^2=g.form (γ s) (V s) (V s):=by
    unfold k positiveFormRadius
    apply Real.sq_sqrt
    by_cases h:V s=0
    · simp [h]
    · exact (hpos _ _ h).le
  have heq(t:ℝ)(ht:t∈Icc a b):‖V t‖=k:=by
    have hq:t∈J:=ord.out ha hb ht
    have hsq:=positiveRiemannian_norm_sq g hpos (γ t) (V t)
    have const:=positiveGeodesic_metric_speed_sq_constant g D hmet hJ ord hγ hs hq
    nlinarith [hsq,const,ksq,kpos,norm_nonneg (V t)]
  change pathELength I₀ γ a b=ENNReal.ofReal (k*(b-a))
  rw [pathELength_eq_lintegral_mfderiv_Icc]
  calc
    _=∫⁻t in Icc a b,ENNReal.ofReal k:=by
      apply setLIntegral_congr_fun measurableSet_Icc
      intro t ht
      change ‖V t‖ₑ=ENNReal.ofReal k
      rw [←ofReal_norm,heq t ht]
    _=_:=by rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc,ENNReal.ofReal_mul kpos]

variable [T3Space M]

/-- In the genuine extended Riemannian metric an affine geodesic is
Lipschitz on its full interval, with its actual constant metric speed. -/
theorem positiveGeodesic_lipschitzOn
    (g:PseudoRiemannianMetric I₀ M)
    (hpos:∀p:M,∀v:TangentSpace I₀ p,v≠0→0<g.form p v v)
    (D:Conn)(hmet:g.Compatible D){J:Set ℝ}(hJ:IsOpen J)(ord:J.OrdConnected)
    {γ:ℝ→M}(hγ:IsGeodesicOn D γ J){s:ℝ}(hs:s∈J):
    letI:RiemannianBundle (fun p:M=>TangentSpace I₀ p):=positiveRiemannianBundle g hpos
    letI:EMetricSpace M:=positiveRiemannianEMetric g hpos
    LipschitzOnWith (Real.toNNReal (positiveFormRadius (g.form (γ s)) (curveVelocity (I:=I₀) γ s))) γ J:=by
  let _:RiemannianBundle (fun p:M=>TangentSpace I₀ p):=positiveRiemannianBundle g hpos
  let _:EMetricSpace M:=positiveRiemannianEMetric g hpos
  let k:=positiveFormRadius (g.form (γ s)) (curveVelocity (I:=I₀) γ s)
  have hk:0≤k:=Real.sqrt_nonneg _
  have ordered(a b:ℝ)(ha:a∈J)(hb:b∈J)(hab:a≤b):
      edist (γ a) (γ b)≤(Real.toNNReal k:ℝ≥0∞)*edist a b:=by
    have hsub:Icc a b⊆J:=ord.out ha hb
    have H:=riemannianEDist_le_pathELength
      ((hγ.1.mono hsub).of_le (by simp)) rfl rfl hab
    rw [positiveGeodesic_constantSpeed_length g hpos D hmet hJ ord hγ hs ha hb hab] at H
    change riemannianEDist I₀ (γ a) (γ b)≤ENNReal.ofReal k*edist a b
    rw [edist_dist,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hab),neg_sub,
      ←ENNReal.ofReal_mul hk]
    exact H
  intro a ha b hb
  rcases le_total a b with H|H
  · exact ordered a b ha hb H
  · rw [edist_comm (γ a) (γ b),edist_comm a b]
    exact ordered b a hb ha H

/-- Completeness of the actual Riemannian metric, not of an unrelated
metric giving the same topology, makes every genuine maximal affine
geodesic defined at every real time. -/
theorem positive_metric_complete_geodesicTimeDomain_univ
    (g:PseudoRiemannianMetric I₀ M)
    (hpos:∀p:M,∀v:TangentSpace I₀ p,v≠0→0<g.form p v v)
    (D:Conn)(hmet:g.Compatible D)
    (hreg:∀U:Set M,IsOpen U→ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (hcomplete:letI:EMetricSpace M:=positiveRiemannianEMetric g hpos; CompleteSpace M)
    (u:TM):geodesicTimeDomain D hreg u=univ:=by
  let _:EMetricSpace M:=positiveRiemannianEMetric g hpos
  let _:CompleteSpace M:=hcomplete
  let J:=geodesicTimeDomain D hreg u
  let γ:=maximalGeodesic D hreg u
  have hJ:IsOpen J:=geodesicTimeDomain_open D hreg u
  have hOrd:J.OrdConnected:=geodesicTimeDomain_interval D hreg u
  have hz:(0:ℝ)∈J:=geodesicTimeDomain_zero D hreg u
  have hγ:IsGeodesicOn D γ J:=(maximalGeodesic_spec D hreg u).1
  have hu:UniformContinuousOn γ J:=
    (positiveGeodesic_lipschitzOn g hpos D hmet hJ hOrd hγ hz).uniformContinuousOn
  have hclose:IsClosed J:=by
    apply closure_subset_iff_isClosed.mp
    intro b hb
    let _:(𝓝[J] b).NeBot:=mem_closure_iff_nhdsWithin_neBot.mp hb
    have hc:Cauchy (𝓝[J] b):=cauchy_nhds.mono nhdsWithin_le_nhds
    have hc':Cauchy (Filter.map γ (𝓝[J] b)):=
      hc.map_of_le hu inf_le_right
    obtain ⟨q,hq⟩:=CompleteSpace.complete hc'
    exact geodesic_endpoint_mem D hreg u hb hq
  rcases isClopen_iff.mp (show IsClopen J from ⟨hclose,hJ⟩) with h|h
  · rw [h] at hz
    exact False.elim hz
  · exact h

/-- Thus the native exponential domain is total under metric
completeness. No minimizing geodesic is assumed or inferred here. -/
theorem positive_metric_complete_exponentialDomain_univ
    (g:PseudoRiemannianMetric I₀ M)
    (hpos:∀p:M,∀v:TangentSpace I₀ p,v≠0→0<g.form p v v)
    (D:Conn)(hmet:g.Compatible D)
    (hreg:∀U:Set M,IsOpen U→ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (hcomplete:letI:EMetricSpace M:=positiveRiemannianEMetric g hpos; CompleteSpace M):
    exponentialDomain D hreg=univ:=by
  ext u
  change (1:ℝ)∈geodesicTimeDomain D hreg u ↔u∈univ
  rw [positive_metric_complete_geodesicTimeDomain_univ g hpos D hmet hreg hcomplete u]
  simp

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalRiemannian
