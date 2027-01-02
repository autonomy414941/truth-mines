/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativePositiveExponentialVariation
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.LocalMinimumSecond
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! # The actual second length variation and the nonnegative index

The fixed-endpoint variation is the true geodesic exponential in a
smooth normal field. Its crossed velocity is a Jacobi field along
each radial geodesic. Metric compatibility differentiates the actual
speed twice; the unit-speed stationary base converts the resulting
energy jet to the length jet. The length is genuinely minimized by
the central distance-realizing geodesic. -/

@[expose] public noncomputable section
open Set Filter Metric Bundle FiberBundle MeasureTheory Manifold
open scoped Manifold Topology ContDiff Interval ENNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
open TruthMines.Core.Geometry.Lorentzian.GeodesicFlow
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalRiemannian
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {E M:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T3Space M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "I₂" => 𝓘(ℝ,ℝ×ℝ)
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M→Type _)
attribute [local instance] tangentProductCharts tangentProductManifold

/-- Actual pointwise squared speed of a slice. -/
def positiveVariationEnergy (g:PseudoRiemannianMetric I₀ M)(F:ℝ×ℝ→M)(z:ℝ×ℝ):ℝ:=
  g.form (F z) (variationT (E:=E) F z.1 z.2) (variationT (E:=E) F z.1 z.2)

omit [T3Space M] in
theorem positiveVariationEnergy_smooth (g:PseudoRiemannianMetric I₀ M)
    (F:ℝ×ℝ→M)(hF:ContMDiff I₂ I₀ ∞ F):
    ContDiff ℝ ∞ (positiveVariationEnergy g F):=by
  rw [contDiff_iff_contDiffAt]
  intro z
  let c:=chartAt E (F z)
  have hc:c∈IsManifold.maximalAtlas I₀ ∞ M:=IsManifold.chart_mem_maximalAtlas _
  have hp:F z∈c.source:=mem_chart_source E _
  let X:=fun q:ℝ×ℝ=>c (F q)
  let A:=fun q:ℝ×ℝ=>fderiv ℝ X q (0,1)
  have hX:ContDiffAt ℝ ∞ X z:=
    ((contMDiffAt_of_mem_maximalAtlas hc hp).comp z hF.contMDiffAt).contDiffAt
  have hA:ContDiffAt ℝ ∞ A z:=
    (hX.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
  have hB0:ContDiffAt ℝ ∞ (AtlasChart.metricInChart g c) (X z):=
    (AtlasChart.metricInChart_smooth g c hc).contDiffAt (c.open_target.mem_nhds (c.map_source hp))
  have hB:ContDiffAt ℝ ∞ (fun q=>AtlasChart.metricInChart g c (X q)) z:=
    ContDiffAt.comp (f:=X) (g:=AtlasChart.metricInChart g c) z hB0 hX
  apply ((hB.clm_apply hA).clm_apply hA).congr_of_eventuallyEq
  filter_upwards [(hF z).continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hp)]
    with q hq
  have e:=variation_chart_T F hF c hc (s:=q.1) (t:=q.2) hq
  symm
  change AtlasChart.metricInChart g c (c (F q)) (A q) (A q)=
    positiveVariationEnergy g F q
  rw [show A q=mvfderiv I₀ c (F q) (variationT (E:=E) F q.1 q.2) from e.symm]
  exact Jacobi.chart_metric_pair g c hc hq _ _

/-- The actual length is the integral of the positive square root of
the actual squared speed. -/
def positiveVariationLength (g:PseudoRiemannianMetric I₀ M)(F:ℝ×ℝ→M)(L s:ℝ):ℝ:=
  ∫t in (0:ℝ)..L,Real.sqrt (positiveVariationEnergy g F (s,t))

omit [T3Space M] in
theorem positiveVariationLength_eq_pathELength
    (g:PseudoRiemannianMetric I₀ M)
    (hpos:∀p:M,∀v:TangentSpace I₀ p,v≠0→0<g.form p v v)
    (F:ℝ×ℝ→M)(hF:ContMDiff I₂ I₀ ∞ F){L:ℝ}(hL:0≤L)(s:ℝ):
    letI:RiemannianBundle (fun p:M=>TangentSpace I₀ p):=positiveRiemannianBundle g hpos
    0≤positiveVariationLength g F L s ∧
    pathELength I₀ (fun t=>F (s,t)) 0 L=ENNReal.ofReal (positiveVariationLength g F L s):=by
  let _:RiemannianBundle (fun p:M=>TangentSpace I₀ p):=positiveRiemannianBundle g hpos
  have cs:Continuous (fun t:ℝ=>Real.sqrt (positiveVariationEnergy g F (s,t))):=
    Real.continuous_sqrt.comp ((positiveVariationEnergy_smooth g F hF).continuous.comp
      (continuous_const.prodMk continuous_id))
  refine ⟨intervalIntegral.integral_nonneg hL (fun _ _=>Real.sqrt_nonneg _),?_⟩
  unfold positiveVariationLength
  rw [pathELength_eq_lintegral_mfderiv_Icc,intervalIntegral.integral_of_le hL,
    restrict_Ioc_eq_restrict_Icc,ofReal_integral_eq_lintegral_ofReal
      (cs.continuousOn.integrableOn_compact isCompact_Icc) (ae_of_all _ fun _=>Real.sqrt_nonneg _)]
  apply setLIntegral_congr_fun measurableSet_Icc
  intro t ht
  let v:=variationT (E:=E) F s t
  have hsq:‖v‖^2=positiveVariationEnergy g F (s,t):=
    positiveRiemannian_norm_sq g hpos _ _
  change ‖v‖ₑ=ENNReal.ofReal (Real.sqrt (positiveVariationEnergy g F (s,t)))
  rw [←ofReal_norm,←hsq,Real.sqrt_sq (norm_nonneg v)]

omit [T3Space M] in
/-- Genuine sectional curvature with reversed pairs in the normal
energy jet, using the exact native skew convention. -/
theorem positiveCurvature_reverse_section
    (g:PseudoRiemannianMetric I₀ M)(D:Conn)(hm:g.Compatible D)
    (hreg:∀U:Set M,IsOpen U→ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (htor:D.torsion=0)(p:M)(T V:TangentSpace I₀ p):
    g.form p (CurvatureOperator.curvatureTensor D hreg htor p T V V) T=
      g.form p (CurvatureOperator.curvatureTensor D hreg htor p V T T) V:=by
  have h:CurvatureOperator.curvatureTensor D hreg htor p T V V=
      -CurvatureOperator.curvatureTensor D hreg htor p V T V:=
    CurvatureOperator.curvature_skew D (extend E T)
      (extend E V) (extend E V) p
  rw [h,map_neg,neg_apply,CurvatureOperator.curvatureTensor_metric_skew g D hm hreg htor p V T V T,neg_neg]

/-- The actual index density for the chosen normal field. -/
def positiveIndexDensity (g:PseudoRiemannianMetric I₀ M)(D:Conn)
    (hreg:∀U:Set M,IsOpen U→ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (htor:D.torsion=0)(γ:ℝ→M)(V:(t:ℝ)→TangentSpace I₀ (γ t))(t:ℝ):ℝ:=
  g.form (γ t) (Jacobi.alongRate D γ V t) (Jacobi.alongRate D γ V t) -
  g.form (γ t) (CurvatureOperator.curvatureTensor D hreg htor (γ t)
    (V t) (curveVelocity (I:=I₀) γ t) (curveVelocity (I:=I₀) γ t)) (V t)

omit [CompleteSpace E] [T3Space M] in
private theorem positiveAlongRate_congr (D:Conn) {γ η:ℝ→M} (he:γ=η)
    (V:(t:ℝ)→TangentSpace I₀ (γ t)) (W:(t:ℝ)→TangentSpace I₀ (η t))
    (hVW:∀t,(V t:E)=W t)(t:ℝ):
    (Jacobi.alongRate D γ V t:E)=Jacobi.alongRate D η W t:=by
  subst η
  have eq:V=W:=funext hVW
  rw [eq]

/-- True squared-speed jets of the exponential variation, including
the curvature term from its actual radial Jacobi field. -/
theorem positiveExponentialVariation_energy_jet
    (g:PseudoRiemannianMetric I₀ M)
    (hpos:∀p:M,∀v:TangentSpace I₀ p,v≠0→0<g.form p v v)
    (D:Conn)(hm:g.Compatible D)(htor:D.torsion=0)
    (hreg:∀U:Set M,IsOpen U→ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (hcomplete:letI:EMetricSpace M:=positiveRiemannianEMetric g hpos; CompleteSpace M)
    (γ:ℝ→M)(V:(t:ℝ)→TangentSpace I₀ (γ t))
    (hg:IsGeodesicOn D γ univ)(hV:Jacobi.SmoothOn γ V univ)
    (hunit:∀t,g.form (γ t) (curveVelocity (I:=I₀) γ t) (curveVelocity (I:=I₀) γ t)=1)
    (hnormal:∀t,g.form (γ t) (V t) (curveVelocity (I:=I₀) γ t)=0)
    (t:ℝ):
    let F:=positiveExponentialVariation D hreg γ V
    let P:=fun s=>positiveVariationEnergy g F (s,t)
    P 0=1 ∧ deriv P 0=0 ∧ deriv (deriv P) 0=2*positiveIndexDensity g D hreg htor γ V t:=by
  let F:=positiveExponentialVariation D hreg γ V
  let P:=fun s=>positiveVariationEnergy g F (s,t)
  have hFv:=positiveExponentialVariation_spec g hpos D hm hreg hcomplete γ V hV
  have hF:=contMDiffOn_univ.mp hFv.2.1
  let β:=fun s=>F (s,t)
  let T:=fun s=>variationT (E:=E) F s t
  let dT:=Jacobi.alongRate D β T
  have hβ:ContMDiff 𝓘(ℝ,ℝ) I₀ ∞ β:=variationS_slice_smooth F hF t
  have hJac:=positiveVariation_radialJacobi D hreg htor F hFv t
  have Ts:Jacobi.SmoothOn β T univ:=hJac.1
  have dTs:Jacobi.SmoothOn β dT univ:=Jacobi.alongRate_smoothOn D hreg isOpen_univ hβ.contMDiffOn Ts
  have base:(fun u=>F (0,u))=γ:=funext fun u=>(positiveExponentialVariation_initial D hreg γ V u).1
  have initT:(T 0:E)=curveVelocity (I:=I₀) γ t:=by
    unfold T variationT
    rw [base]
  have initS:∀u,(variationS (E:=E) F 0 u:E)=V u:=fun u=>(positiveExponentialVariation_initial D hreg γ V u).2
  have baseβ:F (0,t)=γ t:=(positiveExponentialVariation_initial D hreg γ V t).1
  have pair(u v:E):g.form (F (0,t)) u v=g.form (γ t) u v:=
    congrArg (fun p:M=>g.form p u v) baseβ
  have curv(u v w:E):(CurvatureOperator.curvatureTensor D hreg htor (F (0,t)) u v w:E)=
      CurvatureOperator.curvatureTensor D hreg htor (γ t) u v w:=
    congrArg (fun p:M=>(CurvatureOperator.curvatureTensor D hreg htor p u v w:E)) baseβ
  have initRate:(dT 0:E)=Jacobi.alongRate D γ V t:=by
    calc
      (dT 0:E)=(Jacobi.alongRate D (fun u=>F (0,u)) (fun u=>variationS (E:=E) F 0 u) t:E):=
        variation_mixed_alongRate D htor F hF 0 t
      _=Jacobi.alongRate D γ V t:=positiveAlongRate_congr D base _ _ initS t
  have hnormalRate:g.form (γ t) (Jacobi.alongRate D γ V t) (curveVelocity (I:=I₀) γ t)=0:=by
    have hh:=hg.1.contMDiffAt (isOpen_univ.mem_nhds (mem_univ t))
    have sv:Jacobi.SmoothAt γ (curveVelocity (I:=I₀) γ) t:=by
      unfold Jacobi.SmoothAt Jacobi.fieldLift
      have S:=tangentLift_smoothAt hh
      rw [modelWithCornersSelf_prod] at S
      exact S
    have d:=Jacobi.metric_along_deriv g D hm hh
      (hV.contMDiffAt (isOpen_univ.mem_nhds (mem_univ t))) sv
    rw [Jacobi.alongRate_geodesic_velocity_zero D hg isOpen_univ (mem_univ t),map_zero,add_zero] at d
    have he:(fun u:ℝ=>g.form (γ u) (V u) (curveVelocity (I:=I₀) γ u))=(fun _=> (0:ℝ)):=funext hnormal
    rw [←d.deriv,he,deriv_const]
  have dP(s:ℝ):HasDerivAt P (g.form (β s) (dT s) (T s)+g.form (β s) (T s) (dT s)) s:=
    Jacobi.metric_along_deriv g D hm hβ.contMDiffAt
      (Ts.contMDiffAt (isOpen_univ.mem_nhds (mem_univ s))) (Ts.contMDiffAt (isOpen_univ.mem_nhds (mem_univ s)))
  have dP':deriv P=(fun s=>g.form (β s) (dT s) (T s)+g.form (β s) (T s) (dT s)):=funext fun s=>(dP s).deriv
  have d1:=Jacobi.metric_along_deriv g D hm (hβ.contMDiffAt (x:=0))
      (dTs.contMDiffAt (isOpen_univ.mem_nhds (mem_univ (0:ℝ))))
      (Ts.contMDiffAt (isOpen_univ.mem_nhds (mem_univ (0:ℝ))))
  have d2:=Jacobi.metric_along_deriv g D hm (hβ.contMDiffAt (x:=0))
      (Ts.contMDiffAt (isOpen_univ.mem_nhds (mem_univ (0:ℝ))))
      (dTs.contMDiffAt (isOpen_univ.mem_nhds (mem_univ (0:ℝ))))
  have jac:=hJac.2 0 (mem_univ _)
  unfold Jacobi.jacobiForce at jac
  rw [add_eq_zero_iff_eq_neg] at jac
  have d2T:Jacobi.alongRate D β dT 0=
      -CurvatureOperator.curvatureTensor D hreg htor (β 0) (T 0) (variationS (E:=E) F 0 t) (variationS (E:=E) F 0 t):=jac
  have p0:P 0=1:=by
    change g.form (β 0) (T 0) (T 0)=1
    simpa only [β,initT,pair] using hunit t
  have p1:deriv P 0=0:=by
    rw [dP']
    change g.form (β 0) (dT 0) (T 0)+g.form (β 0) (T 0) (dT 0)=0
    rw [g.symmetric _ (T 0) (dT 0)]
    simp only [β,initT,initRate,pair,hnormalRate,add_zero]
  refine ⟨p0,p1,?_⟩
  have dd:=d1.add d2
  change HasDerivAt (fun s=>g.form (β s) (dT s) (T s)+g.form (β s) (T s) (dT s)) _ 0 at dd
  rw [dP',dd.deriv]
  change g.form (β 0) (Jacobi.alongRate D β dT 0) (T 0)+
    g.form (β 0) (dT 0) (dT 0)+
    (g.form (β 0) (dT 0) (dT 0)+g.form (β 0) (T 0) (Jacobi.alongRate D β dT 0))=_
  rw [d2T,g.symmetric _ (T 0) _]
  simp only [map_neg,neg_apply,β,initRate,initT,initS,curv,pair,positiveCurvature_reverse_section g D hm hreg htor]
  unfold positiveIndexDensity
  ring

/-- The actual index density of the normal field is continuous. In
particular its compact interval integral is an ordinary genuine integral. -/
theorem positiveIndexDensity_continuous
    (g:PseudoRiemannianMetric I₀ M)
    (hpos:∀p:M,∀v:TangentSpace I₀ p,v≠0→0<g.form p v v)
    (D:Conn)(hm:g.Compatible D)(htor:D.torsion=0)
    (hreg:∀U:Set M,IsOpen U→ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (hcomplete:letI:EMetricSpace M:=positiveRiemannianEMetric g hpos; CompleteSpace M)
    (γ:ℝ→M)(V:(t:ℝ)→TangentSpace I₀ (γ t))
    (hg:IsGeodesicOn D γ univ)(hV:Jacobi.SmoothOn γ V univ)
    (hunit:∀t,g.form (γ t) (curveVelocity (I:=I₀) γ t) (curveVelocity (I:=I₀) γ t)=1)
    (hnormal:∀t,g.form (γ t) (V t) (curveVelocity (I:=I₀) γ t)=0):
    Continuous (positiveIndexDensity g D hreg htor γ V):=by
  let F:=positiveExponentialVariation D hreg γ V
  let P:=positiveVariationEnergy g F
  let P1:=fun z:ℝ×ℝ=>fderiv ℝ P z (1,0)
  let P2:=fun z:ℝ×ℝ=>fderiv ℝ P1 z (1,0)
  have hF:=contMDiffOn_univ.mp (positiveExponentialVariation_spec g hpos D hm hreg hcomplete γ V hV).2.1
  have hP:=positiveVariationEnergy_smooth g F hF
  have hP1:ContDiff ℝ ∞ P1:=(hP.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
  have hP2:ContDiff ℝ ∞ P2:=(hP1.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
  have e:∀t,positiveIndexDensity g D hreg htor γ V t=P2 (0,t)/2:=by
    intro t
    have d1(s:ℝ):HasDerivAt (fun u=>P (u,t)) (P1 (s,t)) s:=by
      have hlin:HasDerivAt (fun u:ℝ=>(u,t)) ((1:ℝ),(0:ℝ)) s:=
        (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
      exact (hP.differentiable (by simp) (s,t)).hasFDerivAt.comp_hasDerivAt s hlin
    have d2:HasDerivAt (fun u=>P1 (u,t)) (P2 (0,t)) 0:=by
      have hlin:HasDerivAt (fun u:ℝ=>(u,t)) ((1:ℝ),(0:ℝ)) 0:=
        (hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) t)
      exact (hP1.differentiable (by simp) (0,t)).hasFDerivAt.comp_hasDerivAt 0 hlin
    have eq:deriv (fun u=>P (u,t))=(fun u=>P1 (u,t)):=funext fun s=>(d1 s).deriv
    have jet:deriv (deriv (fun u=>P (u,t))) 0=2*positiveIndexDensity g D hreg htor γ V t:=
      (positiveExponentialVariation_energy_jet g hpos D hm htor hreg hcomplete γ V hg hV hunit hnormal t).2.2
    rw [eq,d2.deriv] at jet
    linarith
  rw [funext e]
  exact (hP2.continuous.comp (continuous_const.prodMk continuous_id)).div_const 2

private theorem positive_sqrt_stationary_jet {f:ℝ→ℝ}(h:ContDiffAt ℝ 2 f 0)
    (h0:f 0=1)(h1:deriv f 0=0):
    deriv (fun e=>Real.sqrt (f e)) 0=0 ∧
    deriv (deriv (fun e=>Real.sqrt (f e))) 0=(deriv (deriv f) 0)/2:=by
  have df:HasDerivAt f (deriv f 0) 0:=(h.differentiableAt (by norm_num)).hasDerivAt
  have df':HasDerivAt (deriv f) (deriv (deriv f) 0) 0:=
    ((h.derivWithin (m:=1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have H:HasDerivAt (fun e=>Real.sqrt (f e)) (deriv f 0/(2*Real.sqrt (f 0))) 0:=
    df.sqrt (by rw [h0];norm_num)
  have A:deriv (fun e=>Real.sqrt (f e)) 0=0:=by rw [H.deriv,h1,zero_div]
  have eq:deriv (fun e=>Real.sqrt (f e))=ᶠ[𝓝 0]
      fun e=>deriv f e/(2*Real.sqrt (f e)):=by
    filter_upwards [h.eventually (by norm_num : (2:ℕ∞ω)≠(∞:ℕ∞ω)),
      h.continuousAt.tendsto.eventually (eventually_ne_nhds (by rw [h0];norm_num : f 0≠0))]
      with e he he0
    exact (((he.differentiableAt (by norm_num)).hasDerivAt).sqrt he0).deriv
  have D:=df'.div (H.const_mul 2) (by rw [h0,Real.sqrt_one];norm_num)
  have E:HasDerivAt (deriv (fun e=>Real.sqrt (f e))) _ 0:=D.congr_of_eventuallyEq eq
  refine ⟨A,?_⟩
  rw [E.deriv,h0,h1,Real.sqrt_one]
  ring

/-- Both actual variation length jets and the nonnegative integrated
index, from the true minimizing distance and fixed endpoints. -/
theorem positiveGeodesic_minimizing_index_nonneg
    (g:PseudoRiemannianMetric I₀ M)
    (hpos:∀p:M,∀v:TangentSpace I₀ p,v≠0→0<g.form p v v)
    (D:Conn)(hm:g.Compatible D)(htor:D.torsion=0)
    (hreg:∀U:Set M,IsOpen U→ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (hcomplete:letI:EMetricSpace M:=positiveRiemannianEMetric g hpos; CompleteSpace M)
    (γ:ℝ→M)(V:(t:ℝ)→TangentSpace I₀ (γ t))
    (hg:IsGeodesicOn D γ univ)(hV:Jacobi.SmoothOn γ V univ)
    (hunit:∀t,g.form (γ t) (curveVelocity (I:=I₀) γ t) (curveVelocity (I:=I₀) γ t)=1)
    (hnormal:∀t,g.form (γ t) (V t) (curveVelocity (I:=I₀) γ t)=0)
    {L:ℝ}(hL:0<L)(hz:V 0=0)(hEnd:V L=0)
    (hmin:letI:EMetricSpace M:=positiveRiemannianEMetric g hpos;
      edist (γ 0) (γ L)=ENNReal.ofReal L):
    let F:=positiveExponentialVariation D hreg γ V
    let length:=positiveVariationLength g F L
    let Ival:=∫t in (0:ℝ)..L,positiveIndexDensity g D hreg htor γ V t
    HasDerivAt length 0 0 ∧ HasDerivAt (deriv length) Ival 0 ∧ 0 ≤ Ival:=by
  let F:=positiveExponentialVariation D hreg γ V
  let P:=positiveVariationEnergy g F
  let S:=fun z:ℝ×ℝ=>Real.sqrt (P z)
  let length:=positiveVariationLength g F L
  let Ival:=∫t in (0:ℝ)..L,positiveIndexDensity g D hreg htor γ V t
  have hF:=contMDiffOn_univ.mp (positiveExponentialVariation_spec g hpos D hm hreg hcomplete γ V hV).2.1
  have hP:=positiveVariationEnergy_smooth g F hF
  have hj(t:ℝ):P (0,t)=1∧deriv (fun s=>P (s,t)) 0=0∧
      deriv (deriv (fun s=>P (s,t))) 0=2*positiveIndexDensity g D hreg htor γ V t:=
    positiveExponentialVariation_energy_jet g hpos D hm htor hreg hcomplete γ V hg hV hunit hnormal t
  let W:=P ⁻¹' Ioi 0
  have Wo:IsOpen W:=hP.continuous.isOpen_preimage _ isOpen_Ioi
  have hK:({0}:Set ℝ)×ˢIcc 0 L⊆W:=by
    intro z hz
    change 0<P z
    rw [show z=(0,z.2) from Prod.ext (mem_singleton_iff.mp hz.1) rfl,(hj z.2).1]
    norm_num
  obtain ⟨U,J,Uo,Jo,u0,jK,UW⟩:=generalized_tube_lemma isCompact_singleton isCompact_Icc Wo hK
  have zo:(0:ℝ)∈U:=u0 (mem_singleton 0)
  have strip:U×ˢIcc 0 L⊆W:=fun z hz=>UW ⟨hz.1,jK hz.2⟩
  have hS:ContDiffOn ℝ 2 S W:=by
    intro z hz
    exact (((hP.contDiffAt (x:=z)).sqrt (ne_of_gt hz)).of_le (by simp)).contDiffWithinAt
  have point(t:ℝ):deriv (fun s=>S (s,t)) 0=0∧
      deriv (deriv (fun s=>S (s,t))) 0=positiveIndexDensity g D hreg htor γ V t:=by
    have hs:ContDiffAt ℝ 2 (fun s=>P (s,t)) 0:=
      ((hP.contDiffAt (x:=(0,t))).comp 0 (contDiffAt_id.prodMk contDiffAt_const)).of_le (by simp)
    have h:=positive_sqrt_stationary_jet hs (hj t).1 (hj t).2.1
    refine ⟨h.1,?_⟩
    rw [h.2,(hj t).2.2]
    ring
  have H:=compactInterval_two_jet_has Uo zo hL.le Wo strip hS
  have i0:(∫t in (0:ℝ)..L,deriv (fun s=>S (s,t)) 0)=0:=by
    simp only [(point _).1,intervalIntegral.integral_zero]
  have i1:(∫t in (0:ℝ)..L,deriv (deriv (fun s=>S (s,t))) 0)=Ival:=by
    exact intervalIntegral.integral_congr (fun t _=>(point t).2)
  rw [i0,i1] at H
  refine ⟨H.1,H.2,?_⟩
  let _:RiemannianBundle (fun p:M=>TangentSpace I₀ p):=positiveRiemannianBundle g hpos
  let _:EMetricSpace M:=positiveRiemannianEMetric g hpos
  have fixed0(s:ℝ):F (s,0)=γ 0:=positiveExponentialVariation_fixed D hreg γ V hz s
  have fixedL(s:ℝ):F (s,L)=γ L:=positiveExponentialVariation_fixed D hreg γ V hEnd s
  have L0:length 0=L:=by
    unfold length positiveVariationLength
    rw [intervalIntegral.integral_congr (g:=fun _=> (1:ℝ))
      (fun t _=>by rw [show positiveVariationEnergy g F (0,t)=1 from (hj t).1,Real.sqrt_one])]
    simp
  have minim:IsLocalMin length 0:=by
    filter_upwards [Uo.mem_nhds zo] with s hs
    have hLen:=positiveVariationLength_eq_pathELength g hpos F hF hL.le s
    have hdist:=riemannianEDist_le_pathELength ((variationT_slice_smooth F hF s).contMDiffOn.of_le (by simp)) rfl rfl hL.le
    rw [fixed0,fixedL] at hdist
    change edist (γ 0) (γ L)≤pathELength I₀ (fun t=>F (s,t)) 0 L at hdist
    rw [hmin,hLen.2] at hdist
    rw [L0]
    exact (ENNReal.ofReal_le_ofReal_iff hLen.1).mp hdist
  have diff:∀ᶠ s in 𝓝 (0:ℝ),DifferentiableAt ℝ length s:=by
    filter_upwards [Uo.mem_nhds zo] with s hs
    exact (compactInterval_two_jet_has Uo hs hL.le Wo strip hS).1.differentiableAt
  exact localMinimum_second_nonneg minim diff H.2

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalRiemannian
