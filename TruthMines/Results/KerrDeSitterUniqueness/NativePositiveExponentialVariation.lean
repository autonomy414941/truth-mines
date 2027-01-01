/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativePositiveParallelNormalFrame
public import TruthMines.Core.Geometry.Lorentzian.Jacobi.Variation
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic

/-! # Genuine exponential variations and the mixed covariant derivative

A smooth normal field on a genuine complete positive geodesic defines
the actual exponential variation, with affine geodesics in the first
parameter. The commuting covariant mixed rates are proved in native
charts, not assumed as independent data. -/

@[expose] public noncomputable section
open Set Filter Bundle MeasureTheory Manifold
open scoped Manifold Topology ContDiff Interval
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
open TruthMines.Core.Geometry.Lorentzian.GeodesicFlow
namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalRiemannian
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {E M:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "I₂" => 𝓘(ℝ,ℝ×ℝ)
local notation "I₁" => 𝓘(ℝ,E×E)
local notation "TM" => TangentBundle I₀ M
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M→Type _)
attribute [local instance] tangentProductCharts tangentProductManifold

/-- Actual velocities of the two coordinate slices of the variation. -/
def variationT (F:ℝ×ℝ→M)(s t:ℝ):TangentSpace I₀ (F (s,t)):=
  curveVelocity (I:=I₀) (fun u=>F (s,u)) t

def variationS (F:ℝ×ℝ→M)(s t:ℝ):TangentSpace I₀ (F (s,t)):=
  curveVelocity (I:=I₀) (fun u=>F (u,t)) s

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I₀ ∞ M] in
theorem variationS_slice_smooth (F:ℝ×ℝ→M)(hF:ContMDiff I₂ I₀ ∞ F)(t:ℝ):
    ContMDiff 𝓘(ℝ,ℝ) I₀ ∞ (fun s=>F (s,t)):=
  hF.comp ((contDiff_id.prodMk contDiff_const).contMDiff)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I₀ ∞ M] in
theorem variationT_slice_smooth (F:ℝ×ℝ→M)(hF:ContMDiff I₂ I₀ ∞ F)(s:ℝ):
    ContMDiff 𝓘(ℝ,ℝ) I₀ ∞ (fun t=>F (s,t)):=
  hF.comp ((contDiff_const.prodMk contDiff_id).contMDiff)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I₀ ∞ M] in
theorem variation_chart_T (F:ℝ×ℝ→M)(hF:ContMDiff I₂ I₀ ∞ F)
    (c:OpenPartialHomeomorph M E)(hc:c∈IsManifold.maximalAtlas I₀ ∞ M)
    {s t:ℝ}(hp:F (s,t)∈c.source):
    mvfderiv I₀ c (F (s,t)) (variationT F s t)=
      fderiv ℝ (fun z=>c (F z)) (s,t) (0,1):=by
  let X:=fun z:ℝ×ℝ=>c (F z)
  have hX:ContDiffAt ℝ ∞ X (s,t):=
    ((contMDiffAt_of_mem_maximalAtlas hc hp).comp (s,t) hF.contMDiffAt).contDiffAt
  have hlin:HasDerivAt (fun u:ℝ=>(s,u)) ((0:ℝ),(1:ℝ)) t:=
    (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
  have D:=((hX.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hlin)
  have d:=chart_curve_hasDerivAt (contMDiffAt_of_mem_maximalAtlas hc hp)
    (variationT_slice_smooth F hF s).contMDiffAt
  exact d.unique D

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I₀ ∞ M] in
theorem variation_chart_S (F:ℝ×ℝ→M)(hF:ContMDiff I₂ I₀ ∞ F)
    (c:OpenPartialHomeomorph M E)(hc:c∈IsManifold.maximalAtlas I₀ ∞ M)
    {s t:ℝ}(hp:F (s,t)∈c.source):
    mvfderiv I₀ c (F (s,t)) (variationS F s t)=
      fderiv ℝ (fun z=>c (F z)) (s,t) (1,0):=by
  let X:=fun z:ℝ×ℝ=>c (F z)
  have hX:ContDiffAt ℝ ∞ X (s,t):=
    ((contMDiffAt_of_mem_maximalAtlas hc hp).comp (s,t) hF.contMDiffAt).contDiffAt
  have hlin:HasDerivAt (fun u:ℝ=>(u,t)) ((1:ℝ),(0:ℝ)) s:=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
  have D:=((hX.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hlin)
  have d:=chart_curve_hasDerivAt (contMDiffAt_of_mem_maximalAtlas hc hp)
    (variationS_slice_smooth F hF t).contMDiffAt
  exact d.unique D

/-- The true crossed fields are smooth along the corresponding slices. -/
theorem variationT_smoothAlongS (F:ℝ×ℝ→M)(hF:ContMDiff I₂ I₀ ∞ F)(s t:ℝ):
    Jacobi.SmoothAt (E:=E) (fun u=>F (u,t)) (fun u=>variationT F u t) s:=by
  let c:=chartAt E (F (s,t))
  have hc:c∈IsManifold.maximalAtlas I₀ ∞ M:=IsManifold.chart_mem_maximalAtlas _
  let X:=fun z:ℝ×ℝ=>c (F z)
  have h:= (variationS_slice_smooth F hF t).contMDiffAt (x:=s)
  have hX:ContDiffAt ℝ ∞ X (s,t):=
    ((contMDiffAt_of_mem_maximalAtlas hc (mem_chart_source E _)).comp (s,t)
      hF.contMDiffAt).contDiffAt
  apply Jacobi.smoothAt_of_chartField h
  have d:ContDiffAt ℝ ∞ (fun u:ℝ=>fderiv ℝ X (u,t) (0,1)) s:=
    ((hX.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const).comp s
      (contDiffAt_id.prodMk contDiffAt_const)
  apply d.congr_of_eventuallyEq
  filter_upwards [h.continuousAt.preimage_mem_nhds
    (c.open_source.mem_nhds (mem_chart_source E _))] with u hu
  exact variation_chart_T F hF c hc hu

theorem variationS_smoothAlongT (F:ℝ×ℝ→M)(hF:ContMDiff I₂ I₀ ∞ F)(s t:ℝ):
    Jacobi.SmoothAt (E:=E) (fun u=>F (s,u)) (fun u=>variationS F s u) t:=by
  let c:=chartAt E (F (s,t))
  have hc:c∈IsManifold.maximalAtlas I₀ ∞ M:=IsManifold.chart_mem_maximalAtlas _
  let X:=fun z:ℝ×ℝ=>c (F z)
  have h:= (variationT_slice_smooth F hF s).contMDiffAt (x:=t)
  have hX:ContDiffAt ℝ ∞ X (s,t):=
    ((contMDiffAt_of_mem_maximalAtlas hc (mem_chart_source E _)).comp (s,t)
      hF.contMDiffAt).contDiffAt
  apply Jacobi.smoothAt_of_chartField h
  have d:ContDiffAt ℝ ∞ (fun u:ℝ=>fderiv ℝ X (s,u) (1,0)) t:=
    ((hX.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const).comp t
      (contDiffAt_const.prodMk contDiffAt_id)
  apply d.congr_of_eventuallyEq
  filter_upwards [h.continuousAt.preimage_mem_nhds
    (c.open_source.mem_nhds (mem_chart_source E _))] with u hu
  exact variation_chart_S F hF c hc hu

/-- Mixed covariant rates commute for the actual jointly smooth map.
This is the chart mixed-Hessian identity plus torsion freeness. -/
theorem variation_mixed_alongRate (D:Conn)(htor:D.torsion=0)
    (F:ℝ×ℝ→M)(hF:ContMDiff I₂ I₀ ∞ F)(s t:ℝ):
    Jacobi.alongRate D (fun u=>F (u,t)) (fun u=>variationT F u t) s=
      Jacobi.alongRate D (fun u=>F (s,u)) (fun u=>variationS F s u) t:=by
  let c:=chartAt E (F (s,t))
  have hc:c∈IsManifold.maximalAtlas I₀ ∞ M:=IsManifold.chart_mem_maximalAtlas _
  have hp:F (s,t)∈c.source:=mem_chart_source E _
  let X:=fun z:ℝ×ℝ=>c (F z)
  have hs:ContMDiffAt 𝓘(ℝ,ℝ) I₀ ∞ (fun u=>F (u,t)) s:=
    (variationS_slice_smooth F hF t).contMDiffAt
  have ht:ContMDiffAt 𝓘(ℝ,ℝ) I₀ ∞ (fun u=>F (s,u)) t:=
    (variationT_slice_smooth F hF s).contMDiffAt
  have hX:ContDiffAt ℝ ∞ X (s,t):=
    ((contMDiffAt_of_mem_maximalAtlas hc hp).comp (s,t) hF.contMDiffAt).contDiffAt
  have hL:HasFDerivAt (fderiv ℝ X) (fderiv ℝ (fderiv ℝ X) (s,t)) (s,t):=
    ((hX.fderiv_right (m:=1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
  have ev(a:ℝ×ℝ):HasFDerivAt (fun z=>fderiv ℝ X z a)
      ((ContinuousLinearMap.apply ℝ E a).comp (fderiv ℝ (fderiv ℝ X) (s,t))) (s,t):=
    (ContinuousLinearMap.apply ℝ E a).hasFDerivAt.comp (s,t) hL
  have sl:HasDerivAt (fun u:ℝ=>(u,t)) ((1:ℝ),(0:ℝ)) s:=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
  have tl:HasDerivAt (fun u:ℝ=>(s,u)) ((0:ℝ),(1:ℝ)) t:=
    (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
  have ds:= (ev (0,1)).comp_hasDerivAt s sl
  change HasDerivAt (fun u=>fderiv ℝ X (u,t) (0,1))
      (fderiv ℝ (fderiv ℝ X) (s,t) (1,0) (0,1)) s at ds
  have dt:= (ev (1,0)).comp_hasDerivAt t tl
  change HasDerivAt (fun u=>fderiv ℝ X (s,u) (1,0))
      (fderiv ℝ (fderiv ℝ X) (s,t) (0,1) (1,0)) t at dt
  have eqs:(fun u=>fderiv ℝ X (u,t) (0,1))=ᶠ[𝓝 s]
      chartField c (fun u=>F (u,t)) (fun u=>variationT F u t):=by
    filter_upwards [hs.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hp)] with u hu
    exact (variation_chart_T F hF c hc hu).symm
  have eqt:(fun u=>fderiv ℝ X (s,u) (1,0))=ᶠ[𝓝 t]
      chartField c (fun u=>F (s,u)) (fun u=>variationS F s u):=by
    filter_upwards [ht.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hp)] with u hu
    exact (variation_chart_S F hF c hc hu).symm
  have rate:deriv (chartField c (fun u=>F (u,t)) (fun u=>variationT F u t)) s=
      deriv (chartField c (fun u=>F (s,u)) (fun u=>variationS F s u)) t:=by
    rw [←eqs.deriv_eq,←eqt.deriv_eq,ds.deriv,dt.deriv]
    exact (hX.isSymmSndFDerivAt (by simp)).eq (1,0) (0,1)
  apply (AtlasChart.deriv_invertible c hc hp).injective
  change chartField c (fun u=>F (u,t)) (Jacobi.alongRate D (fun u=>F (u,t))
    (fun u=>variationT F u t)) s=chartField c (fun u=>F (s,u))
    (Jacobi.alongRate D (fun u=>F (s,u)) (fun u=>variationS F s u)) t
  rw [Jacobi.alongRate_chart D c hc hp hs (variationT_smoothAlongS F hF s t),
    Jacobi.alongRate_chart D c hc hp ht (variationS_smoothAlongT F hF s t),rate]
  apply congrArg (_+·)
  exact AtlasChart.connectionSymbol_symmetric D htor c hc hp _ _

variable [T3Space M]
attribute [local instance] tangentProductT2

/-- The actual exponential variation via the maximal geodesic flow. -/
def positiveExponentialVariation (D:Conn)
    (hreg:∀U:Set M,IsOpen U→ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (γ:ℝ→M)(V:(t:ℝ)→TangentSpace I₀ (γ t))(z:ℝ×ℝ):M:=
  maximalGeodesic D hreg (Jacobi.fieldLift γ V z.2) z.1

theorem positiveExponentialVariation_initial (D:Conn)
    (hreg:∀U:Set M,IsOpen U→ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (γ:ℝ→M)(V:(t:ℝ)→TangentSpace I₀ (γ t))(t:ℝ):
    positiveExponentialVariation D hreg γ V (0,t)=γ t ∧
    (variationS (positiveExponentialVariation D hreg γ V) 0 t:E)=V t:=by
  have h:=maximalGeodesic_initial D hreg (Jacobi.fieldLift γ V t)
  exact ⟨congrArg (fun p:TM=>p.1) h, congrArg (fun p:TM=>(p.2:E)) h⟩

theorem positiveExponentialVariation_fixed (D:Conn)
    (hreg:∀U:Set M,IsOpen U→ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (γ:ℝ→M)(V:(t:ℝ)→TangentSpace I₀ (γ t)){t:ℝ}(hV:V t=0)(s:ℝ):
    positiveExponentialVariation D hreg γ V (s,t)=γ t:=by
  unfold positiveExponentialVariation Jacobi.fieldLift
  rw [hV]
  exact congrArg (fun p:TM=>p.1) (zero_phase_fixed D hreg (γ t) s).2

/-- Completeness gives the jointly smooth *actual* exponential variation
and its genuine affine first-parameter slices. -/
theorem positiveExponentialVariation_spec
    (g:PseudoRiemannianMetric I₀ M)
    (hpos:∀p:M,∀v:TangentSpace I₀ p,v≠0→0<g.form p v v)
    (D:Conn)(hm:g.Compatible D)
    (hreg:∀U:Set M,IsOpen U→ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (hcomplete:letI:EMetricSpace M:=positiveRiemannianEMetric g hpos; CompleteSpace M)
    (γ:ℝ→M)(V:(t:ℝ)→TangentSpace I₀ (γ t))(hV:Jacobi.SmoothOn γ V univ):
    Jacobi.IsVariation D (positiveExponentialVariation D hreg γ V) univ:=by
  have total(u:TM):geodesicTimeDomain D hreg u=univ:=
    positive_metric_complete_geodesicTimeDomain_univ g hpos D hm hreg hcomplete u
  have dom:(maximalGeodesicFlow D hreg).domain=univ:=by
    ext z
    change z.1∈geodesicTimeDomain D hreg z.2 ↔ z∈univ
    rw [total]
    simp
  have hF:ContMDiff I₂ I₀ ∞ (positiveExponentialVariation D hreg γ V):=by
    have lift:ContMDiff 𝓘(ℝ,ℝ) I₁ ∞ (Jacobi.fieldLift γ V):=by
      rw [modelWithCornersSelf_prod]
      exact contMDiffOn_univ.mp hV
    have K:ContMDiff I₂ (𝓘(ℝ,ℝ).prod I₁) ∞
        (fun z:ℝ×ℝ=>(z.1,Jacobi.fieldLift γ V z.2)):=
      (contDiff_fst.contMDiff).prodMk (lift.comp contDiff_snd.contMDiff)
    have H:= (maximalGeodesicFlow D hreg).smooth
    rw [dom,contMDiffOn_univ] at H
    exact tangent_proj_smooth.comp (H.comp K)
  refine ⟨isOpen_univ,hF.contMDiffOn,fun t=>?_⟩
  have H:=(maximalGeodesic_spec D hreg (Jacobi.fieldLift γ V t)).1
  rw [total] at H
  exact H

/-- The complete flow formula agrees exactly with the native geometric
exponential on the true scaled vector. -/
theorem positiveExponentialVariation_eq_exponential
    (g:PseudoRiemannianMetric I₀ M)
    (hpos:∀p:M,∀v:TangentSpace I₀ p,v≠0→0<g.form p v v)
    (D:Conn)(hm:g.Compatible D)
    (hreg:∀U:Set M,IsOpen U→ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (hcomplete:letI:EMetricSpace M:=positiveRiemannianEMetric g hpos; CompleteSpace M)
    (γ:ℝ→M)(V:(t:ℝ)→TangentSpace I₀ (γ t))(s t:ℝ):
    positiveExponentialVariation D hreg γ V (s,t)=
      exponential D hreg (TotalSpace.mk' E (γ t) (s•V t)):=by
  have ht:s∈geodesicTimeDomain D hreg (Jacobi.fieldLift γ V t):=by
    rw [positive_metric_complete_geodesicTimeDomain_univ g hpos D hm hreg hcomplete]
    exact mem_univ _
  exact (exponential_radial D hreg (Jacobi.fieldLift γ V t) ht).2.symm

omit [T3Space M] in
/-- The second-parameter derivative along any radial slice of the
variation is an actual Jacobi field, after a true translation of the
second parameter to zero. -/
theorem positiveVariation_radialJacobi (D:Conn)
    (hreg:∀U:Set M,IsOpen U→ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (htor:D.torsion=0)
    (F:ℝ×ℝ→M)(hF:Jacobi.IsVariation D F univ)(t:ℝ):
    Jacobi.IsJacobiOn D hreg htor (fun s=>F (s,t)) (fun s=>variationT F s t) univ:=by
  let G:=fun z:ℝ×ℝ=>F (z.1,t+z.2)
  have hG:ContMDiff I₂ I₀ ∞ G:=
    (contMDiffOn_univ.mp hF.2.1).comp
      ((contDiff_fst.prodMk (contDiff_const.add contDiff_snd)).contMDiff)
  have vG:Jacobi.IsVariation D G univ:=by
    refine ⟨isOpen_univ,hG.contMDiffOn,?_⟩
    intro u
    exact hF.2.2 (t+u)
  have gJac:=Jacobi.variation_isJacobi D hreg htor vG
  have ec:Jacobi.centerCurve G=(fun s=>F (s,t)):=by funext s; simp [Jacobi.centerCurve,G]
  have ev:∀s,(Jacobi.variationField G s:E)=variationT F s t:=by
    intro s
    let c:=chartAt E (F (s,t))
    have hc:c∈IsManifold.maximalAtlas I₀ ∞ M:=IsManifold.chart_mem_maximalAtlas _
    have hp:F (s,t)∈c.source:=mem_chart_source E _
    let X:=fun z:ℝ×ℝ=>c (F z)
    let trans:=fun z:ℝ×ℝ=>(z.1,t+z.2)
    have htr:trans (s,0)=(s,t):=by simp [trans]
    have dtrans:HasFDerivAt trans (ContinuousLinearMap.id ℝ (ℝ×ℝ)) (s,0):=by
      have h:=((hasFDerivAt_id (𝕜:=ℝ) (s,0)).const_add ((0:ℝ),t))
      convert h using 1
      funext z
      exact Prod.ext (by simp [trans]) rfl
    have hX:ContDiffAt ℝ ∞ X (s,t):=
      ((contMDiffAt_of_mem_maximalAtlas hc hp).comp (s,t) (contMDiffOn_univ.mp hF.2.1).contMDiffAt).contDiffAt
    have hD:HasFDerivAt X (fderiv ℝ X (s,t)) (trans (s,0)):=by rw [htr];exact (hX.differentiableAt (by simp)).hasFDerivAt
    have eq:=hD.comp (s,0) dtrans
    have hpG:G (s,0)∈c.source:=by simpa [G] using hp
    have ch:=Jacobi.chart_variationField c hc G s hG.contMDiffAt hpG
    change fderiv ℝ (X∘trans) (s,0) (0,1)=mvfderiv I₀ c (G (s,0)) (Jacobi.variationField G s) at ch
    rw [eq.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] at ch
    have b:G (s,0)=F (s,t):=by simp [G]
    apply (AtlasChart.deriv_invertible c hc hp).injective
    change mvfderiv I₀ c (F (s,t)) (Jacobi.variationField G s)=mvfderiv I₀ c (F (s,t)) (variationT F s t)
    rw [variation_chart_T F (contMDiffOn_univ.mp hF.2.1) c hc hp]
    exact (b ▸ ch).symm
  convert gJac using 1
  · exact ec.symm
  · funext s
    exact (ev s).symm
  · simp

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalRiemannian
