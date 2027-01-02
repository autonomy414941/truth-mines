/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativePositiveNormalDistance
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.ScalarIntervalDerivative
public import TruthMines.Core.Geometry.Lorentzian.Jacobi.MetricRate
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! # First variation of a positive geodesic segment in an actual chart

A smooth additive coordinate variation of a unit-speed affine geodesic
has genuine Riemannian length. Its derivative is the difference of the
actual endpoint metric pairings, by compatibility and torsion freeness.
This is the geodesic-segment part of Löh, Theorem 3.2.8. -/

@[expose] public noncomputable section
open Set Filter Metric Bundle MeasureTheory Manifold
open scoped Manifold Topology ContDiff Interval ENNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalRiemannian
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {E M:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M→Type _)

theorem positiveChart_inverse_metric (g:PseudoRiemannianMetric I₀ M)
    (c:OpenPartialHomeomorph M E)(hc:c∈IsManifold.maximalAtlas I₀ ∞ M)
    {y:E}(hy:y∈c.target)(u v:E):
    AtlasChart.metricInChart g c y u v =
      g.form (c.symm y) (mfderiv I₀ I₀ c.symm y u) (mfderiv I₀ I₀ c.symm y v):=by
  change g.form (c.symm y) ((mfderiv I₀ I₀ c (c.symm y)).inverse u)
    ((mfderiv I₀ I₀ c (c.symm y)).inverse v)=_
  rw [show (mfderiv I₀ I₀ c (c.symm y)).inverse u=mfderiv I₀ I₀ c.symm y u from
    AtlasChart.field_eq_inverse_derivative c hc hy u,
    show (mfderiv I₀ I₀ c (c.symm y)).inverse v=mfderiv I₀ I₀ c.symm y v from
    AtlasChart.field_eq_inverse_derivative c hc hy v]

theorem positiveChart_metric_pos (g:PseudoRiemannianMetric I₀ M)
    (hpos:∀p:M,∀v:TangentSpace I₀ p,v≠0→0<g.form p v v)
    (c:OpenPartialHomeomorph M E)(hc:c∈IsManifold.maximalAtlas I₀ ∞ M)
    {y:E}(hy:y∈c.target){u:E}(hu:u≠0):
    0<AtlasChart.metricInChart g c y u u:=by
  rw [positiveChart_inverse_metric g c hc hy]
  apply hpos
  intro he
  have E:=inverse_chart_derivative c hc hy u
  rw [he,map_zero] at E
  exact hu E.symm

/-- A genuine manifold curve obtained by adding the chosen variation field
in a single coordinate chart. -/
def positiveChartVariation (c:OpenPartialHomeomorph M E)(γ:ℝ→M)(V:ℝ→E)(s t:ℝ):M:=
  c.symm (c (γ t)+s•V t)

/-- Its actual coordinate speed integral on the reference segment. -/
def positiveChartVariationLength (g:PseudoRiemannianMetric I₀ M)
    (c:OpenPartialHomeomorph M E)(γ:ℝ→M)(V:ℝ→E)(a b s:ℝ):ℝ:=
  ∫t in a..b,Real.sqrt (AtlasChart.metricInChart g c (c (γ t)+s•V t)
    (deriv (fun t=>c (γ t)) t+s•deriv V t)
    (deriv (fun t=>c (γ t)) t+s•deriv V t))

/-- On a compact genuine affine geodesic segment, an ordinary chart
variation has true length and its first derivative is the endpoint
term. A common open parameter neighborhood is obtained from compactness;
in particular, positivity of the speed is not an additional premise. -/
theorem positiveChart_geodesic_segment_firstVariation
    (g:PseudoRiemannianMetric I₀ M)
    (hpos:∀p:M,∀v:TangentSpace I₀ p,v≠0→0<g.form p v v)
    (D:Conn)(hmet:g.Compatible D)(htor:D.torsion=0)
    (c:OpenPartialHomeomorph M E)(hc:c∈IsManifold.maximalAtlas I₀ ∞ M)
    {J:Set ℝ}(hJ:IsOpen J){a b:ℝ}(hab:a<b)(hseg:Icc a b⊆J)
    (γ:ℝ→M)(hg:IsGeodesicOn D γ J)(hchart:MapsTo γ J c.source)
    (hunit:∀t∈Icc a b,g.form (γ t) (curveVelocity (I:=I₀) γ t) (curveVelocity (I:=I₀) γ t)=1)
    (V:ℝ→E)(hV:ContDiffOn ℝ ∞ V J):
    letI:RiemannianBundle (fun p:M=>TangentSpace I₀ p):=positiveRiemannianBundle g hpos
    (∃U:Set ℝ,IsOpen U∧0∈U∧∀s∈U,
      (∀t∈Icc a b,c (γ t)+s•V t∈c.target)∧
      ContMDiffOn 𝓘(ℝ,ℝ) I₀ 1 (positiveChartVariation c γ V s) (Icc a b)∧
      0≤positiveChartVariationLength g c γ V a b s∧
      pathELength I₀ (positiveChartVariation c γ V s) a b=
        ENNReal.ofReal (positiveChartVariationLength g c γ V a b s))∧
    HasDerivAt (positiveChartVariationLength g c γ V a b)
      (AtlasChart.metricInChart g c (c (γ b)) (V b) (chartVelocity c γ b)-
        AtlasChart.metricInChart g c (c (γ a)) (V a) (chartVelocity c γ a)) 0:=by
  let _:RiemannianBundle (fun p:M=>TangentSpace I₀ p):=positiveRiemannianBundle g hpos
  let x:ℝ→E:=fun t=>c (γ t)
  let B:=AtlasChart.metricInChart g c
  have hx:ContDiffOn ℝ ∞ x J:=by
    intro t ht
    exact (((contMDiffAt_of_mem_maximalAtlas hc (hchart ht)).comp t
      (hg.1.contMDiffAt (hJ.mem_nhds ht))).contDiffAt).contDiffWithinAt
  have xd(t:ℝ)(ht:t∈J):HasDerivAt x (chartVelocity c γ t) t:=
    chart_curve_hasDerivAt (contMDiffAt_of_mem_maximalAtlas hc (hchart ht))
      (hg.1.contMDiffAt (hJ.mem_nhds ht))
  let v:=deriv x
  have v_eq(t:ℝ)(ht:t∈J):v t=chartVelocity c γ t:=(xd t ht).deriv
  have hv:ContDiffOn ℝ ∞ v J:=hx.deriv_of_isOpen hJ (by simp)
  let Ξ:=fun q:ℝ×ℝ=>x q.2+q.1•V q.2
  let T:=fun q:ℝ×ℝ=>v q.2+q.1•deriv V q.2
  let Jp:=(univ:Set ℝ)×ˢJ
  have Jpo:IsOpen Jp:=isOpen_univ.prod hJ
  have Ξs:ContDiffOn ℝ ∞ Ξ Jp:=
    (hx.comp contDiffOn_snd (fun _ hz=>hz.2)).add
      (contDiffOn_fst.smul (hV.comp contDiffOn_snd (fun _ hz=>hz.2)))
  have Ts:ContDiffOn ℝ ∞ T Jp:=
    (hv.comp contDiffOn_snd (fun _ hz=>hz.2)).add
      (contDiffOn_fst.smul ((hV.deriv_of_isOpen hJ (by simp)).comp contDiffOn_snd (fun _ hz=>hz.2)))
  let W:=Jp∩Ξ⁻¹'c.target
  have Wo:IsOpen W:=Ξs.continuousOn.isOpen_inter_preimage Jpo c.open_target
  let P:=fun q:ℝ×ℝ=>B (Ξ q) (T q) (T q)
  have Ps:ContDiffOn ℝ ∞ P W:=by
    have hT:=Ts.mono (show W⊆Jp from inter_subset_left)
    exact (((AtlasChart.metricInChart_smooth g c hc).comp (Ξs.mono inter_subset_left)
      (fun _ h=>h.2)).clm_apply hT).clm_apply hT
  have hK:({0}:Set ℝ)×ˢIcc a b⊆W:=by
    intro q hq
    refine ⟨⟨mem_univ _,hseg hq.2⟩,?_⟩
    change x q.2+q.1•V q.2∈c.target
    rw [mem_singleton_iff.mp hq.1,zero_smul,add_zero]
    exact c.map_source (hchart (hseg hq.2))
  have base(t:ℝ)(ht:t∈Icc a b):P (0,t)=1:=by
    change B (x t+0•V t) (v t+0•deriv V t) (v t+0•deriv V t)=1
    simp only [zero_smul,add_zero,v_eq t (hseg ht)]
    exact (Jacobi.chart_metric_pair g c hc (hchart (hseg ht)) _ _).trans (hunit t ht)
  let Wp:=W∩P⁻¹'Ioi 0
  have Wpo:IsOpen Wp:=Ps.continuousOn.isOpen_inter_preimage Wo isOpen_Ioi
  have Kp:({0}:Set ℝ)×ˢIcc a b⊆Wp:=by
    intro q hq
    refine ⟨hK hq,?_⟩
    change 0<P q
    rw [show q=(0,q.2) from Prod.ext (mem_singleton_iff.mp hq.1) rfl,base _ hq.2]
    norm_num
  obtain ⟨U,L,Uo,_,u0,lK,UL⟩:=generalized_tube_lemma isCompact_singleton isCompact_Icc Wpo Kp
  have zo:(0:ℝ)∈U:=u0 (mem_singleton 0)
  have strip:U×ˢIcc a b⊆Wp:=fun q hq=>UL ⟨hq.1,lK hq.2⟩
  let S:=fun q:ℝ×ℝ=>Real.sqrt (P q)
  have Ss:ContDiffOn ℝ 2 S Wp:=by
    intro q hq
    exact (((Ps.contDiffAt (Wo.mem_nhds hq.1)).sqrt (ne_of_gt hq.2)).of_le (by simp)).contDiffWithinAt
  have posmap(s:ℝ)(hs:s∈U)(t:ℝ)(ht:t∈Icc a b):Ξ (s,t)∈c.target:=(strip ⟨hs,ht⟩).1.2
  have speedDer(s:ℝ)(t:ℝ)(ht:t∈J):HasDerivAt (fun t=>Ξ (s,t)) (T (s,t)) t:=by
    exact ((hx.differentiableOn (by simp) t ht).differentiableAt (hJ.mem_nhds ht)).hasDerivAt.add
      (((hV.differentiableOn (by simp) t ht).differentiableAt (hJ.mem_nhds ht)).hasDerivAt.const_smul s)
  refine ⟨⟨U,Uo,zo,?_⟩,?_⟩
  · intro s hs
    have γs:ContMDiffOn 𝓘(ℝ,ℝ) I₀ 1 (positiveChartVariation c γ V s) (Icc a b):=by
      intro t ht
      have d:ContDiffAt ℝ ∞ (fun t=>Ξ (s,t)) t:=
        (hx.contDiffAt (hJ.mem_nhds (hseg ht))).add
          (contDiffAt_const.smul (hV.contDiffAt (hJ.mem_nhds (hseg ht))))
      exact ((contMDiffAt_symm_of_mem_maximalAtlas hc (posmap s hs t ht)).comp t
        d.contMDiffAt).of_le (by simp) |>.contMDiffWithinAt
    have cs:ContinuousOn (fun t=>S (s,t)) (Icc a b):=
      Ss.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ ht=>strip ⟨hs,ht⟩)
    refine ⟨fun t ht=>posmap s hs t ht,γs,?_,?_⟩
    · exact intervalIntegral.integral_nonneg hab.le (fun _ _=>Real.sqrt_nonneg _)
    · change pathELength I₀ (positiveChartVariation c γ V s) a b=ENNReal.ofReal (∫t in a..b,S (s,t))
      rw [pathELength_eq_lintegral_mfderiv_Icc,intervalIntegral.integral_of_le hab.le,
        restrict_Ioc_eq_restrict_Icc,
        ofReal_integral_eq_lintegral_ofReal (cs.integrableOn_compact isCompact_Icc)
          (ae_of_all _ fun _=>Real.sqrt_nonneg _)]
      apply setLIntegral_congr_fun measurableSet_Icc
      intro t ht
      let A:=mfderiv I₀ I₀ c.symm (Ξ (s,t))
      have hmd:mfderiv 𝓘(ℝ,ℝ) I₀ (positiveChartVariation c γ V s) t 1=A (T (s,t)):=by
        change mfderiv 𝓘(ℝ,ℝ) I₀ ((c.symm:E→M)∘(fun t=>Ξ (s,t))) t 1=_
        rw [mfderiv_comp_apply t
          ((contMDiffAt_symm_of_mem_maximalAtlas hc (posmap s hs t ht)).mdifferentiableAt (by simp))
          (speedDer s t (hseg ht)).differentiableAt.mdifferentiableAt,mfderiv_eq_fderiv]
        change A (fderiv ℝ (fun t=>Ξ (s,t)) t 1)=_
        rw [fderiv_apply_one_eq_deriv,(speedDer s t (hseg ht)).deriv]
      have hsq:‖A (T (s,t))‖^2=P (s,t):=
        (positiveRiemannian_norm_sq g hpos _ _).trans
          (positiveChart_inverse_metric g c hc (posmap s hs t ht) _ _).symm
      have hN:‖A (T (s,t))‖=S (s,t):=by
        change ‖A (T (s,t))‖=Real.sqrt (P (s,t))
        nlinarith [hsq,Real.sq_sqrt (le_of_lt (strip (show (s,t)∈U×ˢIcc a b from ⟨hs,ht⟩)).2),
          norm_nonneg (A (T (s,t))),Real.sqrt_nonneg (P (s,t))]
      change ‖mfderiv 𝓘(ℝ,ℝ) I₀ (positiveChartVariation c γ V s) t 1‖ₑ=ENNReal.ofReal (S (s,t))
      rw [hmd,←ofReal_norm,hN]
  · have derI:HasDerivAt (fun s=>∫t in a..b,S (s,t))
        (∫t in a..b,deriv (fun s=>S (s,t)) 0) 0:=
      (compactInterval_two_jet_has Uo zo hab.le Wpo strip Ss).1
    let H:=fun t=>B (x t) (V t) (v t)
    have hPoint(t:ℝ)(ht:t∈Icc a b):deriv (fun s=>S (s,t)) 0=deriv H t:=by
      have hJt:=hseg ht
      have hct:=hchart hJt
      let Γ:=AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (γ t)
      have sym(y z:E):B (x t) y z=B (x t) z y:=by
        unfold B AtlasChart.metricInChart
        exact g.symmetric _ _ _
      have hB:HasFDerivAt B (fderiv ℝ B (x t)) (x t):=
        (((AtlasChart.metricInChart_smooth g c hc).contDiffAt
          (c.open_target.mem_nhds (c.map_source hct))).differentiableAt (by simp)).hasFDerivAt
      have rate(y z w:E):fderiv ℝ B (x t) y z w=
          B (x t) (Γ z y) w+B (x t) (Γ w y) z:=by
        have R:=AtlasChart.metricInChart_compatible_rate g D hmet c hc (c.map_source hct) y z w
        rw [c.left_inv hct] at R
        exact R
      have tor(y z:E):Γ y z=Γ z y:=AtlasChart.connectionSymbol_symmetric D htor c hc hct y z
      have dX:HasDerivAt (fun s:ℝ=>Ξ (s,t)) (V t) 0:=by
        simpa [Ξ] using ((hasDerivAt_id (0:ℝ)).smul_const (V t)).const_add (x t)
      have dT:HasDerivAt (fun s:ℝ=>T (s,t)) (deriv V t) 0:=by
        simpa [T] using ((hasDerivAt_id (0:ℝ)).smul_const (deriv V t)).const_add (v t)
      have Hs:HasDerivAt (fun s=>P (s,t))
          (fderiv ℝ B (x t) (V t) (v t) (v t)+
            B (x t) (deriv V t) (v t)+B (x t) (v t) (deriv V t)) 0:=by
        have K:HasDerivAt (fun s=>B (Ξ (s,t))) (fderiv ℝ B (x t) (V t)) 0:=by
          have hX:Ξ (0,t)=x t:=by simp [Ξ]
          have hB':HasFDerivAt B (fderiv ℝ B (x t)) (Ξ (0,t)):=by rw [hX];exact hB
          exact HasFDerivAt.comp_hasDerivAt (x:=0) (f:=fun s=>Ξ (s,t)) (l:=B) hB' dX
        simpa [P,T,Ξ] using (K.clm_apply dT).clm_apply dT
      have dS:=Hs.sqrt (by rw [base t ht];norm_num)
      have hD:HasDerivAt v (-Γ (v t) (v t)) t:=by
        have F:=hg.2 c hc t hJt hct
        rw [←AtlasChart.connectionSymbol_apply (Module.finBasis ℝ E) c hc D hct] at F
        rw [←v_eq t hJt] at F
        have he:v=ᶠ[𝓝 t] chartVelocity c γ:=by
          filter_upwards [hJ.mem_nhds hJt] with s hs using v_eq s hs
        exact F.congr_of_eventuallyEq he
      have dV:HasDerivAt V (deriv V t) t:=
        ((hV.contDiffAt (hJ.mem_nhds hJt)).differentiableAt (by simp)).hasDerivAt
      have dxt:HasDerivAt x (v t) t:=by rw [v_eq t hJt];exact xd t hJt
      have dBx:HasDerivAt (fun s=>B (x s)) (fderiv ℝ B (x t) (v t)) t:=
        HasFDerivAt.comp_hasDerivAt (x:=t) (f:=x) (l:=B) hB dxt
      have dH:HasDerivAt H
          (fderiv ℝ B (x t) (v t) (V t) (v t)+
            B (x t) (deriv V t) (v t)+B (x t) (V t) (-Γ (v t) (v t))) t:=
        (dBx.clm_apply dV).clm_apply hD
      rw [show (fun s=>S (s,t))=(fun s=>Real.sqrt (P (s,t))) from rfl,dS.deriv,dH.deriv,
        base t ht,Real.sqrt_one,rate,rate,tor (v t) (V t),
        map_neg,sym (v t) (deriv V t),sym (Γ (v t) (v t)) (V t)]
      ring
    have hBx:ContDiffOn ℝ ∞ (fun t=>B (x t)) J:=
      (AtlasChart.metricInChart_smooth g c hc).comp hx (fun _ ht=>c.map_source (hchart ht))
    have hBV:ContDiffOn ℝ ∞ (fun t=>B (x t) (V t)) J:=hBx.clm_apply hV
    have hH:ContDiffOn ℝ 1 H J:=(hBV.clm_apply hv).of_le (by simp)
    have iH:(∫t in a..b,deriv H t)=H b-H a:=
      intervalIntegral.integral_deriv_eq_sub
        (fun t ht=>(hH.contDiffAt (hJ.mem_nhds (hseg (uIcc_of_le hab.le ▸ ht)))).differentiableAt one_ne_zero)
        ((hH.deriv_of_isOpen hJ (show (0:ℕ∞ω)+1≤1 by norm_num)).continuousOn.mono hseg |>.intervalIntegrable_of_Icc hab.le)
    rw [intervalIntegral.integral_congr (fun t ht=>hPoint t (uIcc_of_le hab.le ▸ ht)),iH] at derI
    change HasDerivAt (fun s=>∫t in a..b,S (s,t))
      (B (x b) (V b) (chartVelocity c γ b)-B (x a) (V a) (chartVelocity c γ a)) 0
    rw [←v_eq b (hseg ⟨hab.le,le_rfl⟩),←v_eq a (hseg ⟨le_rfl,hab.le⟩)]
    exact derI

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalRiemannian
