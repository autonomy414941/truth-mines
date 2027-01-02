/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskHalfFluxCutoff
public import TruthMines.Results.KerrDeSitterUniqueness.NativeMicroscopicQPeriodizationGeometry
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Actual diameter term in the half-disk flux

Fubini on the genuine product coordinates and the substitution
y=t/(n+1) express the cutoff-gradient term as the normal component
on disk slices. The slice is continuous at y=0 by dominated
convergence, and the smooth-transition derivative has integral one.
-/
@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff Interval BigOperators
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

def halfSliceIntegrand (F:Plane→Plane)(r:ℝ)(p:ℝ×ℝ):ℝ :=
  (ball (0:Plane) r).indicator (fun z=>F z 1) (microscopicEuclidean p)

def halfSliceIntegral (F:Plane→Plane)(r y:ℝ):ℝ :=
  ∫ x in Icc (-r) r,halfSliceIntegrand F r (x,y)

private theorem halfSlice_coordinate_norm (x y:ℝ):
    |x|≤‖microscopicEuclidean (x,y)‖:=by
  simpa [microscopicEuclidean] using microscopic_coordinate_abs_le (microscopicEuclidean (x,y)) 0

private theorem halfSlice_norm_zero (x:ℝ):‖microscopicEuclidean (x,0)‖=|x|:=by
  rw [PiLp.norm_eq_of_L2]
  simp [microscopicEuclidean,Fin.sum_univ_two,Real.norm_eq_abs,sq_abs,Real.sqrt_sq_eq_abs]

private theorem halfSliceIntegrand_measurable (F:Plane→Plane)(hF:Continuous F)(r:ℝ):
    Measurable (halfSliceIntegrand F r):=
  ((((EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).continuous.comp hF).measurable.indicator
    measurableSet_ball).comp microscopicEuclidean_smooth.continuous.measurable)

private theorem halfSliceIntegrand_abs_bound (F:Plane→Plane)(hF:Continuous F)(r:ℝ):
    ∃ C≥0,∀ p:ℝ×ℝ,|halfSliceIntegrand F r p|≤C:=by
  obtain ⟨C,hC⟩:=
    (isCompact_closedBall (0:Plane) r).exists_bound_of_continuousOn
      (((EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).continuous.comp hF).continuousOn)
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro p
  by_cases hp:microscopicEuclidean p∈ball (0:Plane) r
  · have h:=hC (microscopicEuclidean p) (ball_subset_closedBall hp)
    simpa [halfSliceIntegrand,indicator,hp,Real.norm_eq_abs] using h.trans (le_max_left C 0)
  · simp [halfSliceIntegrand,indicator,hp]

private theorem halfSliceIntegrand_zero_outside (F:Plane→Plane)(r x y:ℝ)
    (hx:x∉Icc (-r) r):halfSliceIntegrand F r (x,y)=0:=by
  have ht:¬microscopicEuclidean (x,y)∈ball (0:Plane) r:=by
    intro h
    have h':‖microscopicEuclidean (x,y)‖<r:=by simpa using h
    have hx':|x|≤r:=(halfSlice_coordinate_norm x y).trans h'.le
    exact hx (abs_le.mp hx')
  simp [halfSliceIntegrand,indicator,ht]

private theorem halfSliceIntegral_eq_full (F:Plane→Plane)(r y:ℝ):
    halfSliceIntegral F r y=∫ x:ℝ,halfSliceIntegrand F r (x,y):=by
  unfold halfSliceIntegral
  rw [←integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx:x∈Icc (-r) r
  · simp [indicator,hx]
  · simp [indicator,hx,halfSliceIntegrand_zero_outside F r x y hx]

theorem halfSliceIntegral_measurable (F:Plane→Plane)(hF:Continuous F)(r:ℝ):
    Measurable (halfSliceIntegral F r):=
  (halfSliceIntegrand_measurable F hF r).stronglyMeasurable.integral_prod_left'.measurable

private theorem halfSliceIntegral_abs_bound (F:Plane→Plane)(hF:Continuous F)(r:ℝ):
    ∃ C≥0,∀ y,|halfSliceIntegral F r y|≤C:=by
  obtain ⟨C,hC,h⟩:=halfSliceIntegrand_abs_bound F hF r
  let μ:Measure ℝ:=volume.restrict (Icc (-r) r)
  let :IsFiniteMeasure μ:=isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  refine ⟨C*μ.real univ,mul_nonneg hC ENNReal.toReal_nonneg,?_⟩
  intro y
  have hm:Measurable (fun x:ℝ=>halfSliceIntegrand F r (x,y)):=
    (halfSliceIntegrand_measurable F hF r).comp (measurable_id.prodMk measurable_const)
  have hi:Integrable (fun x:ℝ=>halfSliceIntegrand F r (x,y)) μ:=
    (integrable_const C).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x=>by simpa [Real.norm_eq_abs] using h (x,y))
  calc
    _≤∫ x,‖halfSliceIntegrand F r (x,y)‖ ∂μ:=by
      simpa [halfSliceIntegral,μ,Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ:=μ) (fun x:ℝ=>halfSliceIntegrand F r (x,y))
    _≤∫ _x:ℝ,C ∂μ:=integral_mono_ae hi.norm (integrable_const _)
      (Filter.Eventually.of_forall fun x=>by simpa [Real.norm_eq_abs] using h (x,y))
    _=_:=by simp [mul_comm]

/-- The actual disk slice integral is continuous at the diameter.
For |x|≥r the disk indicator vanishes on the entire vertical line. -/
theorem halfSliceIntegral_continuousAt_zero (F:Plane→Plane)(hF:Continuous F)(r:ℝ):
    ContinuousAt (halfSliceIntegral F r) 0:=by
  obtain ⟨C,_,hC⟩:=halfSliceIntegrand_abs_bound F hF r
  let μ:Measure ℝ:=volume.restrict (Icc (-r) r)
  let :IsFiniteMeasure μ:=isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  change Tendsto (fun y=>∫ x,halfSliceIntegrand F r (x,y) ∂μ) (𝓝 0)
    (𝓝 (∫ x,halfSliceIntegrand F r (x,0) ∂μ))
  apply tendsto_integral_filter_of_dominated_convergence (fun _=>C)
  · filter_upwards with y
    exact ((halfSliceIntegrand_measurable F hF r).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  · filter_upwards with y
    filter_upwards with x
    simpa [Real.norm_eq_abs] using hC (x,y)
  · exact integrable_const _
  · filter_upwards with x
    by_cases hx:|x|<r
    · have h0:microscopicEuclidean (x,0)∈ball (0:Plane) r:=by
        simpa [halfSlice_norm_zero] using hx
      have hm:ContinuousAt (fun y:ℝ=>microscopicEuclidean (x,y)) 0:=
        (microscopicEuclidean_smooth.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt
      have hmem:=hm.eventually (isOpen_ball.mem_nhds h0)
      have hlim:Tendsto (fun y:ℝ=>F (microscopicEuclidean (x,y)) 1) (𝓝 0)
          (𝓝 (F (microscopicEuclidean (x,0)) 1)):=
        (((EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).continuous.comp hF).continuousAt.tendsto).comp hm
      rw [show halfSliceIntegrand F r (x,0)=F (microscopicEuclidean (x,0)) 1 by
        simp [halfSliceIntegrand,indicator,h0] ]
      exact hlim.congr' (by filter_upwards [hmem] with y hy; change microscopicEuclidean (x,y)∈ball (0:Plane) r at hy; simp [halfSliceIntegrand,indicator,hy])
    · have h (y:ℝ):halfSliceIntegrand F r (x,y)=0:=by
        have hh:¬microscopicEuclidean (x,y)∈ball (0:Plane) r:=by
          intro h
          have h':‖microscopicEuclidean (x,y)‖<r:=by simpa using h
          exact hx ((halfSlice_coordinate_norm x y).trans_lt h')
        simp [halfSliceIntegrand,indicator,hh]
      simp_rw [h]
      exact tendsto_const_nhds

theorem halfSliceIntegral_zero (F:Plane→Plane){r:ℝ}(hr:0<r):
    halfSliceIntegral F r 0=∫ t in -r..r,F (microscopicEuclidean (t,0)) 1:=by
  unfold halfSliceIntegral
  rw [show (fun x=>halfSliceIntegrand F r (x,0)) =
      (Ioo (-r) r).indicator (fun x=>F (microscopicEuclidean (x,0)) 1) by
    funext x
    simp only [halfSliceIntegrand,indicator,mem_ball,dist_zero_right,halfSlice_norm_zero,abs_lt,mem_Ioo],
    integral_indicator measurableSet_Ioo,Measure.restrict_restrict measurableSet_Ioo,
    show Ioo (-r) r ∩ Icc (-r) r = Ioo (-r) r from inter_eq_left.mpr Ioo_subset_Icc_self,
    setIntegral_congr_set Ioo_ae_eq_Ioc,←intervalIntegral.integral_of_le (by linarith : -r≤r)]

private theorem transition_deriv_zero_outside {t:ℝ}(ht:t∉Icc (0:ℝ) 1):
    deriv Real.smoothTransition t=0:=by
  by_cases h:t<0
  · have he:Real.smoothTransition=ᶠ[𝓝 t](fun _=>0) := by
      filter_upwards [Iio_mem_nhds h] with y hy
      exact Real.smoothTransition.zero_of_nonpos hy.le
    rw [he.deriv_eq,deriv_const]
  · have h':1<t:=lt_of_not_ge (fun hle=>ht ⟨le_of_not_gt h,hle⟩)
    have he:Real.smoothTransition=ᶠ[𝓝 t](fun _=>1) := by
      filter_upwards [Ioi_mem_nhds h'] with y hy
      exact Real.smoothTransition.one_of_one_le hy.le
    rw [he.deriv_eq,deriv_const]

private theorem transition_deriv_integral :
    (∫ t in Icc (0:ℝ) 1,deriv Real.smoothTransition t)=1:=by
  have hd:∀t:ℝ,HasDerivAt Real.smoothTransition (deriv Real.smoothTransition t) t:=
    fun t=>((Real.smoothTransition.contDiff:ContDiff ℝ ∞ Real.smoothTransition).differentiable (by simp) t).hasDerivAt
  have hc:Continuous (deriv Real.smoothTransition):=
    (Real.smoothTransition.contDiff:ContDiff ℝ ∞ Real.smoothTransition).continuous_deriv (by simp)
  rw [setIntegral_congr_set Ioo_ae_eq_Icc.symm, setIntegral_congr_set Ioo_ae_eq_Ioc,←intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>hd t) (hc.intervalIntegrable _ _)]
  simp

/-- Exact Fubini and real scaling substitution for the cutoff-gradient
term. The normal component is evaluated at the genuine disk slice. -/
theorem halfCutoffRate_integral_eq_slice (F:Plane→Plane)(hF:Continuous F)(r:ℝ)(n:ℕ):
    (∫ z in ball (0:Plane) r,halfCutoffRate n z*F z 1)=
      ∫ t in Icc (0:ℝ) 1,deriv Real.smoothTransition t*halfSliceIntegral F r (t/halfCutScale n):=by
  let k:=halfCutScale n
  have hk:0<k:=halfCutScale_pos n
  have hc:Continuous (fun z=>halfCutoffRate n z*F z 1):=
    (halfCutoffRate_continuous n).mul ((EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).continuous.comp hF)
  let g:ℝ×ℝ→ℝ:=fun p=>k*deriv Real.smoothTransition (k*p.2)*halfSliceIntegrand F r p
  have hg_eq:g=fun p=>(ball (0:Plane) r).indicator
      (fun z=>halfCutoffRate n z*F z 1) (microscopicEuclidean p):=by
    funext p
    simp [g,k,halfSliceIntegrand,indicator,halfCutoffRate,microscopicEuclidean]
  have hi:IntegrableOn (fun z=>halfCutoffRate n z*F z 1) (ball (0:Plane) r):=
    (hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hgi:Integrable g ((volume:Measure ℝ).prod volume):=by
    change Integrable g (volume : Measure (ℝ×ℝ))
    rw [hg_eq]
    exact microscopicMeasureEquiv_preserving.integrable_comp_of_integrable
      ((integrable_indicator_iff measurableSet_ball).2 hi)
  have htrans:
      (∫ z in ball (0:Plane) r,halfCutoffRate n z*F z 1)=∫ p:ℝ×ℝ,g p:=by
    rw [←integral_indicator measurableSet_ball,hg_eq]
    exact (microscopicMeasureEquiv_preserving.integral_comp
      microscopicMeasureEquiv.measurableEmbedding _).symm
  rw [htrans]
  change (∫ p:ℝ×ℝ,g p ∂(volume.prod volume))=_
  rw [integral_prod_symm g hgi]
  simp_rw [g,integral_const_mul,←halfSliceIntegral_eq_full F r]
  let H:ℝ→ℝ:=fun t=>deriv Real.smoothTransition t*halfSliceIntegral F r (t/k)
  have hH : (∫ y:ℝ,k*deriv Real.smoothTransition (k*y)*halfSliceIntegral F r y)=
      ∫ t:ℝ,H t:=by
    have h : (fun y:ℝ=>k*deriv Real.smoothTransition (k*y)*halfSliceIntegral F r y)=
        (fun y=>k*H (k*y)):=by
      funext y
      dsimp [H]
      rw [show k*y/k=y by field_simp [hk.ne'] ]
      ring
    rw [h,integral_const_mul,Measure.integral_comp_mul_left H k,abs_of_pos (inv_pos.mpr hk)]
    simp only [smul_eq_mul]
    field_simp [hk.ne']
  rw [hH,←integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht:t∈Icc (0:ℝ) 1 <;> simp [H,k,indicator,ht,transition_deriv_zero_outside]

/-- The actual cutoff normal term tends to the diameter flux, with
the sign determined by the outward normal of the upper half-disk. -/
theorem tendsto_halfCutoffRate_integral (F:Plane→Plane)(hF:Continuous F){r:ℝ}(hr:0<r):
    Tendsto (fun n=>∫ z in ball (0:Plane) r,halfCutoffRate n z*F z 1) atTop
      (𝓝 (∫ t in -r..r,F (microscopicEuclidean (t,0)) 1)):=by
  simp_rw [halfCutoffRate_integral_eq_slice F hF r]
  rw [←halfSliceIntegral_zero F hr,show halfSliceIntegral F r 0=
      (∫ t in Icc (0:ℝ) 1,deriv Real.smoothTransition t*halfSliceIntegral F r 0) by
        rw [integral_mul_const,transition_deriv_integral,one_mul] ]
  obtain ⟨C,hC,hB⟩:=halfSliceIntegral_abs_bound F hF r
  let μ:Measure ℝ:=volume.restrict (Icc (0:ℝ) 1)
  let :IsFiniteMeasure μ:=isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  have hc:Continuous (deriv Real.smoothTransition):=
    (Real.smoothTransition.contDiff:ContDiff ℝ ∞ Real.smoothTransition).continuous_deriv (by simp)
  apply tendsto_integral_of_dominated_convergence (fun t=>|deriv Real.smoothTransition t| * C)
  · intro n
    exact (hc.measurable.mul ((halfSliceIntegral_measurable F hF r).comp
      (continuous_id.div_const _).measurable)).aestronglyMeasurable
  · exact (hc.abs.continuousOn.integrableOn_compact isCompact_Icc).mul_const _
  · intro n
    filter_upwards with t
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)
  · filter_upwards with t
    have hi:=tendsto_inv_atTop_zero.comp halfCutScale_tendsto
    have ht:Tendsto (fun n=>t/halfCutScale n) atTop (𝓝 0):=by
      simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hi
    exact tendsto_const_nhds.mul ((halfSliceIntegral_continuousAt_zero F hF r).tendsto.comp ht)

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
