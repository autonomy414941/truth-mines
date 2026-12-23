module


public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic

@[expose] public section

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval

namespace OSWCompactWard
universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def partialSpace
    {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : ℝ×E→F) (p : ℝ×E) : E→L[ℝ]F :=
  (fderiv ℝ G p).comp (ContinuousLinearMap.inr ℝ ℝ E)

theorem partialSpace_smooth
    {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : ℝ×E→F}
    (hG : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (partialSpace G) := by
  let C := (ContinuousLinearMap.compL ℝ E (ℝ×E) F).flip (ContinuousLinearMap.inr ℝ ℝ E)
  exact C.contDiff.comp (hG.fderiv_right (by simp))

theorem partialSpace_slice
    {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : ℝ×E→F}
    (hG : Differentiable ℝ G) (s : ℝ) (x : E) :
    HasFDerivAt (fun y : E=>G (s,y)) (partialSpace G (s,x)) x := by
  have hL : HasFDerivAt (fun y : E => (s,y)) (ContinuousLinearMap.inr ℝ ℝ E) x := by
    apply ((ContinuousLinearMap.inr ℝ ℝ E).hasFDerivAt.const_add (s,0)).congr_of_eventuallyEq
    exact Eventually.of_forall fun y => by simp
  exact (hG (s,x)).hasFDerivAt.comp x hL

private theorem continuous_restricted_parameter_integral
    {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {a b : ℝ} {G : ℝ×E→F} (hG : Continuous G) :
    Continuous (fun x : E => ∫ t in Ι a b, G (t,x)) := by
  let μ := (volume : Measure ℝ).restrict (Ι a b)
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.2
    (ne_of_lt (lt_of_le_of_lt (measure_mono uIoc_subset_uIcc) isCompact_uIcc.measure_lt_top))
  rw [continuous_iff_continuousAt]
  intro x
  change Tendsto (fun y : E=>∫ t,G (t,y) ∂μ) (𝓝 x) (𝓝 (∫ t,G (t,x) ∂μ))
  let s := Metric.ball x 1
  have hS : s∈𝓝 x := Metric.ball_mem_nhds _ zero_lt_one
  obtain ⟨M,hM⟩ := (isCompact_uIcc.prod (isCompact_closedBall x (1:ℝ))).exists_bound_of_continuousOn hG.continuousOn
  apply tendsto_integral_filter_of_dominated_convergence (fun _=>M)
  · exact Eventually.of_forall (fun y => (hG.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
  · refine Filter.Eventually.mono (show ∀ᶠ y in 𝓝 x,y∈s from hS) (fun y hy=>?_)
    filter_upwards [(self_mem_ae_restrict (measurableSet_uIoc) : ∀ᵐ t∂μ,t∈Ι a b)] with t ht
    exact hM (t,y) ⟨uIoc_subset_uIcc ht,Metric.ball_subset_closedBall hy⟩
  · exact integrable_const M
  · exact Eventually.of_forall fun t => (hG.comp (continuous_const.prodMk continuous_id)).tendsto x

private theorem hasFDerivAt_restricted_parameter_integral
    {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {a b : ℝ} {G : ℝ×E→F} (hG : ContDiff ℝ ∞ G) (x : E) :
    HasFDerivAt (fun y : E=>∫ t in Ι a b,G (t,y))
      (∫ t in Ι a b,partialSpace G (t,x)) x := by
  let μ := (volume : Measure ℝ).restrict (Ι a b)
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.2
    (ne_of_lt (lt_of_le_of_lt (measure_mono uIoc_subset_uIcc) isCompact_uIcc.measure_lt_top))
  change HasFDerivAt (fun y : E=>∫ t,G (t,y) ∂μ) (∫ t,partialSpace G (t,x) ∂μ) x
  let s := Metric.ball x 1
  have hS : s∈𝓝 x := Metric.ball_mem_nhds _ zero_lt_one
  obtain ⟨M,hM⟩ := (isCompact_uIcc.prod (isCompact_closedBall x (1:ℝ))).exists_bound_of_continuousOn
    (partialSpace_smooth hG).continuous.continuousOn
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (s:=s) (bound:=fun _=>M) hS
  · exact Eventually.of_forall (fun y => (hG.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
  · exact ((hG.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_compact
      isCompact_uIcc).mono_set uIoc_subset_uIcc
  · exact (((partialSpace_smooth hG).continuous.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
  · filter_upwards [(self_mem_ae_restrict (measurableSet_uIoc) : ∀ᵐ t∂μ,t∈Ι a b)] with t ht y hy
    exact hM (t,y) ⟨uIoc_subset_uIcc ht,Metric.ball_subset_closedBall hy⟩
  · exact integrable_const M
  · exact Eventually.of_forall (fun t y _ => partialSpace_slice (hG.differentiable (by simp)) t y)

private theorem contDiff_nat_restricted_parameter_integral {a b : ℝ} (n : ℕ) :
    ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (G : ℝ×E→F), ContDiff ℝ ∞ G → ContDiff ℝ n (fun x : E =>∫ t in Ι a b,G (t,x)) := by
  induction n with
  | zero =>
    intro F _ _ _ G hG
    exact contDiff_zero.2 (continuous_restricted_parameter_integral hG.continuous)
  | succ n ih =>
    intro F _ _ _ G hG
    let A (x : E) := ∫ t in Ι a b,G (t,x)
    have hA (x : E) : HasFDerivAt A (∫ t in Ι a b,partialSpace G (t,x)) x :=
      hasFDerivAt_restricted_parameter_integral hG x
    have eA : fderiv ℝ A = fun x=>∫ t in Ι a b,partialSpace G (t,x) :=
      funext fun x=>(hA x).fderiv
    have hC : ContDiff ℝ n (fderiv ℝ A) := by
      rw [eA]
      exact ih (partialSpace G) (partialSpace_smooth hG)
    exact contDiff_succ_iff_fderiv.2 ⟨fun x=>(hA x).differentiableAt,by simp,hC⟩

theorem hasFDerivAt_compact_parameter_interval
    {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {a b : ℝ} {G : ℝ×E→F} (hG : ContDiff ℝ ∞ G) (x : E) :
    HasFDerivAt (fun y : E=>∫ t in a..b,G (t,y))
      (∫ t in a..b,partialSpace G (t,x)) x := by
  have h := hasFDerivAt_restricted_parameter_integral (a:=a) (b:=b) hG x
  rcases le_total a b with hAB|hBA
  · simpa only [intervalIntegral.integral_of_le hAB,uIoc_of_le hAB] using h
  · simp only [intervalIntegral.integral_of_ge hBA]
    have hh := h.neg
    simp only [uIoc_of_ge hBA] at hh
    exact hh.congr_of_eventuallyEq (Eventually.of_forall fun y=>rfl)

/-- A smooth family on a fixed compact interval integrates to a
smooth map of its other arguments. No separate joint derivative
bounds are needed: compactness near each base point gives them. -/
theorem smooth_compact_parameter_integral
    {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {a b : ℝ} {G : ℝ×E→F} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (fun x : E => ∫ t in a..b, G (t,x)) := by
  have h : ContDiff ℝ ∞ (fun x : E =>∫ t in Ι a b,G (t,x)) := by
    exact contDiff_infty.2 (fun n=>contDiff_nat_restricted_parameter_integral n G hG)
  rcases le_total a b with hAB|hBA
  · simpa only [intervalIntegral.integral_of_le hAB,uIoc_of_le hAB] using h
  · simpa only [intervalIntegral.integral_of_ge hBA,uIoc_of_ge hBA,Pi.neg_apply] using h.neg

end OSWCompactWard
