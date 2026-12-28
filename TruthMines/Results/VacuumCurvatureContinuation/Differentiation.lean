module

public import TruthMines.Results.VacuumCurvatureContinuation.Statement
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Differentiation of compact families of line integrals -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

namespace Average

variable {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {μ : Measure Y} [IsLocallyFiniteMeasure μ]
  {S : Set Y} {f : X → Y → Z}

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] [MeasurableSpace Y]
  [BorelSpace Y] [FiniteDimensional ℝ Z] in
theorem partial_cont (h : ContDiff ℝ 1 f.uncurry) :
    Continuous (fun q : X × Y => fderiv ℝ (fun x => f x q.2) q.1) := by
  have he (q : X × Y) : fderiv ℝ (fun x => f x q.2) q.1 =
      (fderiv ℝ f.uncurry q).comp (ContinuousLinearMap.inl ℝ X Y) := by
    have hs : HasFDerivAt (fun x : X => (x,q.2)) (ContinuousLinearMap.inl ℝ X Y) q.1 :=
      (hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1)
    exact (((h.differentiable one_ne_zero) q).hasFDerivAt.comp q.1 hs).fderiv
  simp_rw [he]
  exact (contDiff_one_iff_fderiv.mp h).2.clm_comp continuous_const

theorem derivative (hS : IsCompact S) (h : ContDiff ℝ 1 f.uncurry) (p : X) :
    HasFDerivAt (fun x => ∫ y in S, f x y ∂μ)
      (∫ y in S, fderiv ℝ (fun x => f x y) p ∂μ) p := by
  have hf (x : X) : Continuous (f x) :=
    h.continuous.comp (continuous_const.prodMk continuous_id)
  have hd : Continuous (fun y => fderiv ℝ (fun x => f x y) p) :=
    (partial_cont h).comp (continuous_const.prodMk continuous_id)
  obtain ⟨M,hM⟩ := ((isCompact_closedBall p 1).prod hS).exists_bound_of_continuousOn
    (partial_cont h).continuousOn
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun _ => M)
    (F' := fun x y => fderiv ℝ (fun z => f z y) x)
    (Metric.closedBall_mem_nhds p zero_lt_one)
    (Filter.Eventually.of_forall fun x => (hf x).aestronglyMeasurable)
    ((hf p).continuousOn.integrableOn_compact hS) hd.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hS.measurableSet] with y hy x hx
    exact hM (x,y) ⟨hx,hy⟩
  · exact continuousOn_const.integrableOn_compact hS
  · filter_upwards with y x _
    have he : Differentiable ℝ (fun z => f z y) :=
      (h.differentiable one_ne_zero).comp (differentiable_id.prodMk (differentiable_const y))
    exact (he x).hasFDerivAt

theorem smooth (hS : IsCompact S) (h : ContDiff ℝ 1 f.uncurry) :
    ContDiff ℝ 1 (fun x => ∫ y in S, f x y ∂μ) := by
  refine contDiff_one_iff_fderiv.mpr ⟨fun x => (derivative hS h x).differentiableAt,?_⟩
  have he := fun x => (derivative (μ := μ) hS h x).fderiv
  rw [funext he]
  exact continuous_parametric_integral_of_continuous
    (f := fun x y => fderiv ℝ (fun z => f z y) x) (partial_cont h) hS

theorem differentiate (hS : IsCompact S) (h : ContDiff ℝ 1 f.uncurry) (p v : X) :
    fderiv ℝ (fun x => ∫ y in S, f x y ∂μ) p v =
      ∫ y in S, fderiv ℝ (fun x => f x y) p v ∂μ := by
  rw [(derivative (μ := μ) hS h p).fderiv]
  have hd : Continuous (fun y => fderiv ℝ (fun x => f x y) p) :=
    (partial_cont h).comp (continuous_const.prodMk continuous_id)
  exact ContinuousLinearMap.integral_apply (hd.continuousOn.integrableOn_compact hS) v

end Average

end TruthMines.Results.VacuumCurvatureContinuation
