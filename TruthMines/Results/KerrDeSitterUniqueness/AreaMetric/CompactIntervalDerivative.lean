module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Tactic

/-! # Differentiation on a compact parameter strip

For differentiating the actual area energy of endpoint variations,
joint continuity of the integrand and its parameter derivative on a
closed time interval yields a single integrable estimate locally
in the endpoint parameter. The existing dominated differentiation
theorem is then applied, with no pointwise-to-integral interchange
assumed. -/
@[expose] public noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology Interval
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

theorem compactInterval_fderiv {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {U:Set X} (hU:IsOpen U) {x:X} (hx:x∈U) {a b:ℝ} (hab:a≤b)
    {F:X→ℝ→Y} {D:X→ℝ→X→L[ℝ] Y}
    (cf:ContinuousOn (fun q:X×ℝ=>F q.1 q.2) (U ×ˢ Icc a b))
    (cd:ContinuousOn (fun q:X×ℝ=>D q.1 q.2) (U ×ˢ Icc a b))
    (hd:∀y∈U, ∀t∈Icc a b, HasFDerivAt (fun z=>F z t) (D y t) y) :
    HasFDerivAt (fun z=>∫ t in a..b,F z t) (∫ t in a..b,D x t) x := by
  obtain ⟨r,hr,hB⟩:=Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  let S:=closedBall x (r/2)
  have SU:S⊆U := fun y hy=>hB (lt_of_le_of_lt hy (half_lt_self hr))
  have cx (y:X) (hy:y∈U) : ContinuousOn (F y) (Icc a b) :=
    cf.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht=>⟨hy,ht⟩)
  have dx (y:X) (hy:y∈U) : ContinuousOn (D y) (Icc a b) :=
    cd.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht=>⟨hy,ht⟩)
  have K:IsCompact (S ×ˢ Icc a b) := (isCompact_closedBall _ _).prod isCompact_Icc
  have Kn:(S ×ˢ Icc a b).Nonempty := ⟨(x,a),mem_closedBall_self (by positivity),le_rfl,hab⟩
  obtain ⟨z,hz,hmax⟩:=K.exists_isMaxOn Kn (cd.norm.mono (Set.prod_mono SU Subset.rfl))
  let C:=‖D z.1 z.2‖
  have intF(y:X)(hy:y∈U) : IntervalIntegrable (F y) volume a b :=
    (cx y hy).intervalIntegrable_of_Icc hab
  have intD(y:X)(hy:y∈U) : IntervalIntegrable (D y) volume a b :=
    (dx y hy).intervalIntegrable_of_Icc hab
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (μ:=volume)
    (s:=S) (bound:=fun _=>C) (closedBall_mem_nhds _ (by positivity)) ?_ (intF x hx)
    (intD x hx).aestronglyMeasurable_restrict_uIoc ?_ intervalIntegrable_const ?_
  · filter_upwards [hU.mem_nhds hx] with y hy
    exact (intF y hy).aestronglyMeasurable_restrict_uIoc
  · refine ae_of_all _ fun t ht y hy=>?_
    exact hmax (show (y,t)∈S ×ˢ Icc a b from ⟨hy,Ioc_subset_Icc_self (uIoc_of_le hab ▸ ht)⟩)
  · exact ae_of_all _ fun t ht y hy=>hd y (SU hy) t (Ioc_subset_Icc_self (uIoc_of_le hab ▸ ht))

theorem compactInterval_second_fderiv {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {U:Set X} (hU:IsOpen U) {x:X} (hx:x∈U) {a b:ℝ} (hab:a≤b)
    {F:X→ℝ→Y} {D:X→ℝ→X→L[ℝ] Y} {H:X→ℝ→X→L[ℝ] X→L[ℝ] Y}
    (cf:ContinuousOn (fun q:X×ℝ=>F q.1 q.2) (U ×ˢ Icc a b))
    (cd:ContinuousOn (fun q:X×ℝ=>D q.1 q.2) (U ×ˢ Icc a b))
    (ch:ContinuousOn (fun q:X×ℝ=>H q.1 q.2) (U ×ˢ Icc a b))
    (hd:∀y∈U, ∀t∈Icc a b, HasFDerivAt (fun z=>F z t) (D y t) y)
    (hh:∀y∈U, ∀t∈Icc a b, HasFDerivAt (fun z=>D z t) (H y t) y) :
    HasFDerivAt (fderiv ℝ (fun z=>∫ t in a..b,F z t)) (∫ t in a..b,H x t) x := by
  have ed:fderiv ℝ (fun z=>∫ t in a..b,F z t)=ᶠ[𝓝 x] fun z=>∫ t in a..b,D z t := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (compactInterval_fderiv hU hy hab cf cd hd).fderiv
  exact (compactInterval_fderiv hU hx hab cd ch hh).congr_of_eventuallyEq ed

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
