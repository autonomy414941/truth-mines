module

public import TruthMines.Results.MomentSlicing.Inverse
public import TruthMines.Core.Analysis.TransportDual.UnboundedSliced

/-!
# Collapse a tail to a marked boundary point
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.MomentSlicing

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing

variable {d : ℕ} [NeZero d] {L : ℝ}

def mark (d : ℕ) [NeZero d] : Disk d :=
  ⟨e0 d,mem_closedBall.mpr (by rw [dist_zero_right,norm_e0])⟩

omit [NeZero d] in
lemma small (x : Space d) (h : ‖x‖ < L) : ‖L⁻¹ • x‖ < 1 := by
  have hp := lt_of_le_of_lt (norm_nonneg x) h
  rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_lt_iff₀ hp,mul_one]
  exact h

def clip (L : ℝ) (x : Space d) : Disk d :=
  if h : ‖x‖ < L then ⟨L⁻¹ • x,mem_closedBall.mpr (by
    rw [dist_zero_right]; exact (small x h).le)⟩ else mark d

lemma clip_inside {x : Space d} (h : ‖x‖ < L) : (clip L x).val = L⁻¹ • x := by
  rw [clip,dite_eq_left h]

lemma clip_outside {x : Space d} (h : L ≤ ‖x‖) : clip L x = mark d := dite_eq_right (not_lt.mpr h)

@[fun_prop] lemma clip_measurable (L : ℝ) : Measurable (clip (d := d) L) := by
  have hc : (fun x : Space d => (clip L x).val) =
      fun x => if ‖x‖ < L then L⁻¹ • x else (mark d).val := by
    funext x
    by_cases h : ‖x‖ < L
    · rw [ite_eq_left h,clip_inside h]
    · rw [ite_eq_right h,clip_outside (le_of_not_gt h)]
  exact Measurable.subtype_mk ((show Measurable (fun x : Space d => (clip L x).val) by
    rw [hc]
    exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
      (by fun_prop) measurable_const))

lemma clip_mark (L : ℝ) (x : Space d) : clip L x = mark d ↔ L ≤ ‖x‖ := by
  refine ⟨fun h => le_of_not_gt fun hx => ?_,clip_outside⟩
  have h' := small x hx
  rw [← clip_inside hx,h,mark,norm_e0] at h'
  exact lt_irrefl _ h'

lemma unclip {x : Space d} (h : ‖x‖ < L) : L • (clip L x).val = x := by
  have hp := lt_of_le_of_lt (norm_nonneg x) h
  rw [clip_inside h,smul_inv_smul₀ hp.ne']

def trunc (μ : Measure (Space d)) (L : ℝ) := μ.map (clip L)

instance trunc_probability (μ : Measure (Space d)) [IsProbabilityMeasure μ] (L : ℝ) :
    IsProbabilityMeasure (trunc μ L) := by unfold trunc; infer_instance

lemma trunc_integral (μ : Measure (Space d)) (L : ℝ) {f : Disk d → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂trunc μ L) = ∫ x, f (clip L x) ∂μ :=
  integral_map (clip_measurable _).aemeasurable hf.aestronglyMeasurable

omit [NeZero d]

def excess (L : ℝ) (x : Space d) : ℝ := if ‖x‖ < L then 0 else 2 * ‖x‖

@[fun_prop] lemma excess_measurable (L : ℝ) : Measurable (excess (d := d) L) :=
  Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) measurable_const (by fun_prop)

lemma excess_bound (L : ℝ) (x : Space d) : ‖excess L x‖ ≤ 2*‖x‖ := by
  unfold excess
  split
  · rw [norm_zero]; positivity
  · rw [Real.norm_of_nonneg (by positivity)]

def loss (μ : Measure (Space d)) (L : ℝ) := ∫ x, excess L x ∂μ

variable {μ : Measure (Space d)}

lemma first_excess_int (hμ : First μ) (L : ℝ) : Integrable (excess L) μ :=
  (Integrable.const_mul hμ 2).mono' (by fun_prop) (ae_of_all _ (excess_bound L))

lemma first_loss_limit (hμ : First μ) : Tendsto (loss μ) atTop (𝓝 0) := by
  have e := tendsto_integral_filter_of_dominated_convergence
    (F := excess) (f := fun _ => 0) (fun x => 2 * ‖x‖)
    (Eventually.of_forall fun L => by fun_prop)
    (Eventually.of_forall fun L => ae_of_all _ (excess_bound L))
    (Integrable.const_mul hμ 2)
    (ae_of_all _ fun x => tendsto_const_nhds.congr' ((eventually_gt_atTop ‖x‖).mono
      fun L h => (ite_eq_left h).symm))
  simpa only [integral_zero] using! e

end TruthMines.MomentSlicing
