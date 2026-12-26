module

public import TruthMines.Results.WeakNullPatchEnergy.MetricBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Metric and connection energy in the correct measures -/

@[expose] public noncomputable section

open MeasureTheory Set Function Metric Filter
open scoped ContDiff Topology

namespace TruthMines.Results.WeakNullPatchEnergy

namespace Chart

attribute [local instance] formSpace formGroup

variable {g : Optical} {Y : Chart} {K : ℝ} {m : Event → Form} {p : Event}

lemma chart_integral (hY : Attached Y) (hK : 1 ≤ K)
    (hu : ∀ p ∈ slab, UniformAt g Y K p) {F : Event → ℝ}
    (hc : ContinuousOn (F ∘ Y) slab) (hn : ∀ y, 0 ≤ F y) :
    IntegrableOn F (Y '' slab) ↔ IntegrableOn (F ∘ Y) slab := by
  have : (volume : Measure Event).IsAddHaarMeasure := event_haar
  have hd : ∀ p ∈ slab, HasFDerivWithinAt Y (J Y p) slab p :=
    fun p hp => ((hY.smooth _ hp).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume measurableSet_slab
    hd (hY.injective.mono slab_capped)]
  have h0 := zero_lt_one.trans_le hK
  constructor
  · intro hi
    refine Integrable.mono' (hi.const_mul K)
      (hc.aestronglyMeasurable measurableSet_slab) ?_
    filter_upwards [ae_restrict_mem measurableSet_slab] with p hp
    have h1 := (div_le_iff₀ h0).mp (hu p hp).lower
    rw [comp_apply,Real.norm_eq_abs,abs_of_nonneg (hn _),smul_eq_mul,← mul_assoc,mul_comm K]
    exact le_mul_of_one_le_left (hn _) h1
  intro hi
  have hj : ContinuousOn (fun p => |(J Y p).det|) slab :=
    (ContinuousLinearMap.continuous_det.comp_continuousOn
      (show ContinuousOn (J Y) slab from fun _ hp =>
        (hY.J_smooth hp).continuousAt.continuousWithinAt)).abs
  refine Integrable.mono' (hi.const_mul K)
    ((hj.mul hc).aestronglyMeasurable measurableSet_slab) ?_
  filter_upwards [ae_restrict_mem measurableSet_slab] with p hp
  rw [smul_eq_mul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (abs_nonneg _) (hn _))]
  exact mul_le_mul_of_nonneg_right (hu _ hp).upper (hn _)

/-- The original-side restriction of a continuous metric of locally square
integrable first derivatives supplies the needed finite connection energy. -/
lemma finiteConnection_of_metric (hg : g.regular) (h : finiteMetric g Y 2) :
    finiteConnection g Y := by
  obtain ⟨hY,K,m,hK,hu,hm,hi⟩ := h
  have hd := hm.derivative_cont hY
  have hi' := (chart_integral hY hK hu (F := fun y => derivativeSize m y ^ 2)
    (by simp only [comp_def,sq]; exact hd.mul hd) (fun _ => sq_nonneg _)).mp hi
  refine ⟨hY,K,fun p => 2 * K * derivativeSize m (Y p),hK,hu,
    continuousOn_const.mul hd,?_,?_⟩
  · intro p hp
    have hD := derivative_pos m (Y p)
    have hk := zero_lt_one.trans_le hK
    exact ⟨by positivity,hm.connection_bound hY hK hp (hg p hp)⟩
  have hb : IntegrableOn (fun p => (2*K)^2 * derivativeSize m (Y p)^2) slab :=
    hi'.const_mul ((2*K)^2)
  exact hb.congr_fun (fun p _ => (mul_pow (2*K) (derivativeSize m (Y p)) 2).symm)
    measurableSet_slab

/-- In the reverse direction a first-power connection estimate gives first-power
metric energy. Used for the nonvacuity and concentration example. -/
lemma firstMetric_of_connection (hg : g.regular) (h : integrableConnection g Y)
    (hK : 1 ≤ K) (hu : ∀ p ∈ slab, UniformAt g Y K p) (hm : Representation g Y K m) :
    finiteMetric g Y 1 := by
  obtain ⟨hY,_,G,_,_,_,hG,hi⟩ := h
  have hd := hm.derivative_cont hY
  refine ⟨hY,K,m,hK,hu,hm,?_⟩
  simp only [pow_one]
  apply (chart_integral hY hK hu (F := derivativeSize m) hd (derivative_pos m)).mpr
  refine Integrable.mono' (hi.const_mul (2*K)) (hd.aestronglyMeasurable measurableSet_slab) ?_
  filter_upwards [ae_restrict_mem measurableSet_slab] with p hp
  rw [comp_apply,Real.norm_eq_abs,abs_of_nonneg (derivative_pos _ _)]
  exact hm.derivative_le hY hK hp (hg _ hp) (hu _ hp) (hG _ hp).1 (hG _ hp).2

end Chart

end TruthMines.Results.WeakNullPatchEnergy
