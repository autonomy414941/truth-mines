module

public import TruthMines.Results.WeakNullPatchEnergy.MetricTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Two-sided bounds in the target norm, without a bound on the transition -/

@[expose] public noncomputable section

open MeasureTheory Set Function Metric Filter
open scoped ContDiff Topology

namespace TruthMines.Results.WeakNullPatchEnergy

namespace Chart

attribute [local instance] formSpace formGroup

variable {g : Optical} {Y : Chart} {K : ℝ} {m : Event → Form} {p : Event}

def derivativeSize (m : Event → Form) (y : Event) := ‖fderiv ℝ m y‖

lemma derivative_pos (m : Event → Form) (y : Event) : 0 ≤ derivativeSize m y :=
  norm_nonneg _

lemma derivative_bound (m : Event → Form) (y X Z W : Event) :
    |fderiv ℝ m y X Z W| ≤ derivativeSize m y * ‖X‖ * ‖Z‖ * ‖W‖ := by
  rw [← Real.norm_eq_abs]
  exact ((fderiv ℝ m y X Z).le_opNorm W).trans
    (mul_le_mul_of_nonneg_right (((fderiv ℝ m y X).le_opNorm Z).trans
      (mul_le_mul_of_nonneg_right ((fderiv ℝ m y).le_opNorm X) (norm_nonneg _)))
        (norm_nonneg _))

lemma Representation.connection_bound (h : Representation g Y K m) (hY : Attached Y)
    (hK : 1 ≤ K) (hp : p ∈ slab) (hg : g.RegularAt p) :
    ConnectionAt g Y (2 * K * derivativeSize m (Y p)) p := by
  intro X Z
  have hK0 := zero_le_one.trans hK
  let D := derivativeSize m (Y p)
  have hD : 0 ≤ D := derivative_pos _ _
  have h1 := h.lower (Y p) (mem_image_of_mem _ (slab_capped hp))
    (transferred g Y p X Z)
  refine h1.trans ?_
  rw [show 2*K*derivativeSize m (Y p)*‖J Y p X‖*‖J Y p Z‖ =
    K*(2*D*‖J Y p X‖*‖J Y p Z‖) by unfold D; ring]
  apply mul_le_mul_of_nonneg_left _ hK0
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro V
  obtain ⟨W,rfl⟩ := hY.surjective hp V
  rw [Real.norm_eq_abs]
  have he := h.target_koszul hY hp hg X Z W
  have ha := abs_sub (fderiv ℝ m (Y p) (J Y p X) (J Y p Z) (J Y p W) +
      fderiv ℝ m (Y p) (J Y p Z) (J Y p X) (J Y p W))
      (fderiv ℝ m (Y p) (J Y p W) (J Y p X) (J Y p Z))
  rw [← he,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at ha
  have hb := ha.trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add
      (derivative_bound m (Y p) (J Y p X) (J Y p Z) (J Y p W))
      (derivative_bound m (Y p) (J Y p Z) (J Y p X) (J Y p W))))
    (derivative_bound m (Y p) (J Y p W) (J Y p X) (J Y p Z)))
  change 2 * |_| ≤ D * _ * _ * _ + D * _ * _ * _ + D * _ * _ * _ at hb
  linarith only [hb,show 0 ≤ D * ‖J Y p X‖ * ‖J Y p Z‖ * ‖J Y p W‖ by positivity]

lemma Representation.eval_bound (h : Representation g Y K m) (hY : Attached Y)
    (hp : p ∈ slab) (hu : UniformAt g Y K p) (V W : Event) :
    |m (Y p) V W| ≤ K * ‖V‖ * ‖W‖ := by
  obtain ⟨X,rfl⟩ := hY.surjective hp V
  obtain ⟨Z,rfl⟩ := hY.surjective hp W
  rw [← h.pull hp]
  exact hu.metricBound X Z

lemma Representation.derivative_le (h : Representation g Y K m) (hY : Attached Y)
    (hK : 1 ≤ K) (hp : p ∈ slab) (hg : g.RegularAt p)
    (hu : UniformAt g Y K p) {G : ℝ} (hG : 0 ≤ G) (hc : ConnectionAt g Y G p) :
    derivativeSize m (Y p) ≤ 2*K*G := by
  have hK0 := zero_le_one.trans hK
  have hh (X Z W : Event) : |m (Y p) (transferred g Y p X Z) (J Y p W)| ≤
      K*(G * ‖J Y p X‖ * ‖J Y p Z‖)*‖J Y p W‖ :=
    (h.eval_bound hY hp hu _ _).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hc X Z) hK0) (norm_nonneg _))
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro A
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro B
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro C
  obtain ⟨X,rfl⟩ := hY.surjective hp A
  obtain ⟨Z,rfl⟩ := hY.surjective hp B
  obtain ⟨W,rfl⟩ := hY.surjective hp C
  rw [Real.norm_eq_abs,h.metric_derivative hY hp hg]
  exact (abs_add_le _ _).trans ((add_le_add (hh X Z W) (hh X W Z)).trans_eq (by ring))

lemma Representation.derivative_cont (h : Representation g Y K m) (hY : Attached Y) :
    ContinuousOn (fun p => derivativeSize m (Y p)) slab := by
  intro p hp
  have hd := ((h.smooth p hp).fderiv_right (m := ∞) (by simp)).continuousAt
  exact (hd.norm.comp (hY.smooth p hp).continuousAt).continuousWithinAt

end Chart

end TruthMines.Results.WeakNullPatchEnergy
