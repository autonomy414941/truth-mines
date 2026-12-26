module

public import TruthMines.Results.WeakNullPatchEnergy.ObserverChart
public import TruthMines.Results.WeakNullPatchEnergy.Divergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A first-power attachment for the concentrating metric -/

@[expose] public noncomputable section

open MeasureTheory Set Function Metric Filter
open scoped ContDiff Topology

namespace TruthMines.Results.WeakNullPatchEnergy

namespace Concentration

open Optical

variable {p : Event}

lemma project_x (X : Event) : |X.2.1.1| ≤ ‖jac X‖ := (proj X.2.1).trans (x_le X)

lemma b_project (hp : p ∈ slab) (X : Event) :
    |B p X.2.1| ≤ 2 * ‖jac X‖ :=
  (b_major hp _).trans (mul_le_mul_of_nonneg_left (x_le X) (by norm_num))

lemma mixed (hp : p ∈ slab) (X Z : Event) :
    |wv p / 2 * (X.1 * B p Z.2.1 + Z.1 * B p X.2.1)| ≤
      2 * envelope p.1 * ‖jac X‖ * ‖jac Z‖ := by
  have h (x z : Event) : |x.1 * B p z.2.1| ≤ ‖jac x‖ * (2 * ‖jac z‖) := by
    rw [abs_mul]
    exact mul_le_mul (v_le x) (b_project hp z) (abs_nonneg _) (norm_nonneg _)
  rw [abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h' := zero_le_one.trans (envelope_le hp.1)
  exact (mul_le_mul (div_le_div_of_nonneg_right (wv_bound hp) (by norm_num))
    ((abs_add_le _ _).trans (add_le_add (h X Z) (h Z X))) (abs_nonneg _)
    (by positivity)).trans_eq (by ring)

lemma mixed' (hp : p ∈ slab) (X Z : Event) :
    |wv p / 2 * (X.1 * Z.2.1.1 + Z.1 * X.2.1.1)| ≤
      envelope p.1 * ‖jac X‖ * ‖jac Z‖ := by
  have h (x z : Event) : |x.1 * z.2.1.1| ≤ ‖jac x‖ * ‖jac z‖ := by
    rw [abs_mul]
    exact mul_le_mul (v_le x) (project_x z) (abs_nonneg _) (norm_nonneg _)
  rw [abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h' := zero_le_one.trans (envelope_le hp.1)
  exact (mul_le_mul (div_le_div_of_nonneg_right (wv_bound hp) (by norm_num))
    ((abs_add_le _ _).trans (add_le_add (h X Z) (h Z X))) (abs_nonneg _)
    (by positivity)).trans_eq (by ring)

lemma conn (hp : p ∈ slab) : Chart.ConnectionAt pulse chart (4*envelope p.1) p := by
  intro X Z
  have ha := zero_le_one.trans (envelope_le hp.1)
  have h1 : |wx p * X.2.1.1 * Z.2.1.1| ≤ envelope p.1 * ‖jac X‖ * ‖jac Z‖ := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul ((wx_small hp).trans (envelope_le hp.1))
      (project_x X) (abs_nonneg _) ha) (project_x Z) (abs_nonneg _) (by positivity)
  have h2 : |pulse.Q p X.2.1 Z.2.1| ≤ 4 * envelope p.1 * ‖jac X‖ * ‖jac Z‖ :=
    (q_major hp _ _).trans (mul_le_mul (mul_le_mul
      ((wv_bound hp).trans (by linarith : envelope p.1 ≤ 4*envelope p.1)) (x_le X)
        (norm_nonneg _) (by positivity)) (x_le Z) (norm_nonneg _) (by positivity))
  rw [q_eq] at h2
  rw [jacobian,(hasFDerivAt_const (𝕜 := ℝ) jac p).fderiv,zero_apply,zero_apply,
    sub_zero,coordinates,christ_eq]
  simp only [zero_add,sub_zero,norm_prod_le_iff,Real.norm_eq_abs]
  refine ⟨h2,⟨?_,?_⟩,h2⟩
  · apply (mixed hp X Z).trans
    gcongr
    norm_num
  have h3 := mul_le_mul (w_one hp) (mixed hp X Z) (abs_nonneg _) zero_le_one
  rw [← abs_mul, one_mul] at h3
  exact (abs_sub _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add h1 (mixed' hp X Z))) h3).trans_eq (by ring))

lemma integrable_connection : Chart.integrableConnection pulse chart := by
  refine ⟨attached,factor,fun p => 4*envelope p.1,by linarith [factor_min],
    fun _ hp => uniform hp,?_,?_,?_⟩
  · exact continuousOn_const.mul (envelope_cont.comp continuous_fst.continuousOn
      (fun p hp => hp.1))
  · intro p hp
    exact ⟨mul_nonneg (by norm_num) (zero_le_one.trans (envelope_le hp.1)),conn hp⟩
  let _ : IsFiniteMeasure (volume.restrict (tile 1)) :=
    isFiniteMeasure_restrict.mpr (tile_compact 1).measure_lt_top.ne
  have hi := (envelope_integrable.const_mul 4).comp_fst (volume.restrict (tile 1))
  rw [Measure.prod_restrict] at hi
  exact hi

end Concentration

end TruthMines.Results.WeakNullPatchEnergy

