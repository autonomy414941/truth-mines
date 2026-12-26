module
public import TruthMines.Results.WilsonAdjointEdge.Angular
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The exact continuum coefficient in the difference quotient lower bound. -/

open MeasureTheory Metric Filter
open scoped ENNReal ContDiff Topology

namespace TruthMines.Results.WilsonAdjointEdge
@[expose] public section
noncomputable section

def quotient (f : X → ℝ) (c : ℝ) (z : X × X) :=
  ENNReal.ofReal ((c * (f (z.1 + c⁻¹ • z.2) - f z.1))^2)

def average (f : X → ℝ) (c : ℝ) :=
  ∫⁻ z, quotient f c z ∂volume.prod (volume.restrict (closedBall (0 : X) 1))

theorem quotient_meas {f : X → ℝ} (hf : Continuous f) (c : ℝ) :
    Measurable (quotient f c) := by unfold quotient; fun_prop

theorem quotient_limit {f : X → ℝ} (hf : Differentiable ℝ f) (z : X × X) :
    Tendsto (fun c => quotient f c z) atTop
      (𝓝 (ENNReal.ofReal (((fderiv ℝ f z.1) z.2)^2))) :=
  ENNReal.tendsto_ofReal (((hf z.1).hasFDerivAt.lim_real z.2).pow 2)

theorem average_lower {f : X → ℝ} (hf : ContDiff ℝ ∞ f) {e : X} (he : ‖e‖ = 1) :
    (∫⁻ x, ENNReal.ofReal (‖fderiv ℝ f x‖^2)) * angular e ≤
      liminf (average f) atTop := by
  let ν : Measure (X × X) := volume.prod (volume.restrict (closedBall (0 : X) 1))
  have hc := hf.continuous_fderiv (by simp)
  have hm : Measurable (fun z : X × X => ENNReal.ofReal (((fderiv ℝ f z.1) z.2)^2)) := by
    fun_prop
  have h := lintegral_liminf_le (u := atTop) (μ := ν) (quotient_meas hf.continuous)
  simp_rw [(quotient_limit (hf.differentiable (by simp)) _).liminf_eq] at h
  change (∫⁻ z : X × X, ENNReal.ofReal (((fderiv ℝ f z.1) z.2)^2)
    ∂volume.prod (volume.restrict (closedBall (0 : X) 1))) ≤ _ at h
  rw [lintegral_prod _ hm.aemeasurable] at h
  simp only [angular_functional he, lintegral_mul_const' _ _ (angular_lt_top e).ne] at h
  exact h

theorem dirichlet_le {f : X → ℝ} (hf : ContDiff ℝ ∞ f) {e : X} (he : ‖e‖ = 1)
    {Q : ℝ≥0∞} (h : ∀ c : ℝ, 0 < c → average f c ≤ Q * angular e) :
    (∫⁻ x, ENNReal.ofReal (‖fderiv ℝ f x‖^2)) ≤ Q := by
  apply (ENNReal.mul_le_mul_iff_left (angular_pos he).ne' (angular_lt_top e).ne).mp
  apply (average_lower hf he).trans
  exact liminf_le_of_frequently_le ((eventually_gt_atTop (0 : ℝ)).mono h).frequently

def jac (c : ℝ) := ENNReal.ofReal |((c⁻¹) ^ Module.finrank ℝ X)⁻¹|

theorem average_eq {f : X → ℝ} (hf : Continuous f) {c : ℝ} (hc : 0 < c) :
    average f c = ENNReal.ofReal (c^2) * (jac c * Mirror.inc c⁻¹ f) := by
  let g : X × X → ℝ≥0∞ := fun z => ENNReal.ofReal (Mirror.stepCost c⁻¹ f z.1 z.2)
  have hg : Measurable g := by
    unfold g Mirror.stepCost
    exact (Measurable.ite (measurableSet_le (measurable_fst.dist measurable_snd) measurable_const)
      (((hf.measurable.comp measurable_fst).sub
        (hf.measurable.comp measurable_snd)).pow_const 2) measurable_const).ennreal_ofReal
  unfold average Mirror.inc
  rw [lintegral_prod _ (quotient_meas hf c).aemeasurable,
    lintegral_prod _ hg.aemeasurable, ← lintegral_const_mul' _ _ (show jac c ≠ ⊤ from
      ENNReal.ofReal_ne_top), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x => ?_
  let G : X → ℝ≥0∞ := fun y => g (x,y)
  have hG : Measurable G := hg.comp (measurable_const.prodMk measurable_id)
  have ht : Measurable (fun y => G (x+y)) := hG.comp (measurable_const.add measurable_id)
  change (∫⁻ y in closedBall (0:X) 1, quotient f c (x,y)) =
    _ * (jac c * ∫⁻ y, G y)
  have hj : jac c * (∫⁻ y, G y) = ∫⁻ y : X, G (x + c⁻¹ • y) := by
    rw [← (measurePreserving_add_left volume x).lintegral_comp hG, jac, ← smul_eq_mul,
      ← lintegral_smul_measure, ← Measure.map_addHaar_smul volume (inv_ne_zero hc.ne'),
      lintegral_map ht (by fun_prop)]
  rw [hj, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_indicator measurableSet_closedBall]
  refine lintegral_congr fun y => ?_
  have hd : dist x (x + c⁻¹ • y) ≤ c⁻¹ ↔ y ∈ closedBall (0:X) 1 := by
    rw [dist_comm, dist_self_add_left, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ c⁻¹),
      mem_closedBall, dist_zero_right]
    exact ⟨fun h => (mul_le_mul_iff_right₀ (by positivity : 0 < c⁻¹)).mp (by simpa using h),
      fun h => by simpa using mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ c⁻¹)⟩
  by_cases h : y ∈ closedBall (0:X) 1
  · rw [Set.indicator_of_mem h]
    simp only [G, g, Mirror.stepCost, ite_eq_left (hd.mpr h), quotient, mul_pow,
      ENNReal.ofReal_mul (sq_nonneg _)]
    rw [sub_sq_comm]
  · rw [Set.indicator_of_notMem h]
    simp only [G, g, Mirror.stepCost, ite_eq_right (hd.not.mpr h),
      ENNReal.ofReal_zero, mul_zero]

end
end
end TruthMines.Results.WilsonAdjointEdge
