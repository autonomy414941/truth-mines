module

public import TruthMines.Results.Quantization.Tail

/-!
# Quantiles for the measure with density f(s)/s

Its mass at zero is infinite, while every positive upper tail is finite.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.Results.Quantization

structure Axis (f : ℝ → ℝ) : Prop where
  diff : Differentiable ℝ f
  pos : ∀ s, 0 < f s
  integrable : IntegrableOn f (Ioi 0)
  decay : Tendsto f atTop (𝓝 0)

structure Quantile (f x : ℝ → ℝ) : Prop where
  pos : ∀ t > 0, 0 < x t
  deriv : ∀ t > 0, HasDerivAt x (-x t / f (x t)) t
  high : Tendsto x (𝓝[>] 0) atTop
  low : Tendsto x atTop (𝓝 0)

namespace Axis

variable {f : ℝ → ℝ}

private theorem integrable_div (hf : Axis f) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun u => f u / u) (Ioi s) := by
  have hh : IntegrableOn f (Ioi s) := hf.integrable.mono_set (Ioi_subset_Ioi hs.le)
  refine (Integrable.div_const hh s).mono'
    (hf.diff.continuous.measurable.div measurable_id |>.aestronglyMeasurable) ?_
  apply ae_restrict_of_forall_mem measurableSet_Ioi
  intro u hu
  have hu' := hs.trans (mem_Ioi.mp hu)
  rw [Real.norm_eq_abs, abs_of_pos (div_pos (hf.pos u) hu')]
  exact div_le_div_of_nonneg_left (hf.pos u).le hs (mem_Ioi.mp hu).le

private theorem large_tail (hf : Axis f) {t : ℝ} (ht : 0 < t) :
    ∃ a > 0, t ≤ tail (fun u => f u / u) a := by
  let c := f 0 / 2
  have hc : 0 < c := half_pos (hf.pos _)
  have he := hf.diff.continuous.continuousAt (lt_mem_nhds (show c < f 0 from half_lt_self (hf.pos _)))
  obtain ⟨l, r, ⟨hl, hr⟩, h⟩ := mem_nhds_iff_exists_Ioo_subset.mp he
  let b := r/2
  have hb : 0 < b := half_pos hr
  let a := b / exp (t/c)
  have ha : 0 < a := div_pos hb (exp_pos _)
  have hab : a < b := div_lt_self hb (Real.one_lt_exp_iff.mpr (div_pos ht hc))
  have hg : IntervalIntegrable (fun x : ℝ => c * (1/x)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab.le]
    exact continuousOn_const.mul (continuousOn_const.div continuousOn_id
      fun x hx => (ha.trans_le hx.1).ne')
  have hk := hf.integrable_div ha
  have hm := intervalIntegral.integral_mono_on hab.le hg
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr
      (hk.mono_set Ioc_subset_Ioi_self)) (fun x hx => by
        have hx' : c < f x := h (show x ∈ Ioo l r from
          ⟨hl.trans (ha.trans_le hx.1), hx.2.trans_lt (half_lt_self hr)⟩)
        rw [← mul_div_assoc, mul_one]
        exact div_le_div_of_nonneg_right hx'.le (ha.trans_le hx.1).le)
  rw [intervalIntegral.integral_const_mul, integral_one_div_of_pos ha hb,
    show b / a = exp (t/c) by unfold a; field_simp, Real.log_exp,
    mul_div_cancel₀ _ hc.ne', ← intervalIntegral.integral_Ioi_sub_Ioi hk hab.le] at hm
  refine ⟨a, ha, hm.trans (sub_le_self _ ?_)⟩
  exact setIntegral_nonneg measurableSet_Ioi fun x hx =>
    (div_pos (hf.pos _) (hb.trans hx)).le

theorem quantile (hf : Axis f) : ∃ x, Quantile f x := by
  let g := fun u => f u / u
  have hd (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) : HasDerivAt (tail g) (-g s) s :=
    tail_deriv (half_lt_self hs) (hf.integrable_div (half_pos hs))
      (hf.diff.continuous.measurable.div measurable_id)
      ((hf.diff s).continuousAt.div continuousAt_id (ne_of_gt hs))
  have hn (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) : -g s < 0 :=
    neg_lt_zero.mpr (div_pos (hf.pos s) hs)
  have hc : ContinuousOn (tail g) (Ioi 0) := fun s hs =>
    (hd s hs).continuousAt.continuousWithinAt
  have hm := strictAntiOn_of_deriv_neg (convex_Ioi 0) hc (fun s hs => by
    rw [(hd s (interior_subset hs)).deriv]
    exact hn s (interior_subset hs))
  have hs : SurjOn (tail g) (Ioi 0) (Ioi 0) := by
    intro t ht
    obtain ⟨a, ha, ha'⟩ := hf.large_tail ht
    obtain ⟨b, hb, hb'⟩ := ((eventually_gt_atTop 0).and
      ((tail_zero g).eventually (gt_mem_nhds ht))).exists
    exact isPreconnected_Ioi.intermediate_value hb ha hc ⟨hb'.le, ha'⟩
  obtain ⟨x, hx⟩ := inverse_deriv isOpen_Ioi isOpen_Ioi (convex_Ioi 0) hd hn hs
  refine ⟨x, fun t ht => (hx t ht).1, fun t ht => ?_, tendsto_atTop.mpr ?_,
    tendsto_order.mpr ⟨?_, ?_⟩⟩
  · simpa only [g, inv_neg, inv_div, neg_div] using (hx t ht).2.2
  · intro b
    let d := max 1 b
    have hdp : 0 < d := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hdt : 0 < tail g d := tail_pos (hf.integrable_div hdp) (fun u hu =>
      div_pos (hf.pos _) (hdp.trans hu))
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds hdt)] with t ht ht'
    exact (le_max_right 1 b).trans ((hm.lt_iff_gt (hx t ht).1 hdp).mp
      ((hx t ht).2.1.trans_lt ht')).le
  · intro b hb
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact hb.trans (hx t ht).1
  · intro b hb
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_gt_atTop (tail g b)] with t ht ht'
    exact (hm.lt_iff_gt hb (hx t ht).1).mp (ht'.trans_eq (hx t ht).2.1.symm)

end Axis

end TruthMines.Results.Quantization
