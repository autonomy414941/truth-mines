module

public import TruthMines.Results.Quantization.Gap

/-!
# The singular two-axis inequality

Along two matched upper tails, the derivative of a boundary expression
has the sign of a tangent inequality for log densities. This replaces a
critical Borell–Brascamp–Lieb limit and retains strictness. The projective
comparison is motivated by Jin, Li, Tan and Wang, arXiv:2612.06442, §3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.Results.Quantization

structure Tangent (P : Prop) (f g d : ℝ → ℝ) : Prop where
  axis : Axis f
  cont : Continuous d
  integ : IntegrableOn d (Ioi 0)
  slope : ∀ s > 0, ∀ t > 0, Bound P (log (g t) - log (f s))
    (((t-s) * deriv f s + t*d s) / f s)

private theorem comparison_sign {P : Prop} {s t a b u v : ℝ}
    (hs : 0 < s) (ht : 0 < t) (ha : 0 < a) (hb : 0 < b)
    (h : Bound P (log b - log a) (((t-s)*u + t*v)/a)) :
    Bound P 0 (-v * (-s/a) + (u * (-s/a) * (s/t-1) +
      a * ((-s/a*t - s*(-t/b)) / t^2))) := by
  have hl := log_le_sub_one_of_pos (div_pos ha hb)
  rw [log_div ha.ne' hb.ne'] at hl
  have hh := (h.le_trans (show 1-a/b ≤ log b - log a by linarith)).mul_left (div_pos hs ht)
  rw [show -v * (-s/a) + (u * (-s/a) * (s/t-1) + a * ((-s/a*t - s*(-t/b)) / t^2)) =
    s/t * (((t-s)*u+t*v)/a) - s/t*(1-a/b) by field_simp; ring]
  exact ⟨sub_nonneg.mpr hh.le, fun p => sub_pos.mpr (hh.lt p)⟩

private def balance (f d x y : ℝ → ℝ) (t : ℝ) :=
  tail d (x t) + f (x t) * (x t/y t-1)

variable {P : Prop} {f g d e x y : ℝ → ℝ}

private theorem balance_mono (h : Tangent P f g d) (hg : Axis g)
    (hx : Quantile f x) (hy : Quantile g y) {t u : ℝ} (ht : 0 < t) (hlt : t < u) :
    Bound P (balance f d x y t) (balance f d x y u) := by
  refine bound_of_deriv (F := balance f d x y) (convex_Ioi 0) ?_ ht (ht.trans hlt) hlt
  intro r hr
  have hd := (tail_deriv (hx.pos r hr) h.integ h.cont.measurable
    h.cont.continuousAt).comp r (hx.deriv r hr)
  have he := ((h.axis.diff (x r)).hasDerivAt.comp r (hx.deriv r hr)).fun_mul
    (((hx.deriv r hr).fun_div (hy.deriv r hr) (hy.pos r hr).ne').sub_const 1)
  exact ⟨_, hd.fun_add he, comparison_sign (hx.pos r hr) (hy.pos r hr)
    (h.axis.pos _) (hg.pos _) (h.slope _ (hx.pos r hr) _ (hy.pos r hr))⟩

private theorem reserve (h : Tangent P f g d) (hg : Axis g)
    (hx : Quantile f x) (hy : Quantile g y) : Bound P 0 (balance f d x y 1) := by
  have hL : Tendsto (fun t => tail d (x t) - f (x t)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def] using ((tail_zero d).comp hx.high).sub (h.axis.decay.comp hx.high)
  have ht : (0 : ℝ) < 1/2 := by norm_num
  apply (balance_mono h hg hx hy ht (by norm_num : (1:ℝ)/2 < 1)).le_trans
  apply le_of_tendsto hL
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds ht)] with t ht' hlt
  refine le_trans ?_ (balance_mono h hg hx hy ht' hlt).le
  unfold balance
  linarith [mul_pos (h.axis.pos (x t)) (div_pos (hx.pos _ ht') (hy.pos _ ht'))]

private theorem boundary_limit (h : Tangent P f g d) (hx : Quantile f x) (b : ℝ) :
    Tendsto (fun t => b + f (x t) - tail d (x t)) atTop (𝓝 (b + f 0 - tail d 0)) := by
  have hi : IntegrableOn d (Ioi (-1)) := by
    rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (-1:ℝ) ≤ 0)]
    exact ((h.cont.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self).union h.integ
  have hd := tail_deriv (by norm_num : (-1:ℝ) < 0) hi h.cont.measurable h.cont.continuousAt
  exact (tendsto_const_nhds.add (h.axis.diff.continuous.continuousAt.tendsto.comp hx.low)).sub
    (hd.continuousAt.tendsto.comp hx.low)

private theorem ratio_bound (h : Tangent P f g d) (hg : Axis g)
    (hx : Quantile f x) (hy : Quantile g y) {t : ℝ} (ht : 1 < t) :
    balance f d x y 1 + f (x t) - tail d (x t) ≤ f (x t) * (x t / y t) := by
  have hm := (balance_mono h hg hx hy one_pos ht).le
  unfold balance at *
  linarith

theorem two_axes (h : Tangent P f g d) (k : Tangent P g f e)
    (hf : 0 < f 0 - tail d 0) (hg : 0 < g 0 - tail e 0) :
    Bound P ((f 0 - tail d 0) * (g 0 - tail e 0)) (f 0 * g 0) := by
  obtain ⟨x, hx⟩ := h.axis.quantile
  obtain ⟨y, hy⟩ := k.axis.quantile
  let a := balance f d x y 1
  let b := balance g e y x 1
  have ha : Bound P 0 a := reserve h k.axis hx hy
  have hb : 0 ≤ b := (reserve k h.axis hy hx).le
  have h1 : Bound P (f 0 - tail d 0) (a + f 0 - tail d 0) :=
    ⟨by linarith [ha.le], fun p => by linarith [ha.lt p]⟩
  have h2 : g 0 - tail e 0 ≤ b + g 0 - tail e 0 := by linarith
  have h3 := hf.trans_le h1.le
  have h4 := hg.trans_le h2
  have h5 := (h1.mul_left hg).trans_le (mul_le_mul_of_nonneg_right h2 h3.le)
  rw [mul_comm (g 0 - tail e 0), mul_comm (b + g 0 - tail e 0)] at h5
  apply h5.trans_le
  have hL := boundary_limit h hx a
  have hR := boundary_limit k hy b
  apply le_of_tendsto_of_tendsto (hL.mul hR)
    ((h.axis.diff.continuous.continuousAt.tendsto.comp hx.low).mul
      (k.axis.diff.continuous.continuousAt.tendsto.comp hy.low))
  filter_upwards [eventually_gt_atTop 1, hL.eventually_const_le h3,
    hR.eventually_const_le h4] with t ht hxt hyt
  have hxt' := hx.pos t (one_pos.trans ht)
  have hyt' := hy.pos t (one_pos.trans ht)
  refine (mul_le_mul (ratio_bound h k.axis hx hy ht) (ratio_bound k h.axis hy hx ht)
    hyt (hxt.trans (ratio_bound h k.axis hx hy ht))).trans_eq ?_
  simp only [Function.comp_apply]
  field_simp

end TruthMines.Results.Quantization
