module

public import TruthMines.Results.Quantization.Tail

/-!
# Prékopa–Leindler for positive continuous densities on the line

Use upper-tail quantiles of two probability densities, with a derivative
comparison that also preserves strict inequality.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.Results.Quantization

private theorem jacobian {P : Prop} {a b F G x y z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (hF : 0 < F) (hG : 0 < G) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (h : Bound P (a * log x + b * log y) (log z)) :
    Bound P (exp (a * log F + b * log G)) (z * (a * (F/x) + b * (G/y))) := by
  have hc := convexOn_exp.2 (mem_univ (log (F/x))) (mem_univ (log (G/y))) ha hb hab
  simp only [smul_eq_mul, exp_log (div_pos hF hx), exp_log (div_pos hG hy)] at hc
  rw [log_div hF.ne' hx.ne', log_div hG.ne' hy.ne'] at hc
  refine Bound.trans_le ?_ (mul_le_mul_of_nonneg_left hc hz.le)
  conv_rhs => lhs; rw [← exp_log hz]
  rw [← exp_add]
  exact ⟨exp_le_exp.mpr (by linarith [h.le]), fun p => exp_lt_exp.mpr (by linarith [h.lt p])⟩

private theorem unit_comparison {P : Prop} {F : ℝ → ℝ} {M k : ℝ}
    (h0 : ∀ t, 0 ≤ F t) (h1 : ∀ t, F t ≤ M)
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ d, HasDerivAt (fun t => F t - k*t) d t ∧ Bound P 0 d) :
    Bound P k M := by
  have hlo (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : 0 ≤ F t - k*t := by
    have hu : Tendsto (fun u : ℝ => -(k*u)) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := k)).mul
        (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds)).neg
    apply le_of_tendsto hu
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds ht.1)] with u hu' hl
    have h := (bound_of_deriv (convex_Ioo 0 1) hd ⟨hu', hl.trans ht.2⟩ ht hl).le
    linarith [h0 u]
  have hhi (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : F t - k*t ≤ M - k := by
    have hu : Tendsto (fun u : ℝ => M - k*u) (𝓝[<] 1) (𝓝 (M-k)) := by
      simpa using tendsto_const_nhds (x := M) |>.sub ((tendsto_const_nhds (x := k)).mul
        (show Tendsto id (𝓝[<] (1:ℝ)) (𝓝 1) from tendsto_id.mono_left nhdsWithin_le_nhds))
    apply ge_of_tendsto hu
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (lt_mem_nhds ht.2)] with u hu' hl
    have h := (bound_of_deriv (convex_Ioo 0 1) hd ht ⟨ht.1.trans hl, hu'⟩ hl).le
    linarith [h1 u]
  have ht : (1/3 : ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have hu : (2/3 : ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have H := ((bound_of_deriv (convex_Ioo 0 1) hd ht hu (by norm_num)).le_trans
    (hlo _ ht)).trans_le (hhi _ hu)
  exact ⟨by linarith [H.le], fun p => by linarith [H.lt p]⟩

theorem line_marginal {P : Prop} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) {f g h : ℝ → ℝ}
    (fc : Continuous f) (gc : Continuous g) (hc : Continuous h)
    (fi : Integrable f) (gi : Integrable g) (hi : Integrable h)
    (fp : ∀ x, 0 < f x) (gp : ∀ y, 0 < g y) (hp : ∀ z, 0 < h z)
    (hl : ∀ x y, Bound P (a * log (f x) + b * log (g y)) (log (h (a*x + b*y)))) :
    Bound P (a * log (∫ x, f x) + b * log (∫ y, g y)) (log (∫ z, h z)) := by
  let F := ∫ x, f x
  let G := ∫ y, g y
  let H := ∫ z, h z
  have hF : 0 < F := integral_pos_of_integrable_nonneg_nonzero fc fi
    (fun z => (fp z).le) (fp 0).ne'
  have hG : 0 < G := integral_pos_of_integrable_nonneg_nonzero gc gi
    (fun z => (gp z).le) (gp 0).ne'
  have hH : 0 < H := integral_pos_of_integrable_nonneg_nonzero hc hi
    (fun z => (hp z).le) (hp 0).ne'
  obtain ⟨x, hx⟩ := line_transport fc fi fp
  obtain ⟨y, hy⟩ := line_transport gc gi gp
  let z := fun t => a*x t + b*y t
  let k := exp (a * log F + b * log G)
  have he : Bound P k H := by
    apply unit_comparison (F := fun t => tail h (z t))
      (fun t => (tail_pos hi.integrableOn (fun s _ => hp s)).le)
      (fun _ => setIntegral_le_integral hi (ae_of_all _ fun s => (hp s).le))
    intro t ht
    have hz := ((hx t ht).const_mul a).fun_add ((hy t ht).const_mul b)
    have hd := ((tail_deriv_all hi hc (z t)).comp t hz).fun_sub ((hasDerivAt_id' t).const_mul k)
    refine ⟨_, hd, ?_⟩
    have hJ : Bound P k (h (z t) * (a * (F/f (x t)) + b * (G/g (y t)))) :=
      jacobian ha hb hab hF hG (fp _) (gp _) (hp _) (hl _ _)
    change Bound P 0 (-h (z t) * (a * (-F / f (x t)) + b * (-G / g (y t))) - k*1)
    rw [neg_div, neg_div, mul_neg, mul_neg, ← neg_add, neg_mul_neg, mul_one]
    exact ⟨sub_nonneg.mpr hJ.le, fun p => sub_pos.mpr (hJ.lt p)⟩
  exact ⟨exp_le_exp.mp (he.le.trans_eq (exp_log hH).symm),
    fun p => exp_lt_exp.mp ((he.lt p).trans_eq (exp_log hH).symm)⟩

end TruthMines.Results.Quantization
