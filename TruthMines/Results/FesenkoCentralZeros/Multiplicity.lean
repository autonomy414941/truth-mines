module

public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Meromorphic.Order

/-!
# A strip bound for central multiplicities
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.FesenkoCentralZeros

open Filter Finset
open scoped Classical Topology

open Complex Asymptotics

variable {F : ℂ → ℂ} {C : ℝ}

private theorem disk (hf : Differentiable ℂ F)
    (hb : ∃ B : ℝ, ∀ z : ℂ, -3 ≤ z.re → z.re ≤ 5 → ‖F z‖ ≤ B)
    (he : ∀ z, ‖F z‖ = ‖F (2 - z)‖)
    (hr : ∀ z : ℂ, z.re = 5 → ‖F z‖ ≤ C)
    (z : ℂ) (hz : z ∈ Metric.ball (1 : ℂ) 4) : ‖F z‖ ≤ C := by
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have hm := abs_lt.mp ((abs_re_le_norm (z - 1)).trans_lt hz)
  rw [sub_re, one_re] at hm
  refine PhragmenLindelof.vertical_strip hf.diffContOnCl ?_ ?_ hr (a := -3)
    (by linarith) (by linarith)
  · obtain ⟨B, hB⟩ := hb
    refine ⟨0, div_pos Real.pi_pos (by norm_num), 0, IsBigO.of_bound B ?_⟩
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with x hx
    change -3 < x.re ∧ x.re < 5 at hx
    simpa using hB x hx.1.le hx.2.le
  · intro x hx
    rw [he]
    apply hr
    norm_num [hx]

private theorem zero_bound (hf : AnalyticAt ℂ F 1) {m : ℕ}
    (ho : analyticOrderAt F 1 = ↑(m + 1)) :
    F 1 = 0 ∧ (fun z ↦ F z - F 1) =o[𝓝 (1 : ℂ)] fun w ↦ ‖w - 1‖ ^ m := by
  obtain ⟨g, hg, _, h⟩ := hf.analyticOrderAt_eq_natCast.mp ho
  have h0 := h.self_of_nhds
  simp at h0
  refine ⟨h0, IsLittleO.of_bound fun ε hε ↦ ?_⟩
  have hc : ContinuousAt (fun z ↦ ‖z - 1‖ * ‖g z‖) 1 :=
    (continuousAt_id.sub continuousAt_const).norm.mul hg.continuousAt.norm
  filter_upwards [h, hc.eventually (gt_mem_nhds (show ‖(1 : ℂ) - 1‖ * ‖g 1‖ < ε by
    simpa using hε))] with z hz hz'
  simp only [h0, sub_zero, hz, smul_eq_mul, norm_mul, norm_pow, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _), pow_succ, mul_assoc]
  rw [mul_comm ε]
  exact mul_le_mul_of_nonneg_left (le_of_lt hz') (by positivity)

/-- At 3 the disk centered at 1 and tangent to the right edge
costs a factor of two for every central zero, with multiplicity. -/
theorem strip_multiplicity (hf : Differentiable ℂ F)
    (hb : ∃ B : ℝ, ∀ z : ℂ, -3 ≤ z.re → z.re ≤ 5 → ‖F z‖ ≤ B)
    (he : ∀ z, ‖F z‖ = ‖F (2 - z)‖)
    (hr : ∀ z : ℂ, z.re = 5 → ‖F z‖ ≤ C) (hn : F 3 ≠ 0) :
    ∃ m : ℕ, analyticOrderAt F 1 = ↑m ∧ ‖F 3‖ * 2^m ≤ C := by
  have hfin : analyticOrderAt F 1 ≠ ⊤ := by
    intro ht
    have ha : AnalyticOnNhd ℂ F Set.univ := fun z _ ↦ hf.analyticAt z
    exact hn (ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      isPreconnected_univ (Set.mem_univ 1) (analyticOrderAt_eq_top.mp ht) (Set.mem_univ 3))
  have ho : analyticOrderAt F 1 = ↑(analyticOrderNatAt F 1) := (ENat.natCast_toNat hfin).symm
  have hd := disk hf hb he hr
  have hdist : dist (3 : ℂ) 1 = 2 := by
    rw [dist_eq_norm, show (3 : ℂ) - 1 = 2 by norm_num, norm_ofNat]
  have h3 : (3 : ℂ) ∈ Metric.ball (1 : ℂ) 4 := by rw [Metric.mem_ball, hdist]; norm_num
  refine ⟨_, ho, ?_⟩
  generalize analyticOrderNatAt F 1 = m at ho ⊢
  cases m with
  | zero => simpa using hd 3 h3
  | succ m =>
    obtain ⟨hz, hl⟩ := zero_bound (hf.analyticAt 1) ho
    have hmap : Set.MapsTo F (Metric.ball (1 : ℂ) 4) (Metric.closedBall (F 1) C) := by
      intro z h
      simpa only [Metric.mem_closedBall, hz, dist_zero_right] using hd z h
    have h := dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO hf.differentiableOn hmap hl h3
    rw [hz, dist_zero_right, hdist, show (2 : ℝ) / 4 = 2⁻¹ by norm_num, inv_pow, ← div_eq_mul_inv] at h
    exact (le_div_iff₀ (by positivity)).mp h

end TruthMines.Results.FesenkoCentralZeros
