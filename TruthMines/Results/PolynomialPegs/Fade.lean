module

public import TruthMines.Results.PolynomialPegs.Gentle

@[expose] public noncomputable section

namespace TruthMines.PolynomialPegs
open Set Filter Topology
open Real (exp)
variable {p q ρ R T k U μ : ℝ} {f : ℝ → ℝ}
variable {d V H ε : ℝ}

/-- Either the desired robust comparison holds, or a fixed relative drop
recurs on some bounded time scale. -/
theorem gentle_case (hp : 0 < p) (hq : 0 < q) (hs : p+q=1)
    (hr : 0 < ρ) (hr' : ρ < 1) :
    ∃ μ : ℝ, ρ < μ ∧ μ < 1 ∧ ∀ {f : ℝ → ℝ} (T : ℝ) {k : ℝ}, Slow f → 0 < k →
      (∀ H > 0, ∀ᶠ t in atTop, μ*f t ≤ f (t+H)) →
      Nonempty (Pattern f p q ρ T k μ) := by
  obtain ⟨R,hR,hR'⟩ := exists_between hr'
  have hrR := hr.trans hR
  obtain ⟨D⟩ := integer_test hp hq hs hR'
  obtain ⟨ε,he,hD⟩ := D.signs
  obtain ⟨μ,hm,⟨h1,h2⟩,hn,hfit,hj⟩ := (below_one.and (hD.and
    ((nearPower_of_quiet hp hq hs hrR hR' he).and
    ((near_one (g := fun z => z^3*R^2) (by fun_prop)
      (show ρ^2 < 1^3*R^2 by nlinarith)).and
      (near_one (g := fun z => z) continuous_id D.top))))).exists
  have hlo : R ≤ D.i := by
    refine D.long.le.trans ?_
    simpa using pow_le_pow_of_le_one D.pos.le (D.order.trans D.top).le
      (show 1 ≤ D.a+D.b by have := D.a_pos; omega)
  refine ⟨μ,hR.trans (hlo.trans_lt (D.order.trans hj)),hm.2,?_⟩
  intro f T k h hk hl
  obtain ⟨s,h₀⟩ := eventually_atTop.1 (hl (2*k) (by positivity))
  let U := max s T+k
  have hw : Quiet f p q ρ R T k μ U := by
    refine ⟨h,hp,hq,hs,by unfold U; linarith [le_max_right s T],hk,hm.1,hm.2,hfit.le,?_⟩
    intro t ht
    simpa only [show t-k + 2*k = t+k by ring] using h₀ (t-k)
      (by unfold U at ht; linarith [le_max_left s T])
  have ht := h.zero.comp (tendsto_atTop_add_const_left atTop U tendsto_id)
  obtain ⟨H,hh,hx⟩ := ((eventually_gt_atTop (2*k)).and
    (ht.eventually (gt_mem_nhds (mul_pos D.pos (h.pos U))))).exists
  have hH := hl H (by linarith)
  have cross (d : ℝ) (hd : D.i ≤ d) (hd' : d ≤ D.j) : ∃ V, Crossing f U H d V := by
    apply last_loss h (hx.le.trans (mul_le_mul_of_nonneg_right hd (h.pos _).le))
    filter_upwards [hH] with t ht'
    exact (mul_lt_mul_of_pos_right (hd'.trans_lt hj) (h.pos _)).trans_le ht'
  obtain ⟨X,hX⟩ := cross D.i le_rfl D.order.le
  obtain ⟨Y,hY⟩ := cross D.j D.order.le le_rfl
  exact D.compare_clocks hw hn he hrR h1 h2 hh hX hY

end TruthMines.PolynomialPegs
