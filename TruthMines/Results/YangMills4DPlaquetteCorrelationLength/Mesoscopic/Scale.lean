module

public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Mesoscopic.Window

/-!
# The scale of resolved axial correlations

At separation r the signal is of order r⁻⁸. Averaging over a block
with m entries costs a factor 1/√m in the error. A block with m=o(r)
can therefore resolve the signal when r¹⁵ times the squared rate tends
to zero. This includes all powers strictly below 1/360.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

open MeasureTheory Filter
open scoped Topology

/-- The separation diverges while a sublinear averaging block can
resolve correlations of order r⁻⁸. -/
structure Scale (β : ℕ → ℝ) (r : ℕ → ℕ) : Prop where
  weak : Tendsto β atTop atTop
  growing : Tendsto r atTop atTop
  small : Tendsto (fun k => (r k : ℝ) ^ 15 * rate (β k) ^ 2) atTop (𝓝 0)

variable {β : ℕ → ℝ} {r : ℕ → ℕ}

/-- The scale is stable under fixed positive integer dilations. -/
theorem Scale.mul (h : Scale β r) (m : ℕ) (hm : 0 < m) :
    Scale β (fun k => m * r k) := by
  refine ⟨h.weak, h.growing.const_mul_atTop' hm, ?_⟩
  simpa only [Nat.cast_mul, mul_pow, mul_assoc, mul_zero] using
    h.small.const_mul ((m : ℝ) ^ 15)

theorem Scale.fits (h : Scale β r) : ∀ᶠ k in atTop, 8 * r k ≤ tileScale (β k) := by
  filter_upwards [h.weak.eventually (eventually_gt_atTop (Real.exp 1)),
    h.growing.eventually (eventually_ge_atTop 1),
    h.small.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))]
    with k hb hr he
  have hb' := (Real.exp_pos 1).trans hb
  have hr' : (1 : ℝ) ≤ r k := by exact_mod_cast hr
  have hlog : 1 ≤ Real.log (β k) := by simpa using Real.log_le_log (Real.exp_pos 1) hb.le
  rw [rate, div_pow, rate_scale hb', ← mul_div_assoc, div_lt_iff₀ (by positivity)] at he
  apply Nat.le_floor
  push_cast
  calc
    _ ≤ 8 * ((r k : ℝ) ^ 15 * Real.log (β k) ^ 2) := by
      gcongr
      exact (le_self_pow₀ hr' (by decide : 15 ≠ 0)).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hlog))
    _ ≤ _ := by linarith only [he]

/-- Witnesses for the scale hypotheses include every positive power strictly below 1/360. -/
theorem Scale.power (hb : Tendsto β atTop atTop) {c : ℝ}
    (hc : 0 < c) (hc' : c < 1 / 360) :
    Scale β (fun k => ⌊β k ^ c⌋₊) := by
  refine ⟨hb, tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop hc).comp hb), ?_⟩
  have hv := ((isLittleO_log_rpow_atTop
    (show 0 < (1 : ℝ) / 48 - c * 15 / 2 by linarith)).tendsto_div_nhds_zero.comp hb).pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at hv
  refine squeeze_zero' (Eventually.of_forall fun k => by positivity) ?_ hv
  filter_upwards [hb.eventually (eventually_gt_atTop 0)] with k hk
  have he : (β k ^ (c * 15 / 2)) ^ 2 = (β k ^ c) ^ 15 := by
    rw [← Real.rpow_mul_natCast hk.le, ← Real.rpow_mul_natCast hk.le]
    congr 1
    push_cast
    ring
  change _ ≤ (Real.log (β k) / β k ^ ((1 : ℝ) / 48 - c * 15 / 2)) ^ 2
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity : 0 ≤ β k ^ c)) 15)
    (sq_nonneg (rate (β k)))).trans_eq ?_
  rw [Real.rpow_sub hk, div_div_eq_mul_div, div_pow, mul_pow, he]
  unfold rate
  ring

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic
