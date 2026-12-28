module

public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Mesoscopic.Scale

/-!
# A sublinear averaging width

Set z² = r¹⁵ δ² for the one-site scale δ. Choosing m just above r z
gives m/r → 0 and (r⁸ δ/√m)² ≤ z. The two blocks fit the original
Wilson window at every sufficiently late index.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

open MeasureTheory Filter
open scoped Topology

variable {β : ℕ → ℝ} {r : ℕ → ℕ}

def spread (β : ℝ) (r : ℕ) := Real.sqrt ((r : ℝ) ^ 15 * rate β ^ 2)

def width (β : ℝ) (r : ℕ) := ⌊(r : ℝ) * spread β r⌋₊ + 1

theorem width_pos (β : ℝ) (r : ℕ) : 0 < width β r := Nat.succ_pos _

theorem Scale.spread_limit (h : Scale β r) :
    Tendsto (fun k => spread (β k) (r k)) atTop (𝓝 0) := by
  simpa only [spread, Real.sqrt_zero] using h.small.sqrt

theorem Scale.width_ratio (h : Scale β r) :
    Tendsto (fun k => (width (β k) (r k) : ℝ) / r k) atTop (𝓝 0) := by
  have hi : Tendsto (fun k => (r k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp h.growing
  have hv := h.spread_limit.add (tendsto_const_nhds (x := (1 : ℝ)) |>.div_atTop hi)
  rw [add_zero] at hv
  refine squeeze_zero' (Eventually.of_forall fun k => by positivity) ?_ hv
  filter_upwards [h.growing.eventually (eventually_gt_atTop 0)] with k hk
  have hr : (0 : ℝ) < r k := Nat.cast_pos.mpr hk
  change _ ≤ spread (β k) (r k) + 1 / (r k : ℝ)
  rw [div_le_iff₀ hr, add_mul, div_mul_cancel₀ _ hr.ne', mul_comm _ (r k : ℝ), width,
    Nat.cast_add, Nat.cast_one]
  exact add_le_add (Nat.floor_le (mul_nonneg hr.le (Real.sqrt_nonneg _))) le_rfl

theorem Scale.width_le (h : Scale β r) :
    ∀ᶠ k in atTop, 3 * width (β k) (r k) ≤ r k := by
  filter_upwards [h.growing.eventually (eventually_gt_atTop 0),
    h.width_ratio.eventually (Iic_mem_nhds (show (0 : ℝ) < 1 / 3 by norm_num))]
    with k hk hh
  have hr : (0 : ℝ) < r k := Nat.cast_pos.mpr hk
  have hw := (div_le_iff₀ hr).mp hh
  have he : (3 : ℝ) * width (β k) (r k) ≤ r k := by linarith only [hw]
  exact_mod_cast he

private theorem width_error_sq (β : ℝ) (r : ℕ) :
    ((r : ℝ) ^ 8 * (rate β / Real.sqrt (width β r))) ^ 2 ≤ spread β r := by
  have hw : (0 : ℝ) < width β r := Nat.cast_pos.mpr (width_pos β r)
  have ht : (r : ℝ) * spread β r ≤ width β r := by
    unfold width
    push_cast
    exact (Nat.lt_floor_add_one _).le
  rw [mul_pow, div_pow, Real.sq_sqrt hw.le, ← mul_div_assoc, div_le_iff₀ hw, mul_comm (spread β r)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg _))
  rw [mul_assoc, ← sq, spread, Real.sq_sqrt (by positivity)]
  exact le_of_eq (by ring)

theorem Scale.block_error (h : Scale β r) :
    Tendsto (fun k => (r k : ℝ) ^ 8 * (rate (β k) / Real.sqrt (width (β k) (r k))))
      atTop (𝓝 0) := by
  have hv := h.spread_limit.sqrt
  rw [Real.sqrt_zero] at hv
  refine squeeze_zero' ?_ ?_ hv
  · filter_upwards [h.weak.eventually (eventually_gt_atTop (Real.exp 1))] with k hk
    have hp := rate_positive hk
    positivity
  exact Eventually.of_forall fun k => le_of_sq_le_sq
    ((width_error_sq _ _).trans_eq (Real.sq_sqrt (Real.sqrt_nonneg _)).symm) (Real.sqrt_nonneg _)

theorem Scale.width_rate (h : Scale β r) :
    ∀ᶠ k in atTop, Real.sqrt (width (β k) (r k)) * rate (β k) ≤ 1 := by
  filter_upwards [h.width_le, h.block_error.eventually (Iic_mem_nhds zero_lt_one),
    h.weak.eventually (eventually_gt_atTop (Real.exp 1))] with k hm he hk
  let m := width (β k) (r k)
  have hw := width_pos (β k) (r k)
  have hr : (1 : ℝ) ≤ r k := by exact_mod_cast (show 1 ≤ r k by omega)
  have hm' : (m : ℝ) ≤ (r k : ℝ) ^ 8 :=
    (show (m : ℝ) ≤ r k from by exact_mod_cast (show m ≤ r k by unfold m; omega)).trans
      (le_self_pow₀ hr (by decide : 8 ≠ 0))
  have hs : 0 < Real.sqrt m := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hw)
  have hp := rate_positive hk
  have hmul : Real.sqrt m * rate (β k) = m * (rate (β k) / Real.sqrt m) := by
    rw [← mul_div_assoc, eq_div_iff hs.ne', mul_right_comm, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  exact hmul.trans_le ((mul_le_mul_of_nonneg_right hm' (by positivity :
    0 ≤ rate (β k) / Real.sqrt m)).trans he)

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic
