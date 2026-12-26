module

public import TruthMines.Results.BlackwellPulse.Converse
public import TruthMines.Results.BlackwellPulse.Scale

/-!
# Selecting the moment order

Put u = ln(1/d) and take an integer k just above b u / ln u
for constant b>1. The loss (16/k)^k is at most exp(−eu)
for any fixed e strictly between one and b.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Pulse

open Finset Filter Real
open scoped Classical
open scoped Topology

theorem eventually_large : ∀ᶠ k : ℕ in atTop, Large k := by
  have hh := tendsto_pow_const_mul_const_pow_of_lt_one 3
    (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)
  filter_upwards [eventually_ge_atTop (32:ℕ),
    hh.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))] with k hk he
  refine ⟨hk,?_⟩
  have hp : (0:ℝ) < k := Nat.cast_pos.mpr (by omega)
  rw [small,inv_pow,← one_div,le_div_iff₀ (by positivity)]
  linarith only [he]

private theorem loss_bound {k : ℕ} {u b e : ℝ} (hu : 1 < u)
    (hb : 1 < b) (he : 1 < e)
    (hl : log (log u)+log 16 ≤ (1-e/b)*log u) (hk : b*u ≤ k*log u) :
    loss k ≤ exp (-(e*u)) := by
  have h₀ := zero_lt_one.trans hu
  have h₁ := zero_lt_one.trans hb
  have h₂ := zero_lt_one.trans he
  have hp := log_pos hu
  have hm : u/log u ≤ k :=
    (div_le_iff₀ hp).mpr (le_trans (le_mul_of_one_le_left h₀.le hb.le) hk)
  have hn := lt_of_lt_of_le (div_pos h₀ hp) hm
  have hi := log_le_log (div_pos h₀ hp) hm
  rw [log_div h₀.ne' hp.ne'] at hi
  have hv : log 16 - log k ≤ -(e/b)*log u := by linarith
  rw [loss,small,← div_eq_mul_inv,← log_le_log_iff (by positivity) (exp_pos _),
    log_pow,log_div (by norm_num) hn.ne',log_exp]
  have hw := mul_le_mul_of_nonneg_left hk (div_pos h₂ h₁).le
  rw [← mul_assoc,div_mul_cancel₀ _ h₁.ne'] at hw
  linarith only [hw,mul_le_mul_of_nonneg_left hv hn.le]

theorem select {b c e : ℝ} (he : 1 < e) (hb : e < b) (hc : b < c) :
    ∀ᶠ u : ℝ in atTop, ∃ k : ℕ, Large k ∧ k*log u ≤ c*u ∧ loss k ≤ exp (-(e*u)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 eventually_large
  have hp := zero_lt_one.trans (he.trans hb)
  have hq : 0 < 1-e/b := sub_pos.mpr ((div_lt_one hp).mpr hb)
  filter_upwards [eventually_gt_atTop (1:ℝ),eventually_linear (c-b) 1 0 (sub_pos.mpr hc),
    eventually_linear b N 0 hp,
    tendsto_log_atTop.eventually (eventually_linear (1-e/b) 1 (log 16) hq)]
    with u hu hu' hN' hl
  have ha := zero_lt_one.trans hu
  have h₁ := log_pos hu
  let k := ⌈b*u/log u⌉₊
  have hk : b*u ≤ k*log u := (div_le_iff₀ h₁).mp (Nat.le_ceil _)
  have hm : N ≤ k := Nat.cast_le (α := ℝ) |>.mp
    ((mul_le_mul_iff_left₀ h₁).mp (by linarith only [hk,hN']))
  refine ⟨k,hN _ hm,?_,loss_bound hu (he.trans hb) he (by linarith only [hl]) hk⟩
  have hh : (k:ℝ) < b*u/log u + 1 := Nat.ceil_lt_add_one (by positivity)
  have hi := mul_lt_mul_of_pos_right hh h₁
  rw [add_mul,div_mul_cancel₀ _ h₁.ne'] at hi
  linarith only [hu',hi]


end TruthMines.BMC.Pulse
