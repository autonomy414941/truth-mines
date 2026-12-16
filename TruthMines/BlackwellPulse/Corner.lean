module

public import TruthMines.BlackwellPulse.Lower
public import TruthMines.BlackwellPulse.Upper

/-!
# Exact leading behavior at the zero-error feedback corner

The reverse deficit d and the forward boundary are both in
bits per use. The forward boundary is asymptotic to
d ln(1/d) / ln ln(1/d) as d decreases to zero.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Pulse

open Finset Filter Real
open scoped Classical
open scoped Topology

/-- Supremal forward rate in bits per use when the reverse
rate is at least 1−d, in the closure of perfectly decoded
fixed-length feedback codes. -/
def boundary (d : ℝ) :=
  sSup {a : ℝ | ZeroErrorPair (a*log 2) ((1-d)*log 2)}

private theorem upper_bits {c : ℝ} (hc : 1 < c) :
    ∀ᶠ u : ℝ in atTop, ∀ a : ℝ, ZeroErrorPair (a*log 2) ((1-exp (-u))*log 2) →
      a ≤ c * (exp (-u) * u) / log u := by
  filter_upwards [upper hc,eventually_gt_atTop (1:ℝ)] with u hu hi
  intro a ha
  have hp := zero_lt_one.trans hi
  have hh := (div_le_iff₀ (by positivity)).mp (hu _ ha)
  rw [le_div_iff₀ (log_pos hi)]
  apply (mul_le_mul_iff_left₀ lg).mp
  linarith only [hh]

theorem scaled_limit :
    Tendsto (fun u : ℝ ↦ boundary (exp (-u)) * log u / (exp (-u)*u)) atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro l hl
    obtain ⟨c,hc,hc'⟩ := exists_between (max_lt hl (show (0:ℝ) < 1 by norm_num))
    filter_upwards [lower ((le_max_right ..).trans_lt hc) hc',upper_bits (by norm_num : (1:ℝ)<2),
      eventually_gt_atTop (1:ℝ)] with u hu hv hi
    obtain ⟨a,ha,hh⟩ := hu
    have hp := zero_lt_one.trans hi
    have hb : BddAbove {b : ℝ | ZeroErrorPair (b*log 2) ((1-exp (-u))*log 2)} :=
      ⟨_,fun b hb ↦ hv b hb⟩
    have hd : a / log 2 ≤ boundary (exp (-u)) :=
      le_csSup hb (by change ZeroErrorPair _ _; rwa [div_mul_cancel₀ _ lg.ne'])
    have hr : a ≤ boundary (exp (-u))*log 2 := (div_le_iff₀ lg).mp hd
    refine lt_trans ((le_max_left ..).trans_lt hc) ?_
    rw [lt_div_iff₀ (by positivity)]
    apply (mul_lt_mul_iff_left₀ lg).mp
    linarith only [(lt_div_iff₀ (by positivity)).mp hh,
      mul_le_mul_of_nonneg_right hr (log_pos hi).le]
  · intro l hl
    obtain ⟨c,hc,hc'⟩ := exists_between hl
    filter_upwards [upper_bits hc,lower (c := 1/2) (by norm_num) (by norm_num),
      eventually_gt_atTop (1:ℝ)] with u hu hv hi
    obtain ⟨a,ha,_⟩ := hv
    have hp := zero_lt_one.trans hi
    have hn : {b : ℝ | ZeroErrorPair (b*log 2) ((1-exp (-u))*log 2)}.Nonempty :=
      ⟨a / log 2,by change ZeroErrorPair _ _; rwa [div_mul_cancel₀ _ lg.ne']⟩
    have hd : boundary (exp (-u)) ≤ c * (exp (-u) * u) / log u :=
      csSup_le hn fun b hb ↦ hu b hb
    refine lt_of_le_of_lt ?_ hc'
    rw [div_le_iff₀ (by positivity)]
    exact (le_div_iff₀ (log_pos hi)).mp hd

/-- Exact first-order asymptotic for the adaptive zero-error boundary. -/
theorem corner_limit :
    Tendsto (fun d ↦ boundary d * log (log (1/d)) / (d * log (1/d))) (𝓝[>] 0) (𝓝 1) := by
  have ht := scaled_limit.comp (tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero)
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  change 0 < d at hd
  simp [Function.comp_def,one_div,log_inv,exp_log hd]


end TruthMines.BMC.Pulse
