module

public import TruthMines.Results.BlackwellPulse.Statement
import TruthMines.Results.BlackwellPulse.Lower
import TruthMines.Results.BlackwellPulse.Upper

/-!
# Exact leading behavior at the zero-error feedback corner

The reverse deficit d and the forward boundary are both in
bits per use. The forward boundary is asymptotic to
d ln(1/d) / ln ln(1/d) as d decreases to zero.
-/

noncomputable section

namespace TruthMines.Results.BlackwellPulse

open Finset Filter Real TruthMines.BMC TruthMines.BMC.Pulse
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel (ZeroErrorPair)
open scoped Classical Topology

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

public theorem scaled_limit : Claim.scaled_limit := by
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
public theorem corner_limit : Claim.corner_limit := by
  have ht := scaled_limit.comp (tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero)
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  change 0 < d at hd
  simp [Function.comp_def,one_div,log_inv,exp_log hd]

end TruthMines.Results.BlackwellPulse
