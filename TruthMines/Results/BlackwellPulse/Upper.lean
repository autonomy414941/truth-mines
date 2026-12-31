module

public import TruthMines.Results.BlackwellPulse.Order

/-!
# Asymptotic upper estimate at a prescribed reverse rate

The slope of a supporting line grows like u / ln u. The
intercept relative to the endpoint can be made exponentially
smaller than the reverse deficit exp(−u).
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Pulse

open Finset Filter Real
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel (ZeroErrorPair)
open scoped Classical
open scoped Topology

private theorem negligible {c w e : ℝ} (he : 1 < e) (hw : 0 < w) (hc : w < c) :
    ∀ᶠ u : ℝ in atTop, w * (exp (-u)*log 2 + 4*exp (-(e*u))) ≤ c*log 2*exp (-u) := by
  have ht := tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_id (α := ℝ)).const_mul_atTop (r := e-1) (sub_pos.mpr he))
  have hp := div_pos (mul_pos (sub_pos.mpr hc) lg) (mul_pos (by norm_num : (0:ℝ) < 4) hw)
  filter_upwards [ht.eventually (gt_mem_nhds hp)] with u hu
  change exp (-((e-1)*u)) < (c-w)*log 2/(4*w) at hu
  have hh := (lt_div_iff₀ (by positivity)).mp hu
  rw [show -(e*u) = -((e-1)*u)+ -u by ring,exp_add]
  linarith only [mul_lt_mul_of_pos_right hh (exp_pos (-u))]

theorem upper {c : ℝ} (hc : 1 < c) :
    ∀ᶠ u : ℝ in atTop, ∀ a : ℝ, ZeroErrorPair a ((1-exp (-u))*log 2) →
      a * log u / (exp (-u) * u) ≤ c * log 2 := by
  obtain ⟨w,hw,hw'⟩ := exists_between hc
  obtain ⟨b,hb,hb'⟩ := exists_between hw
  obtain ⟨e,he,he'⟩ := exists_between hb
  filter_upwards [select he he' hb',negligible he (zero_lt_one.trans hw) hw',
    eventually_gt_atTop (1:ℝ)] with u hu hn hi
  intro a ha
  obtain ⟨k,hk,h₁,h₂⟩ := hu
  have hp := zero_lt_one.trans hi
  have hh : a ≤ k * (exp (-u)*log 2 + 4*exp (-(e*u))) := by
    linarith only [pair_upper hk ha,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) k)]
  rw [div_le_iff₀ (by positivity)]
  have he : 0 ≤ exp (-u)*log 2 + 4*exp (-(e*u)) := by have := lg; positivity
  linarith only [mul_le_mul_of_nonneg_right hh (log_pos hi).le,
    mul_le_mul_of_nonneg_right h₁ he,mul_le_mul_of_nonneg_right hn hp.le]


end TruthMines.BMC.Pulse
