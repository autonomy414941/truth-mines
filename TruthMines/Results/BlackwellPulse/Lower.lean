module

public import TruthMines.Results.BlackwellPulse.Scale

/-!
# Asymptotic lower estimate

At reverse deficit exp(−u) in bits, any constant below ln 2
is attainable in front of exp(−u) u / ln u in forward nats.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Pulse

open Finset Filter Real
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel (ZeroErrorPair)
open scoped Classical
theorem lower {c : ℝ} (hc : 0 < c) (hc' : c < 1) :
    ∀ᶠ u : ℝ in atTop, ∃ a : ℝ, ZeroErrorPair a ((1-exp (-u))*log 2) ∧
      c * log 2 < a * log u / (exp (-u) * u) := by
  obtain ⟨e,he,he'⟩ := exists_between hc'
  obtain ⟨v,hv,hv'⟩ := exists_between he'
  have hv₀ := hc.trans (he.trans hv)
  filter_upwards [eventually_gt_atTop (1:ℝ),time_fits hv₀ hv',
    eventually_ge_atTop (log 2/(v-e)),
    tendsto_log_atTop.eventually (eventually_gt_atTop (c*7*log 2/(e-c)))]
    with u hu ht hm hr
  have hp := zero_lt_one.trans hu
  let L : ℕ := 2^columns v u
  let t := columns v u + 1
  let r := tag u
  let : NeZero L := ⟨(by unfold L; positivity : 0 < L).ne'⟩
  let : NeZero t := ⟨(Nat.succ_pos _).ne'⟩
  let : NeZero r := ⟨(by unfold r tag; omega : 0 < r).ne'⟩
  have hd : exp (-u) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hL : 2*L ≤ 2^t := by unfold L t; rw [pow_succ,mul_comm]
  refine ⟨_,finite_point (exp_pos _) hd hL (tags_fit hv₀ hv' hu.le) ht,?_⟩
  have h₀ : e*u ≤ log L := by
    refine le_trans ?_ (position_range hv₀ hu.le).1
    linarith only [(div_le_iff₀ (sub_pos.mpr hv)).mp hm]
  have h₁ : c * log 2 * ((r:ℝ)+3) < e * log u := by
    have ht' : (r:ℝ)*log 2 ≤ log u+4*log 2 := by
      have hh := mul_le_mul_of_nonneg_right (tag_upper hu.le) lg.le
      rw [add_mul,div_mul_cancel₀ _ lg.ne'] at hh
      exact hh
    linarith only [mul_le_mul_of_nonneg_left ht' hc.le,
      (div_lt_iff₀ (sub_pos.mpr he)).mp hr]
  rw [lt_div_iff₀ (by positivity),div_mul_eq_mul_div,lt_div_iff₀ (by positivity)]
  have he' := mul_lt_mul_of_pos_right h₁ hp
  have hl := mul_le_mul_of_nonneg_right h₀ (log_pos hu).le
  linarith only [mul_lt_mul_of_pos_left (show c * log 2 * ((r:ℝ)+3) * u < log L * log u by
    linarith only [he',hl]) (exp_pos (-u))]


end TruthMines.BMC.Pulse
