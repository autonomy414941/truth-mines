module

public import TruthMines.Results.BlackwellSharp.Balance

/-!
# Achieving the full second-order gain

For any coefficient below one in nats, choose the group parameters
first, then let the one-way deficit d tend to zero.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner.Sharp

open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel.Corner Finset Filter Real
open scoped Classical

open scoped Topology

theorem correction_zero (q β : ℝ) : correction q β 0 = β*q := by
  simp [correction,silence,factor,boost]

theorem continuous_correction (q β : ℝ) : ContinuousAt (correction q β) 0 := by
  unfold correction silence factor boost
  fun_prop (disch := norm_num)

theorem lower {c : ℝ} (hc : c < 1) :
    ∀ᶠ d : ℝ in 𝓝[>] 0,
      Rates (binEntropy d / 2 + c * d * √d) ((1-d)*log 2) 1 := by
  obtain ⟨q,β,D,hq,hb,hD,hc',h⟩ := near_full hc
  have ha : ContinuousAt (fun d ↦ correction q β (√d)) 0 :=
    (show ContinuousAt (correction q β) (√0) by rw [sqrt_zero]; exact continuous_correction _ _).comp
      (Real.continuous_sqrt.continuousAt)
  have hh : c < correction q β (√0) := by rwa [sqrt_zero,correction_zero]
  have hr : ∀ᶠ d : ℝ in 𝓝[>] 0, c < correction q β (√d) :=
    (ha.eventually (lt_mem_nhds hh)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hr,self_mem_nhdsWithin,
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num) : ∀ᶠ _ in 𝓝 _, _).filter_mono nhdsWithin_le_nhds,
    (gt_mem_nhds (one_div_pos.mpr hD) : ∀ᶠ _ in 𝓝 _, _).filter_mono nhdsWithin_le_nhds]
    with d hc'' hd hd' hsmall
  change 0 < d at hd
  change d < 1 at hd'
  change d < 1/D at hsmall
  have hs := sqrt_pos.2 hd
  have ht := achieved_square h hq hb hD hs ((sqrt_lt' zero_lt_one).mpr (by simpa using hd'))
    (by rw [sq_sqrt hd.le,mul_comm]; exact (lt_div_iff₀ hD).mp hsmall)
  rw [sq_sqrt hd.le] at ht
  apply ht.mono _ le_rfl le_rfl
  linarith [mul_lt_mul_of_pos_left hc'' (mul_pos hd hs)]

end TruthMines.BMC.Corner.Sharp
