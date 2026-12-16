module

public import TruthMines.LargeAlphabetDeletion.Achievability
public import TruthMines.LargeAlphabetDeletion.SharpConverse

/-!
# Exact first correction to large-alphabet deletion capacity

At every fixed deletion probability strictly between zero and one,
the reciprocal-alphabet correction has coefficient
(1-d) (2^(2d/(1-d)) - 1) nats. The symmetric first-order Markov source
attains that coefficient.
-/

@[expose] public section

namespace TruthMines.LargeAlphabetDeletion

noncomputable section

open Finset Real

variable {q n : ℕ} {d : ℝ}

open Filter Topology

lemma correction_lower (hq : 2 ≤ q) (hd : 0 < d) (hd' : d < 1) (hf : fits q d) :
    (1-d)*tilt d * boundary q d - swapPrice d * ((1+tilt d)/(1-d))^2/q ≤
      q*(capacity q d - benchmark q d) := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have ht := tilt_pos hd hd'
  have hs := sub_pos.mpr hd'
  have hz : 0 < (q:ℝ)+tilt d := by positivity
  have h := log_le_sub_one_of_pos (div_pos hq' hz)
  rw [log_div hq'.ne' hz.ne'] at h
  have e : (q:ℝ) * (q/(q+tilt d)-1) = -(tilt d * boundary q d) := by
    unfold boundary
    field_simp
    ring
  have l := mul_le_mul_of_nonneg_left h hq'.le
  rw [e] at l
  have g : swapPrice d * ((1+tilt d)/(1-d))^2/q =
      q * (swapPrice d * peak q d ^ 2) := by
    unfold peak
    field_simp
  have u := capacity_markov hq hd hd' hf
  unfold noise phi at u
  rw [g, benchmark]
  linarith only [mul_le_mul_of_nonneg_left l hs.le, mul_le_mul_of_nonneg_left u hq'.le]

lemma correction_upper (hd : 0 < d) (hd' : d < 1) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, q*(capacity q d - benchmark q d) ≤ (1-d)*slack d ε := by
  filter_upwards [eventually_gt_atTop 0, capacity_sharp hd hd' he] with q hq h
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hz := add_pos hq' (slack_pos hd hd' he)
  have l := log_le_sub_one_of_pos (div_pos hz hq')
  rw [log_div hz.ne' hq'.ne', add_div, div_self hq'.ne', add_sub_cancel_left] at l
  have t := (le_div_iff₀ hq').mp l
  unfold noise phi at h
  rw [benchmark]
  linarith only [mul_le_mul_of_nonneg_left t (sub_nonneg.mpr hd'.le),
    mul_le_mul_of_nonneg_left h hq'.le]

lemma slack_small {b : ℝ} (hb : (1-d)*tilt d < b) :
    ∃ ε : ℝ, 0 < ε ∧ (1-d)*slack d ε < b := by
  have cont : Continuous (fun ε : ℝ => (1-d)*slack d ε) := by
    unfold slack
    exact continuous_const.mul
      ((continuous_exp.comp (continuous_const.add (continuous_const.mul continuous_id))).sub
        continuous_const)
  have lim : Tendsto (fun n : ℕ => (1-d)*slack d (1/((n:ℝ)+1)))
      atTop (𝓝 ((1-d)*tilt d)) := by
    simpa only [Function.comp_def, slack, tilt, mul_zero, add_zero] using
      (cont.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n, hn⟩ := (lim.eventually_lt_const hb).exists
  exact ⟨1/((n:ℝ)+1), by positivity, hn⟩

/-- Large-alphabet deletion capacity through the first reciprocal power of q. -/
theorem capacity_coefficient (hd : 0 < d) (hd' : d < 1) :
    Tendsto (fun q : ℕ => q*(capacity q d - benchmark q d)) atTop
      (𝓝 ((1-d)*((2:ℝ) ^ (2*d/(1-d)) - 1))) := by
  have e : (2:ℝ) ^ (2*d/(1-d)) - 1 = tilt d := by
    rw [rpow_def_of_pos (by norm_num : (0:ℝ)<2), tilt, swapPrice]
    ring_nf
  rw [e]
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have low : Tendsto (fun q : ℕ =>
        (1-d)*tilt d * boundary q d - swapPrice d * ((1+tilt d)/(1-d))^2/q)
        atTop (𝓝 ((1-d)*tilt d)) := by
      simpa only [mul_one, sub_zero] using
        ((boundary_limit d).const_mul ((1-d)*tilt d)).sub
          ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop
            (swapPrice d * ((1+tilt d)/(1-d))^2))
    filter_upwards [eventually_ge_atTop 2, eventually_fits hd hd', low.eventually_const_lt hb]
      with q hq hf hl
    exact hl.trans_le (correction_lower hq hd hd' hf)
  · intro b hb
    obtain ⟨ε, he, hu⟩ := slack_small hb
    exact (correction_upper hd hd' he).mono fun _ h => h.trans_lt hu


end

end TruthMines.LargeAlphabetDeletion
