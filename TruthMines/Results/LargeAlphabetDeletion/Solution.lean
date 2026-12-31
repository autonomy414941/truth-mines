module

public import TruthMines.Results.LargeAlphabetDeletion.Statement
import TruthMines.Results.LargeAlphabetDeletion.Main
import TruthMines.Results.LargeAlphabetDeletion.Achievability
import TruthMines.Results.LargeAlphabetDeletion.SharpConverse

/-!
# Proofs for large-alphabet deletion capacity at fixed deletion probability
-/

noncomputable section

open TruthMines.Core.InformationTheory.DeletionChannel.Words

namespace TruthMines.Results.LargeAlphabetDeletion

open Finset Real Filter Topology

/-- Non-asymptotic upper bound on deletion capacity via the common output measure. -/
public theorem capacity_le : Claim.capacity_le := by
  intro q d hq hd hd'
  exact capacity_le_of_information hq hd hd' fun _ P => information_le (by omega) hd hd' P

/-- Two-sided bounds, with the same power of q on both sides. -/
public theorem capacity_bounds : Claim.capacity_bounds := by
  intro q d hq hd hd'
  have hq' : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have he := add_pos_of_pos_of_nonneg hq' (excess_nonneg hd hd')
  have hl := log_le_sub_one_of_pos (div_pos he hq')
  rw [log_div he.ne' hq'.ne', add_div, div_self hq'.ne'] at hl
  constructor
  · exact le_sub_iff_add_le'.mpr (capacity_ge hq hd hd')
  have hu := capacity_le hq hd hd'
  rw [noise, phi, phi] at hu
  rw [benchmark, ← excess, mul_div_assoc]
  linarith only [hu, mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hd'.le)]

/-- The gap above the benchmark has order exactly 1/q for every fixed d. -/
public theorem correction_order : Claim.correction_order := by
  intro d hd hd'
  refine ⟨bonus d, (1-d)*excess d, bonus_pos hd hd', ?_, fun _ hq => capacity_bounds hq hd hd'⟩
  have h := capacity_bounds (le_refl 2) hd hd'
  exact (div_le_div_iff_of_pos_right (by norm_num : 0 < ((2 : ℕ) : ℝ))).mp (h.1.trans h.2)

/-- The gap to the erasure bound tends to the entropy of one deletion flag. -/
public theorem capacity_limit : Claim.capacity_limit := by
  intro d hd hd'
  have h (c : ℝ) := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop c
  have lim (c : ℝ) :
      Tendsto (fun q : ℕ => -(d*log d + (1-d)*log (1-d)) - c/q)
        atTop (𝓝 (-(d*log d + (1-d)*log (1-d)))) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := -(d*log d + (1-d)*log (1-d)))).sub (h c)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (lim ((1-d)*(exp (priceOne d + priceTwo d)-1))) (lim (2*(d*(1-d))*log 2))
  · filter_upwards [eventually_ge_atTop 2] with q hq
    have hu := (capacity_bounds hq hd hd').2
    unfold benchmark at hu
    linarith only [hu]
  · filter_upwards [eventually_ge_atTop 2] with q hq
    have hl := (capacity_bounds hq hd hd').1
    unfold benchmark at hl
    linarith only [hl]

private lemma correction_lower {q : ℕ} {d : ℝ} (hq : 2 ≤ q) (hd : 0 < d) (hd' : d < 1)
    (hf : fits q d) :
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

private lemma correction_upper {d : ℝ} (hd : 0 < d) (hd' : d < 1) {ε : ℝ} (he : 0 < ε) :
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

private lemma slack_small {d b : ℝ} (hb : (1-d)*tilt d < b) :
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
public theorem capacity_coefficient : Claim.capacity_coefficient := by
  intro d hd hd'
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

end TruthMines.Results.LargeAlphabetDeletion
