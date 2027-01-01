module

public import TruthMines.Results.RepeatChannel.Necessary
public import TruthMines.Results.RepeatChannel.Construction

/-!
# Choosing the input window and bounding the remaining losses
-/

@[expose] public section

namespace TruthMines.Results.RepeatChannel

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real LargeAlphabetDeletion

open Filter Topology

variable {q K : ℕ} {d c : ℝ}

lemma achieved_identity (hk : K < q) (hd' : d < 1) :
    q * (benchmark q d - achieved q K d) =
      (1-d)^2 * K + (1-d+2) * K^2 / ((q:ℝ)-K) + (1-d)*2 +
        (1-d)*(q/((q:ℝ)-K))*(log q * d^K) := by
  have hp := sub_pos.mpr hd'
  have hqr : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have he : (0:ℝ) < q-K := sub_pos.mpr (by exact_mod_cast hk)
  unfold achieved baseRate
  field_simp
  ring

lemma achieved_cost (hq : 2 ≤ q) (hk : 2*K ≤ q) (hd : 0 < d) (hd' : d < 1)
    (ht : log q * d^K ≤ 1) :
    q * (benchmark q d - achieved q K d) ≤
      (1-d)^2 * K + 6 * (K:ℝ)^2 / q + 4 := by
  have hp := sub_pos.mpr hd'
  have hqr : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hkr : 2*(K:ℝ) ≤ q := by exact_mod_cast hk
  have he : (0:ℝ) < q-K := by linarith
  have hu : (q:ℝ)/(q-K) ≤ 2 := (div_le_iff₀ he).mpr (by linarith)
  have hv := mul_le_mul_of_nonneg_left ht (mul_nonneg hp.le (div_nonneg hqr.le he.le))
  have hg : (1-d+2) * (K:ℝ)^2 / ((q:ℝ)-K) ≤ 6*(K:ℝ)^2/q := by
    rw [div_le_div_iff₀ he hqr]
    have h : (1-d+2)*q ≤ 6*((q:ℝ)-K) := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (K:ℝ))]
  rw [achieved_identity (by omega) hd']
  linarith only [hv,hg,mul_le_mul_of_nonneg_left hu hp.le,hd]

def guard (d : ℝ) (q : ℕ) := ⌈depth q / (-log d)⌉₊

lemma guard_power (hd : 0 < d) (hd' : d < 1) (hq : 2 ≤ q) :
    log q * d^(guard d q) ≤ 1 := by
  have he : depth q / (-log d) ≤ (guard d q : ℝ) := Nat.le_ceil _
  have ht := (div_le_iff₀ (neg_pos.mpr (log_neg hd hd'))).mp he
  rw [← exp_depth hq, ← exp_log (pow_pos hd (guard d q)), ← exp_add, log_pow,
    exp_le_one_iff]
  linarith only [ht]

lemma guard_small (hd : 0 < d) (hd' : d < 1) {q : ℕ} (h : 1 ≤ depth q) :
    (guard d q:ℝ) ≤ depth q / (-log d) + 1 ∧
    (guard d q:ℝ) ≤ (1/(-log d)+1)*depth q := by
  have hp := neg_pos.mpr (log_neg hd hd')
  have he : (guard d q:ℝ) ≤ depth q/(-log d) + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg (by linarith) hp.le)).le
  refine ⟨he, he.trans ?_⟩
  rw [add_mul, one_mul, div_mul_eq_mul_div, one_mul]
  exact add_le_add le_rfl h

lemma guard_half (hd : 0 < d) (hd' : d < 1) :
    ∀ᶠ q : ℕ in atTop, 2 * guard d q ≤ q := by
  let c := 1/(-log d)+1
  have ht : Tendsto (fun q : ℕ => 2*c*(depth q/q)) atTop (𝓝 0) := by
    simpa using depth_small.const_mul (2*c)
  filter_upwards [depth_growth.eventually (eventually_ge_atTop 1),eventually_ge_atTop 2,
    ht.eventually (gt_mem_nhds zero_lt_one)] with q h hq he
  have hqr : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  rw [← mul_div_assoc, div_lt_iff₀ hqr, one_mul] at he
  have hu : (guard d q:ℝ) ≤ c * depth q := (guard_small hd hd' h).2
  exact_mod_cast (show 2*(guard d q:ℝ) ≤ q by linarith only [hu,he])

def remainder (d : ℝ) (q : ℕ) :=
  ((1-d)^2+4)/depth q + (6*(1/(-log d)+1)^2)*(depth q/q)

lemma remainder_small (d : ℝ) : Tendsto (remainder d) atTop (𝓝 0) := by
  unfold remainder
  simpa only [mul_zero,add_zero] using
    (depth_growth.const_div_atTop ((1-d)^2+4)).add
      (depth_small.const_mul (6*(1/(-log d)+1)^2))

theorem sufficient_loss (R : Family) (hd : 0 < d) (hd' : d < 1)
    (hc : (1-d)^2/(-log d) < c) :
    ∀ᶠ q : ℕ in atTop, scaledLoss R hd hd' q < c := by
  have ht := (remainder_small d).eventually (gt_mem_nhds (sub_pos.mpr hc))
  filter_upwards [ht,depth_growth.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 2, guard_half hd hd'] with q he h hq hk
  have hl : 0 < depth q := by linarith
  have hu := achievable R hq (by omega : guard d q < q) hd hd'
  apply lt_of_le_of_lt _ (show (1-d)^2/(-log d) + remainder d q < c by linarith only [he])
  unfold scaledLoss
  rw [div_le_iff₀ hl]
  apply (mul_le_mul_of_nonneg_left (sub_le_sub_left hu _) (Nat.cast_nonneg q)).trans
  apply (achieved_cost hq hk hd hd' (guard_power hd hd' hq)).trans
  obtain ⟨h₁,h₂⟩ := guard_small hd hd' h
  have hx := mul_le_mul_of_nonneg_left h₁ (sq_nonneg (1-d))
  have hy := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) h₂ 2) (by positivity : 0 ≤ (6:ℝ)/q)
  rw [remainder, add_mul, add_mul, div_mul_cancel₀ _ hl.ne']
  simp only [div_eq_mul_inv] at *
  linarith only [hx,hy]

end

end TruthMines.Results.RepeatChannel
