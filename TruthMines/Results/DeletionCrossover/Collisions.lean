module

public import TruthMines.Results.DeletionCrossover.Statistics

/-!
# Uniform two-sided estimates for the expected number of repeats
-/

@[expose] public section

namespace TruthMines.Results.DeletionCrossover

noncomputable section

open TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real LargeAlphabetDeletion

variable {q k n : ℕ} {d : ℝ}

/-- Expected number of surviving copies beyond the first in a group
of k identical symbols, consecutive or otherwise. -/
def waste (d : ℝ) (k : ℕ) : ℝ := (1-d)*k - (1 - d^k)

lemma waste_step (d : ℝ) (k : ℕ) :
    waste d (k+1) = waste d k + (1-d)*(1-d^k) := by
  rw [waste, waste, pow_succ, Nat.cast_add, Nat.cast_one]
  ring

lemma waste_nonneg (hd : 0 < d) (k : ℕ) : 0 ≤ waste d k := by
  have h := one_add_mul_le_pow (show -2 ≤ d-1 by linarith) k
  rw [add_sub_cancel] at h
  unfold waste
  linarith only [h]

lemma waste_upper (hd : 0 < d) (hd' : d < 1) (k : ℕ) :
    waste d k ≤ ((1-d)*k)*((k-1)*(1-d))/2 := by
  induction k with
  | zero => simp [waste]
  | succ k ih =>
    rw [waste_step, Nat.cast_add, Nat.cast_one]
    have h := mul_nonneg (sub_nonneg.mpr hd'.le) (waste_nonneg hd k)
    unfold waste at h
    linarith only [ih, h]

lemma single_lower (hd : 0 < d) (hd' : d < 1) (k : ℕ) :
    (1+(1-d)*k)*(1-d^k) ≥ (1-d)*k := by
  have h := one_add_mul_le_pow (show -2 ≤ 1-d by linarith) k
  have h' := mul_le_mul_of_nonneg_right h (show 0 ≤ d^k by positivity)
  rw [← mul_pow] at h'
  have h'' : ((1+(1-d))*d)^k ≤ 1 :=
    pow_le_one₀ (by have := sub_pos.mpr hd'; positivity) (by nlinarith [sq_nonneg (1-d)])
  linarith only [h'.trans h'']

lemma waste_lower (hd : 0 < d) (hd' : d < 1) (k : ℕ) :
    ((1-d)*k)*((k-1)*(1-d))/2 ≤ (1+(1-d)*k)*waste d k := by
  induction k with
  | zero => simp [waste]
  | succ k ih =>
    have hp := sub_nonneg.mpr hd'.le
    have h := mul_le_mul_of_nonneg_left (single_lower hd hd' k) hp
    have h' := mul_nonneg hp (waste_nonneg hd (k+1))
    rw [waste_step] at h'
    rw [waste_step, Nat.cast_add, Nat.cast_one]
    linarith only [h, h', ih]

end

end TruthMines.Results.DeletionCrossover
