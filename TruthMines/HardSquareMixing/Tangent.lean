module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Tangent bounds for the hard-core recursion

A sum S of child log vacancy costs gives parent ratio R = a exp(-S).
An affine majorant c + t S for the children's total sensitivity can be
propagated through the recursion by a single affine function of log(1+R).
This works for all local activities a between zero and the ceiling A.
-/

@[expose] public section

namespace TruthMines.HardSquareMixing

noncomputable section

open Real Set


def ratio (a s : ℝ) := a * exp (-s)

def cost (a s : ℝ) := log (1 + ratio a s)

def occupancy (R : ℝ) := R / (1 + R)

def tangent (A r c t x : ℝ) :=
  (r + x - log (1+r)) / (1+r) * (c + t * log (A/r)) - t * (x - log (1+r))

variable {a A s r R c t : ℝ}

lemma ratio_nonneg (ha : 0 ≤ a) (s : ℝ) : 0 ≤ ratio a s := by
  unfold ratio
  positivity

lemma cost_mem (ha : 0 ≤ a) (ha' : a ≤ A) (hs : 0 ≤ s) :
    cost a s ∈ Icc 0 (log (1+A)) := by
  have hr := ratio_nonneg ha s
  refine ⟨log_nonneg (by linarith), log_le_log (by linarith) ?_⟩
  have h := mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr (neg_nonpos.mpr hs)) ha
  unfold ratio
  linarith

lemma occupancy_le (hR : 0 ≤ R) (hr : 0 < r) :
    occupancy R ≤ (r + log (1+R) - log (1+r)) / (1+r) := by
  have h := log_le_sub_one_of_pos (show 0 < (1+r)/(1+R) by positivity)
  rw [log_div (by positivity) (by positivity)] at h
  unfold occupancy
  field_simp at h ⊢
  linarith

/-- Binary relative entropy, with the two Bernoulli laws parametrized by odds. -/
lemma log_odds (hR : 0 < R) (hr : 0 < r) :
    occupancy R * (log r - log R) ≤ log (1+r) - log (1+R) := by
  have h₁ := log_le_sub_one_of_pos (show 0 < (1+R)/(1+r) by positivity)
  have h₂ := log_le_sub_one_of_pos (show 0 < (r/R)*((1+R)/(1+r)) by positivity)
  rw [log_mul (by positivity) (by positivity), log_div hr.ne' hR.ne',
    log_div (by positivity) (by positivity)] at h₂
  rw [log_div (by positivity) (by positivity)] at h₁
  have h := add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ hR.le)
  unfold occupancy
  field_simp at h ⊢
  by_contra! hbad
  linarith only [h, mul_lt_mul_of_pos_left hbad (show 0 < 1+r by positivity)]

lemma cost_tilt (ha : 0 ≤ a) (ha' : a ≤ A) (hr : 0 < r) (s : ℝ) :
    occupancy (ratio a s) * (s - log (A/r)) ≤ log (1+r) - cost a s := by
  rcases ha.eq_or_lt with h|h
  · subst a
    simpa [ratio, cost, occupancy] using log_nonneg (show 1 ≤ 1+r by linarith)
  have hR : 0 < ratio a s := by unfold ratio; positivity
  apply le_trans _ (log_odds hR hr)
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hR.le (by linarith))
  rw [log_div (h.trans_le ha').ne' hr.ne', ratio, log_mul h.ne' (exp_pos _).ne', log_exp]
  linarith only [log_le_log h ha']

/-- The ceiling applies to all activities, including a missing site (a = 0). -/
theorem tangent_bound (ha : 0 ≤ a) (ha' : a ≤ A) (hr : 0 < r) (hr' : r ≤ A)
    (hc : 0 ≤ c) (ht : 0 ≤ t) (s : ℝ) :
    occupancy (ratio a s) * (c + t * s) ≤ tangent A r c t (cost a s) := by
  have h := occupancy_le (ratio_nonneg ha s) hr
  have hl := log_nonneg ((one_le_div hr).mpr hr')
  have e := mul_le_mul_of_nonneg_right h (add_nonneg hc (mul_nonneg ht hl))
  have g := mul_le_mul_of_nonneg_left (cost_tilt ha ha' hr s) ht
  unfold tangent cost at *
  linarith only [e, g]

end

end TruthMines.HardSquareMixing
