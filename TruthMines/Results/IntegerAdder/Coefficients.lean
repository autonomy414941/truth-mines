module

public import TruthMines.Results.IntegerAdder.Marks
public import TruthMines.Results.IntegerAdder.Weights
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Choice of comparison weights
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.IntegerAdder

open Finset Function Real
open scoped Classical

open TruthMines.Core.InformationTheory

def outerScale : ℝ := 102006 / 100000
def middleScale : ℝ := 1042641 / 1000000
def baseScale : ℝ := 952931 / 1000000

theorem outer_pos : 0 < outerScale := by norm_num [outerScale]
theorem middle_pos : 0 < middleScale := by norm_num [middleScale]
theorem base_pos : 0 < baseScale := by norm_num [baseScale]

private theorem outer_log : 0.01986144 ≤ log outerScale := by
  have h := Grid.log_lower (n := 102006) (d := 100000) (x := 19861440) (by decide +kernel)
  norm_num [Grid.val,Grid.scale,outerScale] at *
  exact h

private theorem middle_log : 0.04175691 ≤ log middleScale := by
  have h := Grid.log_lower (n := 1042641) (d := 1000000) (x := 41756910) (by decide +kernel)
  norm_num [Grid.val,Grid.scale,middleScale] at *
  exact h

private theorem base_log : -0.04821279 ≤ log baseScale := by
  have h := Grid.log_upper (n := 1000000) (d := 952931) (x := 48212790) (by decide +kernel)
  rw [← neg_le_neg_iff,← log_inv,inv_div] at h
  norm_num [Grid.val,Grid.scale,baseScale] at *
  exact h

private theorem tilt_log : 0.07232065 ≤ t ∧ t ≤ 0.07232067 := by
  have h := Grid.log_lower (n := 43) (d := 40) (x := 72320650) (by decide +kernel)
  have f := Grid.log_upper (n := 43) (d := 40) (x := 72320670) (by decide +kernel)
  norm_num [Grid.val,Grid.scale,t,bump] at *
  exact ⟨h,f⟩

theorem base_coef : 0 ≤ r + log baseScale ∧ 0 ≤ 2*t + 3*log baseScale := by
  unfold r
  constructor <;> linarith [base_log,log_two_gt_d9,tilt_log.1]

theorem combine_gain (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hbc : b ≤ c) :
    0 ≤ k * (a-c) + (k-r) * (s*b) +
      2 * ((log outerScale - r)*a + (log middleScale + r)*c - t*b) := by
  have h₁ : 0 ≤ k + 2 * (log outerScale - r) := by
    unfold k r
    linarith [outer_log,log_two_lt_d9]
  have h₂ : 0 ≤ 2 * (log middleScale + r) - k := by
    unfold k r
    linarith [middle_log,log_two_gt_d9]
  have h₃ : 0 ≤ 2 * (log middleScale + r) - k + (k-r)*s - 2*t := by
    unfold k r s bump
    linarith [tilt_log.2,middle_log,log_two_gt_d9]
  linear_combination mul_nonneg h₁ ha + mul_nonneg h₂ (sub_nonneg.mpr hbc) + mul_nonneg h₃ hb

end TruthMines.Results.IntegerAdder
