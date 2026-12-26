module

public import TruthMines.Results.IntegerAdder.Combination

/-!
# An explicit gap for every alphabet and a ternary evaluation
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.IntegerAdder

open Finset Function Real
open scoped Classical

open TruthMines.Core.InformationTheory

private theorem tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    y * (log x - log y) ≤ x - y := by
  have hh := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hx hy)) hy.le
  rwa [log_div hx.ne' hy.ne',mul_sub _ (x / y),mul_div_cancel₀ _ hy.ne',mul_one] at hh

private theorem sqrt_bounds : 1.41421 ≤ √2 ∧ √2 ≤ 1.41421357 := by
  constructor
  · rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  · rw [Real.sqrt_le_iff]
    norm_num

theorem gap (m : ℕ) :
    bound m / log 2 ≤ log (volume m) / log 2 - 0.00221 / ((m : ℝ) + √2) := by
  have hu : 0 < costU m := plainCost_pos _ base_pos base_pos
  have ht : 0 < costT m := plainCost_pos _ outer_pos middle_pos
  have hy := volume_pos m
  have hm := tangent (markedCost_pos m) hy
  have h₁ := tangent ht hy
  have h₂ := tangent hu hy
  have hl : 0 < log 2 := log_pos (by norm_num)
  rw [le_sub_iff_add_le]
  apply (mul_le_mul_iff_right₀ hl).mp
  rw [mul_add,mul_div_cancel₀ _ hl.ne',mul_div_cancel₀ _ hl.ne',mul_div_assoc']
  apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < (m : ℝ) + √2 by positivity)).mp
  rw [mul_add,mul_div_cancel₀ _ (by positivity)]
  unfold bound markedCost bump costT costU plainCost outerScale middleScale baseScale
  unfold costT plainCost outerScale middleScale at h₁
  unfold costU plainCost baseScale at h₂
  unfold markedCost bump at hm
  unfold volume at h₁ h₂ hm ⊢
  linarith only [hm,h₁,h₂,sqrt_bounds.1,log_two_lt_d9]

theorem ternary_eval : bound 1 / log 2 ≤ 2.27024 := by
  have h₁ := Grid.log_upper (n := 493449316) (d := 100000000) (x := 1596249970)
    (by decide +kernel)
  have h₂ := Grid.log_upper (n := 491709975) (d := 100000000) (x := 1592718880)
    (by decide +kernel)
  have h₃ := Grid.log_upper (n := 469529591) (d := 100000000) (x := 1546561143)
    (by decide +kernel)
  have h₄ := (log_le_log (markedCost_pos 1) (by
    norm_num [markedCost,volume,bump]
    linarith [sqrt_bounds.2])).trans h₁
  have h₅ := (log_le_log (plainCost_pos 1 outer_pos middle_pos) (by
    norm_num [plainCost,outerScale,middleScale]
    linarith [sqrt_bounds.2])).trans h₂
  have h₆ := (log_le_log (plainCost_pos 1 base_pos base_pos) (by
    norm_num [plainCost,baseScale]
    linarith [sqrt_bounds.2])).trans h₃
  rw [div_le_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))]
  unfold bound costT costU
  norm_num [Grid.val,Grid.scale] at h₄ h₅ h₆
  linarith only [h₄,h₅,h₆,log_two_gt_d9]

end TruthMines.Results.IntegerAdder
