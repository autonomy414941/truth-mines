module
public import TruthMines.Results.DistributedReadoutBarrier.BandWalk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! Comparison to a uniform line near the middle Hamming weights. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


namespace Band

open Real
variable {l r e : ℝ}

private theorem root_close (he : e ≤ 1/2) (hl : |l-1/2| ≤ e) (hr : |r-1/2| ≤ e) :
    |√(1-l)*√r - 1/2| ≤ e := by
  rw [abs_le] at hl hr ⊢
  have hlo : 0 ≤ 1/2 - e := by linarith
  have hh : 0 ≤ 1-l := by linarith
  have hr' : 0 ≤ r := by linarith
  have h1 : 1/2 - e ≤ √(1-l)*√r := by
    rw [← sq_le_sq₀ hlo (by positivity),mul_pow,sq_sqrt hh,sq_sqrt hr',sq]
    exact mul_le_mul (by linarith) (by linarith) hlo hh
  have h2 : √(1-l)*√r ≤ 1/2 + e := by
    rw [← sq_le_sq₀ (by positivity) (by linarith),mul_pow,sq_sqrt hh,sq_sqrt hr',sq]
    exact mul_le_mul (by linarith) (by linarith) hr' (by linarith)
  constructor <;> linarith

private theorem step_close (he : e ≤ 1/2) (hl : |l-1/2| ≤ e) (hr : |r-1/2| ≤ e)
    (x y : ℝ) : |step l r x y - (y-x)^2/4| ≤ e*(x^2+y^2) := by
  have hc := root_close he hl hr
  have hp := (abs_nonneg _).trans hc
  have hs : |(√(1-l)*√r-1/2)*(x*y)| ≤ e*((x^2+y^2)/2) := by
    rw [abs_mul]
    have h : |x*y| ≤ (x^2+y^2)/2 := by
      rw [abs_le]
      constructor <;> nlinarith only [sq_nonneg (x-y),sq_nonneg (x+y)]
    exact mul_le_mul hc h (abs_nonneg _) hp
  rw [abs_le] at hl hr hs
  rw [step_expand (by linarith) (by linarith),abs_le]
  have h1 := mul_le_mul_of_nonneg_right hl.1 (sq_nonneg x)
  have h2 := mul_le_mul_of_nonneg_right hl.2 (sq_nonneg x)
  have h3 := mul_le_mul_of_nonneg_right hr.1 (sq_nonneg y)
  have h4 := mul_le_mul_of_nonneg_right hr.2 (sq_nonneg y)
  constructor <;> linarith only [h1,h2,h3,h4,hs]

public theorem chain_close {u h : ℝ} {d : ℕ} (h0 : 0 ≤ e) (he : e ≤ 1/2)
    (hc : ∀ i, i ≤ d → |level u h i - 1/2| ≤ e) (x : ℕ → ℝ) :
    |chain d u h x - linear d x| ≤ 2*e*size d x := by
  rw [chain,linear,Finset.sum_div,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ i ∈ range d, e*((x i)^2+(x (i+1))^2) := by
      refine sum_le_sum fun i hi => ?_
      have ht := mem_range.mp hi
      exact step_close he (hc i ht.le) (hc (i+1) ht) _ _
    _ ≤ _ := by
      rw [← mul_sum,pair_sum]
      linarith only [mul_nonneg h0 (border_pos d x)]

end Band

end
end TruthMines.Results.DistributedReadoutBarrier
