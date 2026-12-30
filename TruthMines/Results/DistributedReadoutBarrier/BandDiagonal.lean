module
public import TruthMines.Results.DistributedReadoutBarrier.BandWalk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! A lower bound valid even on sectors with missing low or high clock levels. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


namespace Band

open Real

private theorem major (a : ℝ) : a ≤ (√a)^2 := by
  rcases le_total a 0 with ha | ha
  · exact ha.trans (sq_nonneg _)
  · exact (sq_sqrt ha).ge

private theorem step_lower (l r x y : ℝ) {C : ℝ} (h : √(1-l)*√r ≤ C) :
    ((1-l)*x^2 + r*y^2) / 2 - C * (|x| * |y|) ≤ step l r x y := by
  have h1 := mul_le_mul_of_nonneg_right (major (1-l)) (sq_nonneg x)
  have h2 := mul_le_mul_of_nonneg_right (major r) (sq_nonneg y)
  have h3 := mul_le_mul_of_nonneg_left (le_abs_self (x*y))
    (by positivity : 0 ≤ √(1-l)*√r)
  have h4 := mul_le_mul_of_nonneg_right h (abs_nonneg (x*y))
  rw [abs_mul] at h3 h4
  unfold step
  linarith only [h1,h2,h3,h4]

private theorem diagonal (d : ℕ) (u h : ℝ) (x : ℕ → ℝ) :
    ∑ i ∈ range d, ((1-level u h i)*(x i)^2 + level u h (i+1)*(x (i+1))^2) =
      size d x - u * (x 0)^2 - (1-level u h d) * (x d)^2 := by
  let y i := level u h i * (x i)^2
  have h0 : y 0 = u * (x 0)^2 := by simp [y,level]
  calc
    _ = ∑ i ∈ range d, ((x i)^2 + (y (i+1) - y i)) := by
      apply sum_congr rfl
      intro i _
      dsimp [y]
      ring
    _ = _ := by
      rw [sum_add_distrib,sum_range_sub,h0,size,sum_range_succ]
      dsimp [y]
      ring

public theorem diagonal_bound {d : ℕ} {u h C : ℝ} (x : ℕ → ℝ)
    (hc : ∀ i < d, √(1-level u h i)*√(level u h (i+1)) ≤ C) :
    (size d x - u * (x 0)^2 - (1-level u h d) * (x d)^2) / 2 -
      C * (size d x - border d x / 2 - 2 * linear d (fun i => |x i|)) ≤ chain d u h x := by
  have hb := sum_le_sum (s:=range d) fun i hi =>
    step_lower _ _ (x i) (x (i+1)) (hc i (mem_range.mp hi))
  rw [sum_sub_distrib,← Finset.sum_div,← mul_sum,diagonal,
    product_sum d (fun i => |x i|)] at hb
  have h1 : size d (fun i => |x i|) = size d x := by simp [size,sq_abs]
  have h2 : border d (fun i => |x i|) = border d x := by simp [border,sq_abs]
  rw [h1,h2] at hb
  exact hb

public theorem root_product (l r : ℝ) : √(1-l)*√r ≤ (1-l+r)/2 ∨ √(1-l)*√r = 0 := by
  by_cases hl : 0 ≤ 1-l
  · by_cases hr : 0 ≤ r
    · left
      nlinarith only [sq_nonneg (√(1-l)-√r),sq_sqrt hl,sq_sqrt hr]
    · right
      rw [sqrt_eq_zero_of_nonpos (le_of_not_ge hr),mul_zero]
  · right
    rw [sqrt_eq_zero_of_nonpos (le_of_not_ge hl),zero_mul]

end Band

end
end TruthMines.Results.DistributedReadoutBarrier
