module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Bands
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! Identities for a finite walk, including both boundary sites. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


namespace Band

open Real

@[expose] public def linear (d : ℕ) (x : ℕ → ℝ) :=
  (∑ i ∈ range d, (x (i+1) - x i)^2) / 4

public theorem step_pos (l r x y : ℝ) : 0 ≤ step l r x y := by
  unfold step
  positivity

public theorem chain_pos (d : ℕ) (u h : ℝ) (x : ℕ → ℝ) : 0 ≤ chain d u h x :=
  sum_nonneg fun _ _ => step_pos ..

public theorem size_pos (d : ℕ) (x : ℕ → ℝ) : 0 ≤ size d x := sum_nonneg fun _ _ => sq_nonneg _

public theorem border_pos (d : ℕ) (x : ℕ → ℝ) : 0 ≤ border d x :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

public theorem left_le_size (d : ℕ) (x : ℕ → ℝ) : (x 0)^2 ≤ size d x :=
  single_le_sum (f:=fun i => (x i)^2) (fun _ _ => sq_nonneg _)
    (show 0 ∈ range (d+1) from mem_range.mpr (Nat.succ_pos _))

public theorem pair_sum (d : ℕ) (x : ℕ → ℝ) :
    ∑ i ∈ range d, ((x i)^2 + (x (i+1))^2) = 2*size d x - border d x := by
  have h0 := sum_range_succ' (fun i => (x i)^2) d
  have hd := sum_range_succ (fun i => (x i)^2) d
  rw [sum_add_distrib,size,border]
  linarith

public theorem level_next (u h : ℝ) (i : ℕ) :
    level u h (i+1) = level u h i + h := by
  simp [level,add_mul,add_assoc]

public theorem product_sum (d : ℕ) (x : ℕ → ℝ) :
    ∑ i ∈ range d, x i * x (i+1) = size d x - border d x / 2 - 2 * linear d x := by
  have he : 4 * linear d x = (∑ i ∈ range d, ((x i)^2 + (x (i+1))^2)) -
      2 * ∑ i ∈ range d, x i * x (i+1) := by
    rw [linear,mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0),mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [pair_sum] at he
  linarith

public theorem step_expand {l r : ℝ} (hl : l ≤ 1) (hr : 0 ≤ r) (x y : ℝ) :
    step l r x y = (1-l)*x^2/2 + r*y^2/2 - √(1-l)*√r*x*y := by
  unfold step
  rw [sub_sq,mul_pow,mul_pow,sq_sqrt (sub_nonneg.mpr hl),sq_sqrt hr]
  ring

end Band

end
end TruthMines.Results.DistributedReadoutBarrier
