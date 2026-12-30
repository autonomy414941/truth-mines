module
public import TruthMines.Results.DistributedReadoutBarrier.TwistCycle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! Close the chain by a straight segment ending at the negative of its first point. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


namespace Band

variable {d t : ℕ}

private def bridge (d t : ℕ) (x : ℕ → ℝ) (i : ℕ) :=
  if i ≤ d then x i else x d - (((i-d:ℕ):ℝ)/t) * (x 0+x d)

private theorem same (x : ℕ → ℝ) {i : ℕ} (hi : i ≤ d) : bridge d t x i = x i :=
  ite_eq_left hi

private theorem extended (x : ℕ → ℝ) (j : ℕ) :
    bridge d t x (d+j) = x d - ((j:ℝ)/t) * (x 0+x d) := by
  cases j with
  | zero => simp [bridge]
  | succ j => simp [bridge]

private theorem close (ht : 0 < t) (x : ℕ → ℝ) :
    bridge d t x (d+t) = -bridge d t x 0 := by
  rw [extended,same x (Nat.zero_le d),div_self (by positivity)]
  ring

private theorem diff (x : ℕ → ℝ) (j : ℕ) :
    (bridge d t x (d+j+1) - bridge d t x (d+j))^2 = ((x 0+x d)/t)^2 := by
  rw [Nat.add_assoc,extended,extended,Nat.cast_add,Nat.cast_one]
  ring

private theorem grad_bridge (ht : 0 < t) (x : ℕ → ℝ) :
    ∑ i ∈ range (d+t), (bridge d t x (i+1) - bridge d t x i)^2 =
      (∑ i ∈ range d, (x (i+1) - x i)^2) + (x 0+x d)^2 / t := by
  rw [sum_range_add]
  congr 1
  · apply sum_congr rfl
    intro i hi
    have h := mem_range.mp hi
    rw [same x (show i+1 ≤ d from h),same x h.le]
  · simp only [diff,sum_const,card_range,nsmul_eq_mul]
    field_simp

public theorem line (hd : 0 < d) (ht : 0 < t) (x : ℕ → ℝ) :
    gap (d+t) * (∑ i ∈ range (d+1), (x i)^2) ≤
      (∑ i ∈ range d, (x (i+1) - x i)^2) / 4 + (x 0+x d)^2 / (4*(t:ℝ)) := by
  have h := cycle (show 0 < d+t by omega) (bridge d t x) (close ht x)
  rw [grad_bridge ht] at h
  have hsub : (∑ i ∈ range (d+1), (x i)^2) ≤ ∑ i ∈ range (d+t), (bridge d t x i)^2 := by
    calc
      _ = ∑ i ∈ range (d+1), (bridge d t x i)^2 := by
        refine sum_congr rfl fun i hi => ?_
        rw [same x (Nat.le_of_lt_succ (mem_range.mp hi))]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left hsub (gap_nonneg _)).trans (h.trans (le_of_eq ?_))
  ring

end Band

end
end TruthMines.Results.DistributedReadoutBarrier
