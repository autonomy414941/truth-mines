module
public import TruthMines.Results.DistributedReadoutBarrier.BandWalk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! The nonzero mismatch of the two program profiles costs only its squared norm. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


namespace Band

variable {α : Type} [Fintype α] {d : ℕ} {a b : α → ℝ} {r : ℝ}

private theorem pen_pos (d : ℕ) (a b : α → ℝ) (x : α → ℕ → ℝ) (c : ℝ) :
    0 ≤ penalty d a b x c := sum_nonneg fun _ _ => by positivity

private theorem coefficient (h : paired a b r) (x : α → ℕ → ℝ) (c : ℝ) :
    c^2 ≤ 2 * (penalty d a b x c + ∑ j, size d (x j)) := by
  calc
    _ = ∑ j, c^2 * (a j)^2 := by rw [← mul_sum,h.1,mul_one]
    _ ≤ _ := by
      rw [penalty,← sum_add_distrib,mul_sum]
      apply sum_le_sum
      intro j _
      have hc := sq_nonneg (2*x j 0 - c*a j)
      linarith only [hc,sq_nonneg (x j d+c*b j),left_le_size d (x j)]

private theorem pin_step (x y a b c : ℝ) :
    (x+y)^2 ≤ 4*((x-c*a)^2+(y+c*b)^2) + 2*c^2*(a-b)^2 := by
  nlinarith only [sq_nonneg ((x-c*a)-(y+c*b)),sq_nonneg (x+y-2*c*(a-b))]

public theorem pin_sum (h : paired a b r) (x : α → ℕ → ℝ) (c : ℝ) :
    ∑ j, (x j 0+x j d)^2 ≤ 8*penalty d a b x c + 4*r*∑ j, size d (x j) := by
  have hr := (sum_nonneg (s:=univ) (f:=fun j => (a j-b j)^2)
    (fun _ _ => sq_nonneg _)).trans h.2.2.1
  calc
    _ ≤ ∑ j, (4*((x j 0-c*a j)^2+(x j d+c*b j)^2) + 2*c^2*(a j-b j)^2) :=
      sum_le_sum fun j _ => pin_step _ _ _ _ _
    _ = 4*penalty d a b x c + 2*c^2*∑ j, (a j-b j)^2 := by
      rw [sum_add_distrib,← mul_sum,← mul_sum,penalty]
    _ ≤ 4*penalty d a b x c + 2*c^2*r :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left h.2.2.1 (by positivity))
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left (coefficient (d:=d) h x c) hr,
        mul_le_mul_of_nonneg_right h.2.2.2 (pen_pos d a b x c)]

public theorem constant_size (h : paired a b r) (d : ℕ) :
    ∑ j, size d (fun _ => a j) = (d:ℝ) + 1 := by
  simp only [size,sum_const,card_range,nsmul_eq_mul,Nat.cast_succ,← mul_sum,h.1,mul_one]

public theorem constant_penalty (h : paired a b r) (d : ℕ) :
    penalty d a (-b) (fun j _ => a j) 1 ≤ r := by
  simpa only [penalty,Pi.neg_apply,one_mul,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add,← sub_eq_add_neg]
    using h.2.2.1

end Band

end
end TruthMines.Results.DistributedReadoutBarrier
