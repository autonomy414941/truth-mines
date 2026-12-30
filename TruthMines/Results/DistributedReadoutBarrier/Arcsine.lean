module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Clock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! The arcsine masses sum to one by a reflection and a first-moment identity. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


namespace Clock

public theorem a_pos (n : ℕ) : 0 < a n := by
  induction n with
  | zero => simp [a]
  | succ n ih =>
    rw [a]
    positivity

public theorem ar_pos (d j : ℕ) : 0 < arcsine d j :=
  mul_pos (a_pos _) (a_pos _)

public theorem reflect {d i : ℕ} (h : i ≤ d) : arcsine d (d-i) = arcsine d i := by
  rw [arcsine,arcsine,Nat.sub_sub_self h, mul_comm]

private theorem moment (d : ℕ) :
    ∑ i ∈ range (d+1), 2*(i:ℝ)*arcsine d i =
      d * ∑ i ∈ range (d+1), arcsine d i := by
  let f := fun i : ℕ => (i:ℝ) * arcsine d i
  have rev := sum_range_reflect f (d+1)
  simp only [Nat.add_sub_cancel] at rev
  calc
    _ = (∑ i ∈ range (d+1), f i) + ∑ i ∈ range (d+1), f i := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      dsimp [f]
      ring
    _ = _ := by
      conv_lhs => lhs; rw [← rev]
      rw [← sum_add_distrib,mul_sum]
      apply sum_congr rfl
      intro i hi
      have h := Nat.le_of_lt_succ (mem_range.mp hi)
      dsimp [f]
      rw [reflect h,Nat.cast_sub h]
      ring

private theorem step (d i : ℕ) :
    2 * ((i+1:ℕ):ℝ) * arcsine (d+1) (i+1) = (2*(i:ℝ)+1) * arcsine d i := by
  rw [arcsine,arcsine,Nat.add_sub_add_right, a, Nat.cast_add, Nat.cast_one]
  have h : 0 < 2*(i:ℝ)+2 := by positivity
  field_simp

public theorem sum_arcsine (d : ℕ) : (∑ i ∈ range (d+1), arcsine d i) = 1 := by
  induction d with
  | zero => simp [arcsine,a]
  | succ d ih =>
    apply mul_left_cancel₀ (a := ((d+1:ℕ):ℝ)) (by positivity)
    rw [← moment,sum_range_succ']
    simp only [Nat.cast_zero, mul_zero,zero_mul,add_zero,step,add_mul,one_mul,
      sum_add_distrib,moment,ih,mul_one]
    rw [Nat.cast_succ]

public theorem weights.pos {d t : ℕ} {z : ℝ} {p : ℕ → ℝ}
    (hw : weights d z p) (ht : t ≤ d) : 0 < p t :=
  pos_of_mul_pos_right ((ar_pos d t).trans_le (hw.2 t ht).1) (zero_le_one.trans hw.1)

public theorem weights.mass_bound {d : ℕ} {z : ℝ} {p : ℕ → ℝ} (hw : weights d z p) :
    ∑ i ∈ range d, p i ≤ 1 := by
  calc
    _ ≤ ∑ i ∈ range d, arcsine d i := sum_le_sum fun i hi =>
      (hw.2 i (mem_range.mp hi).le).2
    _ ≤ 1 := by
      have he := sum_arcsine d
      rw [sum_range_succ] at he
      linarith [ar_pos d d]

end Clock

end
end TruthMines.Results.DistributedReadoutBarrier
