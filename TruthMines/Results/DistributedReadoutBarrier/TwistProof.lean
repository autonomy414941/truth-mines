module
public import TruthMines.Results.DistributedReadoutBarrier.Statement
public import TruthMines.Results.DistributedReadoutBarrier.TwistBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! Complex vector form of the antiperiodic comparison. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


open Band

private theorem norm_split (z : ℂ) : ‖z‖^2 = z.re^2 + z.im^2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,sq,sq]

private theorem complex_line {d t : ℕ} (hd : 0 < d) (ht : 0 < t) (x : ℕ → ℂ) :
    gap (d+t) * (∑ i ∈ range (d+1), ‖x i‖^2) ≤
      (∑ i ∈ range d, ‖x (i+1) - x i‖^2) / 4 + ‖x 0+x d‖^2 / (4*(t:ℝ)) := by
  have hr := Band.line hd ht (fun i => (x i).re)
  have hi := Band.line hd ht (fun i => (x i).im)
  simp only [norm_split,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    sum_add_distrib,mul_add,add_div]
  linarith only [hr,hi]

public theorem twist_verified : Claim.twist := by
  intro d t hd ht α _ x
  simp only [Band.mass,Band.grad,vectorNormSq,Pi.sub_apply,Pi.add_apply]
  rw [sum_comm (s:=range (d+1)),sum_comm (s:=range d),mul_sum,Finset.sum_div,
    Finset.sum_div,← sum_add_distrib]
  exact sum_le_sum fun i _ => complex_line hd ht (fun j => x j i)
end
end TruthMines.Results.DistributedReadoutBarrier
