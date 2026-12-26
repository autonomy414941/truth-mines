module

public import TruthMines.Results.VacuumLens.OuterWeights
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The time potential at the exterior corner
-/

public section

namespace TruthMines.Results.VacuumLens

open Finset

namespace Exterior

variable {e : Exterior}

/-- First moment of the time row of the direct junction. The left tip
drops out because its time-to-axis ratio is p. -/
private theorem moment (p : e.Cut) :
    (e.B.jump-e.A.p*e.B.oppAxis e.h)^2 -
      (∑ i ∈ e.A.inside, (e.A.time i-e.A.p*e.A.axis i)^2) =
        1-e.A.p^2+e.A.p^2*e.B.oppositeNorm e.h := by
  have hs : ∑ i ∈ e.A.sites, (e.A.time i-e.A.p*e.A.axis i)^2 =
      e.A.timeNorm-2*e.A.p*e.A.product+e.A.p^2*e.A.angleNorm := by
    unfold Chain.timeNorm Chain.product Chain.angleNorm
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [p.left.split, p.left.time_tip, sub_self, zero_pow (by decide : 2 ≠ 0), zero_add] at hs
  rw [hs,p.left.mixed_coeff,
    show e.A.angleNorm = 1+e.B.oppAxis e.h^2-e.B.oppositeNorm e.h by linarith only [p.left.angle_coeff],
    show e.A.timeNorm = e.B.jump^2-1 by linarith only [p.left.time_coeff]]
  ring

private theorem costLeft (p : e.Cut) :
    (∑ i ∈ e.A.inside, (e.A.time i-e.A.p*e.A.axis i)^2) ≤
    e.A.tip*(∑ i ∈ e.A.inside, (e.A.time i-e.A.p*e.A.axis i)^2/(e.A.tip-i)) := by
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have h := p.left.inner_lt hi
  have h' := p.length.trans (p.left.bounds i (mem_erase.mp hi).2).1
  rw [← mul_div_assoc, le_div_iff₀ (sub_pos.mpr h)]
  linarith only [mul_nonneg h' (sq_nonneg (e.A.time i-e.A.p*e.A.axis i))]

private theorem costRight (p : e.Cut) :
    e.A.tip*(∑ j ∈ e.B.corners e.h, (e.A.p*e.B.oppAxis j)^2/(j+(e.A.tip-e.h))) =
      e.A.p^2*e.B.oppositeNorm e.h - e.A.p^2*e.opposite := by
  unfold opposite Chain.oppositeNorm
  simp only [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  have h := p.length.trans_lt (p.far.corner_lt hj)
  have h' := sub_pos.mpr p.left.separated
  unfold weight
  field_simp
  ring

theorem Cut.time_cost (p : e.Cut) :
    e.A.p^2*(1-e.opposite) ≤ 1-e.A.tip*(1-e.A.r^2) := by
  have h := congrArg (fun x : ℝ => e.A.tip*x) p.junction.time_value
  have hp := p.length.trans_lt p.left.separated
  have hs := sub_pos.mpr p.left.separated
  have hn : 0 ≤ e.A.tip*((e.A.lead.t-e.A.p*e.A.lead.a)^2/(e.A.tip*(e.A.tip-e.h))) :=
    by positivity
  rw [mul_add, mul_add, mul_add, mul_sub, mul_one, mul_div_cancel₀ _ hp.ne',costRight p] at h
  linarith only [h,hn,costLeft p,moment p]

theorem Cut.p_small (p : e.Cut) : e.A.p^2 < 1 := by
  apply lt_of_mul_lt_mul_right _ (sub_nonneg.mpr p.opposite_small.le)
  linarith only [p.time_cost,p.opposite_lt]

theorem Regular.retain (p : e.Regular) :
    e.A.p^2 * (1-((e.B.tip-e.h)/e.D) * (e.A.u/(1+e.A.u))) ≤
      1-e.A.tip*(1-e.A.r^2) := by
  exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left p.opposite_bound 1)
    (sq_nonneg _)) p.time_cost

end Exterior

end TruthMines.Results.VacuumLens
