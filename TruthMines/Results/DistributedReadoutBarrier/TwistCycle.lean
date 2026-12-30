module
public import TruthMines.Results.DistributedReadoutBarrier.TwistEdge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! The antiperiodic Poincaré inequality, proved by a finite sum of nonnegative remainders. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


namespace Band

open Real
variable {n : ℕ}

public theorem gap_nonneg (n : ℕ) : 0 ≤ gap n := by
  rw [gap]
  exact div_nonneg (sub_nonneg.mpr (cos_le_one _)) (by norm_num)

private theorem reindex (x : ℕ → ℝ) (he : x n = -x 0) :
    ∑ i ∈ range n, (x i ^ 2 + x (i+1) ^ 2) = 2 * ∑ i ∈ range n, x i ^ 2 := by
  have h := sum_range_sub (fun i => x i ^ 2) n
  rw [sum_sub_distrib,he,neg_sq] at h
  rw [sum_add_distrib]
  linarith

public theorem cycle (hn : 0 < n) (x : ℕ → ℝ) (he : x n = -x 0) :
    gap n * (∑ k ∈ range n, (x k)^2) ≤ (∑ k ∈ range n, (x (k+1) - x k)^2) / 4 := by
  let t := π / n
  let a (i : ℕ) := (i:ℝ) * t
  let F (i : ℕ) := flux t (x 0) (a i) (x i)
  have ht : 0 < t := by unfold t; positivity
  have h0 : a 0 = 0 := by simp [a]
  have hπ : a n = π := by
    unfold a t
    rw [mul_div_cancel₀ _ (by positivity)]
  have hm : StrictMono a := by
    intro i j h
    exact mul_lt_mul_of_pos_right (by exact_mod_cast h) ht
  have hr (i : ℕ) (hi : i ≤ n) :
      0 ≤ sin (a i) ∧ (sin (a i) = 0 → x i = x 0 * cos (a i)) := by
    by_cases hz : i = 0
    · simp [hz,h0]
    by_cases hf : i = n
    · simp [hf,hπ,he]
    have hp := sin_pos_of_pos_of_lt_pi (x := a i)
      (h0 ▸ hm (Nat.pos_of_ne_zero hz)) ((hm (lt_of_le_of_ne hi hf)).trans_eq hπ)
    exact ⟨hp.le,fun h => (hp.ne' h).elim⟩
  have hstep (k : ℕ) (hk : k ∈ range n) : F (k+1) - F k ≤
      (x (k+1)-x k)^2 - (1-cos t) * ((x k)^2 + (x (k+1))^2) := by
    have h := mem_range.mp hk
    have h1 := hr k h.le
    have h2 := hr (k+1) h
    have ha : a (k+1) = a k + t := by simp [a,add_mul]
    rw [ha] at h2
    unfold F
    rw [ha]
    exact flux_le (a k) t (x 0) _ _ h1.1 h2.1 h1.2 h2.2
  have h := sum_le_sum hstep
  rw [sum_range_sub,sum_sub_distrib,← mul_sum,reindex x he] at h
  have f0 : F 0 = 0 := flux_zero _ _ _ _ (by rw [h0,sin_zero])
  have fn : F n = 0 := flux_zero _ _ _ _ (by rw [hπ,sin_pi])
  rw [f0,fn] at h
  unfold gap
  unfold t at h
  linarith

end Band

end
end TruthMines.Results.DistributedReadoutBarrier
