/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.ZeroBlock.Derivative
public import TruthMines.Results.NonOverlappingCodes.ZeroBlock.Early

/-!
# Agreement through a quarter of the cutoff
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.ZeroBlock

open Finset ClassicalLengths SecondOrder
noncomputable section

variable {k z n i j m r h a b : ℕ} {d t u x y s c g : ℝ}
variable {D : ℕ → ℕ}

private lemma same (ha : agrees D z k) (hi : 1 ≤ i) (hh : i ≤ k/4) (x : ℝ) :
    increase D z x i = 0 := by
  simp [increase,kernel,scaled,ha i hi hh]

namespace Family
variable (p : Family z k d t)
include p

private lemma later (hi : k/4 < i) (x : ℝ) :
    increase D z x i = (D i:ℝ)*x^i := by
  have := p.room
  simp [increase,kernel,scaled,initial,show ¬i ≤ z by omega]

private lemma shrink (hi : k/4 < i) :
    increase D z t i * (1-d)^i ≤ increase D z (1/2) i := by
  rw [p.later hi,p.later hi,mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (mul_nonneg p.t_pos.le (by linarith [p.tiny])) (by linarith only [p.eq,congrArg (fun x => x*d) p.eq,sq_nonneg d]) _) (by positivity)

private lemma one_term (ha : agrees D z k) (hj : j ≤ k) (hi : 1 ≤ i) (hi' : i ≤ j)
    (ih : ∀ r, r < j → share D k * renew D t r ≤ share (initial z) k * v z t r) :
    share D k * (increase D z t i * solve z t (renew D t) (j-i)) ≤
      increase D z (1/2) i * v z t j := by
  rcases le_or_gt i (k/4) with hw|hw
  · rw [same ha hi hw,same ha hi hw]
    simp
  have hx : 0 ≤ increase D z t i := by rw [p.later hw]; exact scaled_nonneg _ p.t_pos.le _
  have hs := compare_solve D z p.t_pos.le (j := j-i) (fun r hr => ih r (by omega))
  rw [mul_left_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (hs.trans (p.long hw hi' hj)) hx) ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (p.shrink hw) (scaled_nonneg _ p.t_pos.le _)

lemma late_scaled (ha : agrees D z k) (hj : j ≤ k) :
    share D k * renew D t j ≤ share (initial z) k * v z t j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have h (i : ℕ) (hi : i ∈ Icc 1 j) := p.one_term ha hj (mem_Icc.mp hi).1
      (mem_Icc.mp hi).2 (fun r hr => ih r hr (by omega))
    have he := sum_le_sum h
    rw [← mul_sum,← sum_mul] at he
    have hh : ∑ i ∈ Icc 1 j, increase D z (1/2) i ≤ share (initial z) k - share D k := by
      have hh' : share (initial z) k - share D k = ∑ i ∈ Icc 1 k, increase D z (1/2) i := by
        unfold share rest increase kernel
        rw [sum_sub_distrib]
        ring
      rw [hh']
      refine sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hj) ?_
      intro i hi _
      have := mem_Icc.mp hi
      rcases le_or_gt i (k/4) with hw|hw
      · exact (same ha this.1 hw _).ge
      rw [p.later hw]
      positivity
    rw [inserted D z p.t_pos.le j,applySeq]
    have hv : 0 ≤ v z t j := scaled_nonneg _ p.t_pos.le _
    linarith only [he,mul_le_mul_of_nonneg_right hh hv]

lemma optimal (f : Bits D k) :
    share D k * (count D k:ℝ) ≤ share (initial z) k * (count (initial z) k:ℝ) := by
  by_cases ha : agrees D z k
  · have hh := p.late_scaled ha le_rfl
    change share D k * ((count D k:ℝ) * t^k) ≤
      share (initial z) k * ((count (initial z) k:ℝ) * t^k) at hh
    rw [← mul_assoc,← mul_assoc] at hh
    exact le_of_mul_le_mul_right hh (pow_pos p.t_pos k)
  exact p.early f ha

end Family

end

end TruthMines.NonOverlappingCodes.ZeroBlock
