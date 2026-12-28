/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.ClassicalLengths.Average

/-!
# Weights and residual mass at the first deviation
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.ClassicalLengths

open Finset SecondOrder
noncomputable section

variable {k n i j r m : ℕ} {d t : ℝ}
variable {A B W : ℕ → ℝ} {M : ℝ} {h : ℕ}

namespace Departure

variable (p : Departure k n r A B W d t)
include p

lemma early (hi : i < r) : W i = v k t i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hz : i = 0
    · simp [hz,p.w.start]
    have hr := p.rmax
    have hu := p.room
    have le (j : ℕ) (hj : j ∈ Icc 1 i) : B j ≤ A j := by
      have := mem_Icc.mp hj
      by_cases hj1 : j = 1
      · rw [hj1,p.a1,p.b]
      rw [p.zero j (by omega) (by omega)]
      exact p.f.left _
    have hb : applySeq B W i ≤ applySeq A W i :=
      sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (le j hj) (p.w.nonneg _)
    rw [p.w.step i (by omega) (by omega), max_eq_left hb, v_rec k t (by omega : 1 ≤ i),
      min_eq_right (by omega)]
    refine sum_congr rfl fun j hj => ?_
    have := mem_Icc.mp hj
    rw [p.a j (by omega) (by omega), ih (i-j) (by omega) (by omega)]

lemma weight_r : W r = (2*t)^r/2 - t^r := by
  have hr := p.rmin
  have hu := p.rmax
  have hh := p.room
  have h1 : applySeq A W r = (2*t)^r/2 - t^r := by
    have hs := v_rec k t (by omega : 1 ≤ r)
    have hu' : r-1+1 = r := by omega
    rw [v_early t (by omega) hu,min_eq_right hu,← hu',sum_Icc_succ_top (by omega)] at hs
    rw [hu',Nat.sub_self,v_zero,mul_one] at hs
    rw [applySeq,← hu', sum_Icc_succ_top (by omega),hu',p.ax,zero_mul,add_zero,hs,
      add_sub_cancel_right]
    refine sum_congr rfl fun i hi => ?_
    have := mem_Icc.mp hi
    rw [p.a i (by omega) (by omega),p.early (by omega)]
  have h2 : applySeq B W r = t*((2*t)^(r-1)/2)+t^r := by
    have he : r-1+1 = r := by omega
    rw [applySeq,← he,sum_Icc_succ_top (by omega),he,Nat.sub_self,p.w.start,
      p.bx,mul_one,sum_eq_single 1]
    · rw [p.b,p.early (by omega),v_early t (by omega) (by omega)]
    · intro i hi hne
      have := mem_Icc.mp hi
      rw [p.zero _ (by omega) (by omega),zero_mul]
    · simp; omega
  rw [p.w.step r (by omega) (by omega),h1,h2]
  apply max_eq_left
  have ht := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hr) (pow_nonneg p.t_pos.le r)
  have he : (2*t)^(r-1)*(2*t) = (2*t)^r := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  rw [← mul_pow] at ht
  linarith only [he,ht]

lemma xeq : rest A r = rest A (r-1) := by
  have he := rest_step A (r-1)
  rw [Nat.sub_add_cancel (by have := p.rmin; omega),p.ax,sub_zero] at he
  exact he

lemma xr : (1-t)*rest A r = t^r - d := by
  have hr := p.rmin
  have ha : ∑ i ∈ Icc 1 (r-1), A i = ∑ i ∈ Icc 1 (r-1), t^i := by
    refine sum_congr rfl fun i hi => ?_
    have := mem_Icc.mp hi
    exact p.a _ (by omega) (by omega)
  rw [p.xeq,rest,ha,mul_sub,geom_sum,Nat.sub_add_cancel (by omega)]
  linarith only [p.eq]

lemma next : A (r+1) ≤ t^(r+1) := by
  have hr := p.rmin
  have hu := p.rmax
  have hh := p.room
  have he := p.f.step (r+1) (by omega) (by omega)
  rw [Nat.add_sub_cancel,sum_eq_single 1] at he
  · rw [p.a1,Nat.add_sub_cancel,p.bx,← pow_succ'] at he
    linarith only [he,p.f.right (r+1)]
  · intro i hi hne
    have := mem_Icc.mp hi
    by_cases hx : i = r
    · rw [hx,p.ax,zero_mul]
    rw [p.zero _ (by omega) (by omega),mul_zero]
  · simp; omega

end Departure

end

end TruthMines.NonOverlappingCodes.ClassicalLengths
