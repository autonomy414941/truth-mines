/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.ZeroBlock.Series

/-!
# The renewal scale for a finite set of allowed lengths
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.ZeroBlock

open Finset ClassicalLengths SecondOrder
noncomputable section

variable {k z n i j m r h a b : ℕ} {d t u x y : ℝ}
variable {D : ℕ → ℕ}

lemma Bits.geom (f : Bits D k) (ht : 0 ≤ t) (h : t ≤ 1) (j : ℕ) :
    t^(j+1) - (2*t-1) ≤ (1-t) * rest (scaled D t) j := by
  have hu : ∑ i ∈ Icc 1 j, scaled D t i ≤ ∑ i ∈ Icc 1 j, t^i := by
      refine sum_le_sum fun i _ => ?_
      exact mul_le_of_le_one_left (pow_nonneg ht _) (by exact_mod_cast f.cap i)
  unfold rest
  linarith only [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr h),geom_sum t j]

lemma Bits.share_bounds (f : Bits D k) : (1/2:ℝ)^k ≤ share D k ∧ share D k ≤ 1 := by
  have hh := f.geom (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) k
  rw [pow_succ] at hh
  unfold share
  exact ⟨by linarith, sub_le_self _ (sum_nonneg fun i _ => scaled_nonneg _ (by norm_num) _)⟩

/-- At the positive root the allowed lengths have weights summing to one. -/
structure AtRoot (D : ℕ → ℕ) (k : ℕ) (t y : ℝ) : Prop extends Bits D k where
  pos : 0 < y
  eq : 2*t = 1+y
  hi : t ≤ 1
  unit : rest (scaled D t) k = 0

lemma Bits.exists_root (f : Bits D k) : ∃ t y, AtRoot D k t y := by
  let G := fun r : ℝ => rest (scaled D r) k
  have hc : Continuous G := by unfold G rest scaled; fun_prop
  have hl : 0 < G (1/2) := (by positivity : 0 < (1/2:ℝ)^k).trans_le f.share_bounds.1
  have hh : G 1 ≤ 0 := by
    have h := single_le_sum (f := scaled D 1) (fun i _ => scaled_nonneg D zero_le_one i)
      (mem_Icc.mpr ⟨le_rfl,f.pos⟩)
    rw [scaled,f.head] at h
    unfold G rest
    simpa using h
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' (by norm_num : (1/2:ℝ) ≤ 1)
    hc.continuousOn (show (0:ℝ) ∈ Set.Icc (G 1) (G (1/2)) from ⟨hh,hl.le⟩)
  have h : 1/2 < t := lt_of_le_of_ne ht.1 (by rintro rfl; linarith)
  exact ⟨t,2*t-1,f,by linarith,by ring,ht.2,he⟩

namespace AtRoot

variable (f : AtRoot D k t y)
include f

lemma lo : 1/2 ≤ t := by linarith [f.eq, f.pos]
lemma t_pos : 0 < t := by linarith [f.lo]

lemma leftover (hj : j ≤ k) : 0 ≤ rest (scaled D t) j :=
  f.unit.ge.trans (rest_anti (scaled_nonneg _ f.t_pos.le) hj)

lemma value (hj : j ≤ k) : renew D t j ≤ 1 := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rcases Nat.eq_zero_or_pos j with h|h
    · simp [h]
    rw [renew_step D t h,applySeq]
    calc
      _ ≤ ∑ i ∈ Icc 1 j, scaled D t i := by
        refine sum_le_sum fun i hi => mul_le_of_le_one_right (scaled_nonneg _ f.t_pos.le i) ?_
        have := mem_Icc.mp hi
        exact ih (j-i) (by omega) (by omega)
      _ ≤ 1 := sub_nonneg.mp (f.leftover hj)

lemma small_share : share D k ≤ 10*y := by
  rcases le_or_gt (1/10) y with hy|hy
  · linarith [f.share_bounds.2]
  have ht := f.t_pos
  have h1 : 0 ≤ 1-t := sub_nonneg.mpr f.hi
  have hh := sub_nonneg.mpr f.lo
  have he : (1-t)*share D k ≤ y := by
    have h : share D k ≤ rest (scaled D t) k +
        (∑ i ∈ Icc 1 k, t^i) - (∑ i ∈ Icc 1 k, (1/2:ℝ)^i) := by
      have hs : ∑ i ∈ Icc 1 k, (scaled D t i - scaled D (1/2) i) ≤
          ∑ i ∈ Icc 1 k, (t^i - (1/2:ℝ)^i) := by
        refine sum_le_sum fun i hi => ?_
        rw [scaled,scaled,← mul_sub]
        exact mul_le_of_le_one_left (sub_nonneg.mpr (pow_le_pow_left₀ (by norm_num) f.lo _))
          (by exact_mod_cast f.cap i)
      rw [sum_sub_distrib,sum_sub_distrib] at hs
      unfold share rest
      linarith
    have hg := geom_sum (1/2) k
    rw [pow_succ] at hg
    rw [f.unit] at h
    have hu := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) f.lo (k+1)
    rw [pow_succ _ k] at hu
    linarith only [mul_le_mul_of_nonneg_left h h1, geom_sum t k,f.eq,hu,hg,
      congrArg (fun x => t*x) hg, mul_nonneg hh (by positivity : 0 ≤ (1/2:ℝ)^k)]
  have hs : 0 ≤ share D k := le_trans (by positivity) f.share_bounds.1
  nlinarith only [he,hs,show 1/10 ≤ 1-t by linarith [f.eq], f.pos]

end AtRoot

end

end TruthMines.NonOverlappingCodes.ZeroBlock
