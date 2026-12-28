/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.OverlapTransition.GreedyLayers

/-!
# Bounding the far tail of the greedy construction

Every product above k+a has left index above a. Account for
the entire remaining left mass even if the right polynomial
has already exceeded one at this scale.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.OverlapTransition

open Finset SecondOrder ShortOverlaps
noncomputable section

variable {q k n m i j h a b l : ℕ} {d t c x y : ℝ}
variable {A B : ℕ → ℝ}

private lemma tail_estimate (ha : a ≤ k) (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i) :
    crossTail A B (k+a) (Icc 1 k) (Icc 1 k) ≤
      (rest A a-rest A k)*(∑ j ∈ Icc 1 k, B j) := by
  let S := Icc (a+1) k
  have he : crossTail A B (k+a) (Icc 1 k) (Icc 1 k) = crossTail A B (k+a) S (Icc 1 k) := by
    refine (sum_subset (show S ⊆ Icc 1 k from Icc_subset_Icc (by omega) le_rfl) ?_).symm
    intro i hi hne
    have := mem_Icc.mp hi
    have : i ≤ a := by
      by_contra! h
      exact hne (mem_Icc.mpr ⟨h,by omega⟩)
    refine sum_eq_zero fun j hj => ?_
    have := mem_Icc.mp hj
    exact ite_eq_right (by omega)
  rw [he,rest_diff A ha,sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  split
  · exact le_rfl
  · exact mul_nonneg (hA _) (hB _)

variable (w : Window q k l t d)
include w

lemma greedy_profile :
    ∃ F : FeasibleProfile q (k+1), F.l = digit t ∧
      Segment k (scaled (digit t) t) (scaled F.r t) d := by
  have hk := w.length
  obtain ⟨F,hF⟩ := digits_feasible (by omega : 2 ≤ k+1) (digit t) (first_digit w.t_pos w.t_small)
    (digit_bound w.t_pos (show 1 < q*t by linarith [w.d_pos,w.scale]))
  have hf := as_segment F w.t_pos.le (Nat.lt_succ_self k)
  rw [hF,w.scale,add_sub_cancel_left] at hf
  exact ⟨F,hF,hf⟩

variable (f : Segment k (scaled (digit t) t) B d)
include f

private lemma total_right : ∑ i ∈ Icc 1 k, B i ≤ (k:ℝ) := by
  calc
    _ ≤ ∑ _i ∈ Icc 1 k, (1:ℝ) := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨hi,hu⟩ := mem_Icc.mp hi
      have hh := f.right_mass (greedy_bounds w.t_pos) hi hu
      have hp := pow_le_pow_of_le_one w.t_pos.le (by linarith [w.t_small]) hi
      rw [pow_one] at hp
      linarith [w.t_small,w.d_small]
    _ = _ := by simp

lemma almost_full : d - 4096*d^3 ≤ mass k (width l) (scaled (digit t) t) B := by
  have hn := w.length
  let A := scaled (digit t) t
  have hx : rest A (width l) ≤ (8*d)^4 := by
    refine (greedy_bounds w.t_pos _).2.trans ?_
    rw [width,mul_comm 4,pow_mul]
    exact pow_le_pow_left₀ (pow_pos w.t_pos _).le w.small_power _
  have hs : rest A (width l) * (∑ i ∈ Icc 1 k, B i) ≤ 4096*d^3 := by
    have ht := mul_le_mul hx (total_right w f) (sum_nonneg fun i _ => f.right i)
      (by positivity)
    linarith only [ht,congrArg (fun z => z*d^3) w.unit]
  rw [mass,over_total f (by omega)]
  have he : rest B k = 1 - ∑ i ∈ Icc 1 k, B i := rfl
  rw [he]
  unfold A at hs
  linarith only [tail_estimate (width_room w) f.left f.right,hs,(greedy_bounds w.t_pos k).1]

end

end TruthMines.NonOverlappingCodes.OverlapTransition
