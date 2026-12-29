/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.OverlapTransition.Pending

/-!
# A finite upper bound for the first a layers

The two late indices can contribute only inside an a-by-a square.
For the two mixed parts use conservation with the residual bound
at the moving threshold.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.OverlapTransition

open Finset SecondOrder ShortOverlaps
noncomputable section

variable {q k n m i j h a b l : ℕ} {d t c x y : ℝ}
variable {A B : ℕ → ℝ}

private lemma cutoff_sum (k h a : ℕ) (d : ℝ) (hd : 0 ≤ d) :
    (∑ i ∈ Icc (h+1) k, if i ≤ h+a then d else 0) ≤ a*d := by
  rw [← sum_filter]
  have hs : {i ∈ Icc (h+1) k | i ≤ h+a} ⊆ Icc (h+1) (h+a) := by
    intro i hi
    have hu := mem_filter.mp hi
    exact mem_Icc.mpr ⟨(mem_Icc.mp hu.1).1,hu.2⟩
  refine le_trans (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => hd)) ?_
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,show h+a+1-(h+1)=a by omega]

private lemma corner (g : Segment k A B d) (f : Capped h A B c d)
    (he : rest A h * rest B h = 0) (hk : k ≤ h+h+1) (a : ℕ) :
    crossTail A B k (Icc (h+1) k) (Icc (h+1) k) -
      crossTail A B (k+a) (Icc (h+1) k) (Icc (h+1) k) ≤ (a:ℝ)^2*d^2 := by
  let G (i : ℕ) := if i ≤ h+a then d else 0
  have hh : ∑ i ∈ Icc (h+1) k, G i ≤ a*d := cutoff_sum _ _ _ _ f.positive
  have hg (i : ℕ) : 0 ≤ G i := ite_nonneg f.positive le_rfl
  have hs := sum_nonneg (s := Icc (h+1) k) (fun i _ => hg i)
  rw [← mul_pow,sq]
  refine le_trans ?_ (mul_le_mul hh hh hs (hs.trans hh))
  rw [crossTail,crossTail,← sum_sub_distrib,sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [← sum_sub_distrib,mul_sum]
  refine sum_le_sum fun j hj => ?_
  obtain ⟨hil,hiu⟩ := mem_Icc.mp hi
  obtain ⟨hjl,hju⟩ := mem_Icc.mp hj
  rw [ite_eq_left (by omega : k < i+j)]
  split
  next => rw [sub_self]; exact mul_nonneg (hg i) (hg j)
  next =>
    rw [sub_zero]
    have hu : A i ≤ d := (le_add_of_nonneg_right (g.right i)).trans
      (late_bound g f he hk hil hiu)
    have hv : B j ≤ d := (le_add_of_nonneg_left (g.left j)).trans
      (late_bound g f he hk hjl hju)
    unfold G
    rw [ite_eq_left (by omega),ite_eq_left (by omega)]
    exact mul_le_mul hu hv (g.right j) f.positive

theorem band (g : Segment k A B d) (f : Capped h A B c d)
    (he : rest A h * rest B h = 0) (hh : 2 ≤ h) (hl : h+h ≤ k) (hk : k ≤ h+h+1)
    (a l : ℕ) :
    mass k a A B ≤ (1-c^a)*d + 4*d*((l+10:ℝ)*d+c^l) + (a:ℝ)^2*d^2 := by
  have hu (i : ℕ) (hi : h < i) (hi' : i ≤ k) : A i ≤ d :=
    (le_add_of_nonneg_right (g.right i)).trans (late_bound g f he hk hi hi')
  have hv (i : ℕ) (hi : h < i) (hi' : i ≤ k) : B i ≤ d :=
    (le_add_of_nonneg_left (g.left i)).trans (late_bound g f he hk hi hi')
  have h1 := mixed_bound f (by omega) hk a hu (f.cost_total hh l)
  have h2 := mixed_bound f.flip (by omega) hk a hv (f.flip.cost_total hh l)
  have hz : crossTail A B k (Icc 1 h) (Icc 1 h) = 0 := by
    refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
    have := mem_Icc.mp hi
    have := mem_Icc.mp hj
    exact ite_eq_right (by omega)
  have h0 := over_nonneg (m := k+a) (S := Icc 1 h) (T := Icc 1 h) g.left g.right
  have hs := congrArg (fun z => (1-c^a)*z) (flow_total g he (by omega) hl hk)
  rw [mass,split_square A B k (by omega : h ≤ k),
    split_square A B (k+a) (by omega : h ≤ k),hz]
  linarith only [hs,h1,h2,h0,corner g f he hk a]

end

end TruthMines.NonOverlappingCodes.OverlapTransition
