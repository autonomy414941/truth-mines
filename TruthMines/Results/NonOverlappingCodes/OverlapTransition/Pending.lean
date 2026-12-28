/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.OverlapTransition.Flow

/-!
# The mass still beyond a moving threshold

Each unit increase of the threshold leaves at least a fraction c
of the previous residual mass up to the summed positive costs.
Since the new indices are distinct, each cost is charged at most
once per step.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.OverlapTransition

open Finset SecondOrder ShortOverlaps
noncomputable section

variable {q k n m i j h a b l : ℕ} {d t c x y : ℝ}
variable {A B : ℕ → ℝ}

variable {E : ℝ}

def pending (A B : ℕ → ℝ) (h k a : ℕ) :=
  ∑ i ∈ Icc (h+1) k, A i * rest B (min h (k+a-i))

lemma pending_eq (A B : ℕ → ℝ) (hh : h ≤ k) (a : ℕ) :
    crossTail A B (k+a) (Icc (h+1) k) (Icc 1 h) =
      pending A B h k a - (rest A h-rest A k)*rest B h := by
  rw [over_rows,rest_diff A hh,sum_mul,pending,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => mul_sub _ _ _

private lemma drop_one (f : Capped h A B c d) (i : ℕ) :
    c * rest B (min h i) ≤ rest B (min h (i+1)) +
      if i+1 ≤ h then cost A B c (i+1) else 0 := by
  split
  next hi =>
    rw [min_eq_right hi,min_eq_right (by omega : i ≤ h),rest_step]
    have hc : B (i+1) - (1-c) * rest B i ≤ cost A B c (i+1) := by
      exact le_trans (le_max_right 0 _) (le_max_right _ _)
    linarith
  next hi =>
    rw [min_eq_left (by omega : h ≤ i+1),min_eq_left (by omega : h ≤ i),add_zero]
    exact mul_le_of_le_one_left f.capR (by linarith [f.hi])

private lemma inject_cost (h k a : ℕ) (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i) :
    (∑ i ∈ Icc (h+1) k, if k+a-i+1 ≤ h then g (k+a-i+1) else 0) ≤ ∑ j ∈ Icc 1 h, g j := by
  rw [← sum_filter]
  let S := {i ∈ Icc (h+1) k | k+a-i+1 ≤ h}
  let u (i : ℕ) := k+a-i+1
  have ht : Set.InjOn u S := by
    intro i hi j hj he
    simp only [S,mem_coe,mem_filter,mem_Icc] at hi hj
    unfold u at he
    omega
  have hs : S.image u ⊆ Icc 1 h := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact mem_Icc.mpr ⟨by unfold u; omega,(mem_filter.mp hj).2⟩
  exact (sum_image (f := g) ht).ge.trans
    (sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => hg j))

private lemma pending_step (f : Capped h A B c d) (a : ℕ)
    (hu : ∀ i, h < i → i ≤ k → A i ≤ d) (hc : ∑ i ∈ Icc 1 h, cost A B c i ≤ E) :
    c * pending A B h k a ≤ pending A B h k (a+1) + d*E := by
  have he (i : ℕ) : 0 ≤ cost A B c i := (le_max_left _ _).trans (le_max_left _ _)
  have ht := (inject_cost h k a _ he).trans hc
  refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left ht f.positive) _)
  rw [pending,pending,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have := mem_Icc.mp hi
  rw [show k+(a+1)-i=k+a-i+1 by omega,mul_left_comm]
  have hs := mul_le_mul_of_nonneg_left (drop_one f (k+a-i)) (f.left i)
  rw [mul_add] at hs
  refine hs.trans (add_le_add_right (mul_le_mul_of_nonneg_right (hu i this.1 this.2) ?_) _)
  split
  · exact he _
  · exact le_rfl

lemma pending_bound (f : Capped h A B c d) (hk : k ≤ h+h+1) (a : ℕ)
    (hu : ∀ i, h < i → i ≤ k → A i ≤ d) (hc : ∑ i ∈ Icc 1 h, cost A B c i ≤ E) :
    c^a * flow A B h k - 2*d*E ≤ pending A B h k a := by
  have he : 0 ≤ E := le_trans
    (sum_nonneg fun _ _ => (le_max_left _ _).trans (le_max_left _ _)) hc
  have hde := mul_nonneg f.positive he
  induction a with
  | zero =>
    have h0 : pending A B h k 0 = flow A B h k := by
      refine sum_congr rfl fun i hi => ?_
      have := mem_Icc.mp hi
      rw [min_eq_right (by omega),Nat.add_zero]
    rw [h0,pow_zero]
    linarith
  | succ a ih =>
    rw [pow_succ]
    linarith only [pending_step f a hu hc,mul_le_mul_of_nonneg_left ih f.lo,
      mul_le_mul_of_nonneg_right f.hi hde]

lemma mixed_bound (f : Capped h A B c d) (hh : h ≤ k) (hk : k ≤ h+h+1) (a : ℕ)
    (hu : ∀ i, h < i → i ≤ k → A i ≤ d) (hc : ∑ i ∈ Icc 1 h, cost A B c i ≤ E) :
    crossTail A B k (Icc (h+1) k) (Icc 1 h) -
      crossTail A B (k+a) (Icc (h+1) k) (Icc 1 h) ≤
      (1-c^a) * flow A B h k + 2*d*E := by
  rw [mixed A B hh hk,pending_eq A B hh]
  linarith only [pending_bound f hk a hu hc]

end

end TruthMines.NonOverlappingCodes.OverlapTransition
