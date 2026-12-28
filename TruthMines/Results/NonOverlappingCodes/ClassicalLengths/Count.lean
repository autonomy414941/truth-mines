/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.ClassicalLengths.Words
public import TruthMines.Results.NonOverlappingCodes.ClassicalLengths.Root

/-!
# Counting tails by compositions with bounded parts

A composition of m into parts of size at most k gives a tail by
replacing each part i with i-1 zeros and a one. Only the resulting
lower bound on the cardinality is needed.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.ClassicalLengths

open Finset SecondOrder
noncomputable section

variable {k n i j r m : ℕ} {d t : ℝ}

/-- The left levels which are singletons. -/
def initial (k : ℕ) (i : ℕ) : ℕ := if i ≤ k then 1 else 0

/-- Composition numbers, using the existing one-sided recurrence. -/
def comp (k : ℕ) := halfHorizonWeight (initial k) (fun _ => 0)

@[simp] lemma comp_zero (k : ℕ) : comp k 0 = 1 := halfHorizonWeight_zero _ _

lemma comp_rec (k : ℕ) (hm : 1 ≤ m) :
    comp k m = ∑ i ∈ Icc 1 (min k m), comp k (m-i) := by
  obtain ⟨j,rfl⟩ : ∃ j, m=j+1 := ⟨m-1, by omega⟩
  rw [comp, halfHorizonWeight_succ, halfHorizonBranchL, halfHorizonBranchR]
  simp only [mul_zero, sum_const_zero, Nat.zero_max]
  have hs : Icc 1 (min k (j+1)) ⊆ Icc 1 (j+1) := Icc_subset_Icc_right (min_le_right _ _)
  rw [← sum_subset hs (by
    intro i hi hnot
    simp only [mem_Icc, le_min_iff] at hi hnot
    simp [initial,show ¬i ≤ k by omega])]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_Icc.mp hi
  simp [initial, show i ≤ k by omega]

private lemma tail_count (hk : 1 ≤ k) (m : ℕ) : comp k m ≤ (tails k m).card := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m = 0
    · rw [hm, comp_zero]
      have h : ([] : Word) ∈ tails k 0 := by
        rw [mem_tails]
        simp [show k ≠ 0 by omega]
      exact card_pos.mpr ⟨_,h⟩
    let C (i : ℕ) := (tails k (m-i)).image (prepend (i-1))
    have hc (i : ℕ) : (C i).card = (tails k (m-i)).card :=
      card_image_of_injective _ fun _ _ he => (prepend_inj he).2
    have hd : (↑(Icc 1 (min k m)) : Set ℕ).PairwiseDisjoint C := by
      intro i hi j hj hne
      rw [Function.onFun, Finset.disjoint_left]
      intro w hw hw'
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
      obtain ⟨u,hu,he⟩ := mem_image.mp hw'
      have := (prepend_inj he).1
      have := mem_Icc.mp hi
      have := mem_Icc.mp hj
      omega
    rw [comp_rec k (by omega : 1 ≤ m)]
    calc
      _ ≤ ∑ i ∈ Icc 1 (min k m), (C i).card := by
        refine sum_le_sum fun i hi => ?_
        rw [hc]
        have := mem_Icc.mp hi
        exact ih (m-i) (by omega)
      _ = _ := (card_biUnion hd).symm
      _ ≤ _ := by
        refine card_le_card fun w hw => ?_
        obtain ⟨i,hi,hw⟩ := mem_biUnion.mp hw
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
        have := mem_Icc.mp hi
        obtain ⟨hl,he,hno⟩ := mem_tails.mp hu
        exact mem_tails.mpr ⟨by rw [length_prepend, hl]; omega,
          Or.inr (prepend_ends he _), prepend_avoids (by omega) hno⟩

lemma classical_count (hk : 1 ≤ k) (n : ℕ) : comp k (n-k-1) ≤ (gilbert k n).card := by
  rw [gilbert, card_image_of_injective _ (fun _ _ he => (prepend_inj he).2)]
  exact tail_count hk _

/-- Scaled composition numbers. -/
def v (k : ℕ) (t : ℝ) := scaled (comp k) t

/-- The classical convolution kernel. -/
def kernel (k : ℕ) (t : ℝ) := scaled (initial k) t

@[simp] lemma v_zero (k : ℕ) (t : ℝ) : v k t 0 = 1 := by simp [v, scaled]

lemma v_rec (k : ℕ) (t : ℝ) (hm : 1 ≤ m) :
    v k t m = ∑ i ∈ Icc 1 (min k m), t^i * v k t (m-i) := by
  rw [v, scaled, comp_rec k hm, Nat.cast_sum, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have := mem_Icc.mp hi
  rw [scaled, mul_left_comm, ← pow_add, Nat.add_sub_of_le (by omega : i ≤ m)]

lemma v_step (k : ℕ) (ht : 0 ≤ t) (hm : 1 ≤ m) :
    v k t m = applySeq (kernel k t) (v k t) m := by
  have he := (scaled_weights (initial k) (fun _ => 0) ht m).step m hm le_rfl
  change v k t m = max (applySeq (kernel k t) (v k t) m)
    (applySeq (scaled (fun _ => 0) t) (v k t) m) at he
  have hz : applySeq (scaled (fun _ => 0) t) (v k t) m = 0 := by simp [applySeq,scaled]
  have hpos : 0 ≤ applySeq (kernel k t) (v k t) m :=
    sum_nonneg fun _ _ => mul_nonneg (scaled_nonneg _ ht _) (scaled_nonneg _ ht _)
  rwa [hz,max_eq_left hpos] at he

end

end TruthMines.NonOverlappingCodes.ClassicalLengths
