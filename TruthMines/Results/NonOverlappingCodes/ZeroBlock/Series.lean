/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.ClassicalLengths.Count

/-!
# Binary polynomials and renewal sequences
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.ZeroBlock

open Finset ClassicalLengths SecondOrder
noncomputable section

variable {k z n i j m r h a b : ℕ} {d t u x y : ℝ}
variable {D : ℕ → ℕ}

/-- Digits of a finite binary fraction starting with one. -/
structure Bits (D : ℕ → ℕ) (k : ℕ) : Prop where
  head : D 1 = 1
  cap : ∀ i, D i ≤ 1
  stop : ∀ i, k < i → D i = 0

def count (D : ℕ → ℕ) := halfHorizonWeight D (fun _ => 0)

def renew (D : ℕ → ℕ) (t : ℝ) := scaled (count D) t

/-- Prefix density complementary to the given digits. -/
def share (D : ℕ → ℕ) (k : ℕ) := rest (scaled D (1/2)) k

@[simp] lemma count_zero (D : ℕ → ℕ) : count D 0 = 1 := rfl
@[simp] lemma renew_zero (D : ℕ → ℕ) (t : ℝ) : renew D t 0 = 1 := by simp [renew,scaled]

lemma count_step (D : ℕ → ℕ) (hj : 1 ≤ j) :
    count D j = ∑ i ∈ Icc 1 j, D i * count D (j-i) := by
  obtain ⟨j,rfl⟩ : ∃ j', j=j'+1 := ⟨j-1,by omega⟩
  rw [count, halfHorizonWeight_succ, halfHorizonBranchL, halfHorizonBranchR]
  simp only [mul_zero, sum_const_zero, Nat.zero_max]
  exact sum_congr rfl fun _ _ => mul_comm _ _

lemma renew_step (D : ℕ → ℕ) (t : ℝ) (hj : 1 ≤ j) :
    renew D t j = applySeq (scaled D t) (renew D t) j := by
  rw [renew,scaled,count_step D hj,Nat.cast_sum,sum_mul, applySeq]
  refine sum_congr rfl fun i hi => ?_
  have := mem_Icc.mp hi
  rw [Nat.cast_mul]
  exact (scaled_product _ _ _ (by omega)).symm

lemma Bits.pos (f : Bits D k) : 1 ≤ k := by
  by_contra! h
  have := f.stop 1 h
  rw [f.head] at this
  contradiction

lemma initial_bits (hz : 1 ≤ z) (hk : z ≤ k) : Bits (initial z) k := by
  refine ⟨by simp [initial,hz],fun i => ?_,fun i hi => ?_⟩
  · unfold initial; split <;> omega
  · simp [initial,show ¬i ≤ z by omega]

lemma initial_share (hk : z ≤ k) : share (initial z) k = (1/2:ℝ)^z := by
  rw [share,rest]
  have hs : Icc 1 z ⊆ Icc 1 k := Icc_subset_Icc_right hk
  rw [← sum_subset hs (by
    intro i hi hnot
    have := mem_Icc.mp hi
    simp only [mem_Icc] at hnot
    simp [scaled,initial,show ¬i ≤ z by omega])]
  have he : ∑ i ∈ Icc 1 z, scaled (initial z) (1/2) i =
      ∑ i ∈ Icc 1 z, (1/2:ℝ)^i := by
    refine sum_congr rfl fun i hi => ?_
    simp [scaled,initial,(mem_Icc.mp hi).2]
  rw [he]
  have hg := geom_sum (1/2) z
  rw [pow_succ] at hg
  linarith

end

end TruthMines.NonOverlappingCodes.ZeroBlock
