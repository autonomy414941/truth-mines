module

public import TruthMines.Core.MeasureTheory.GaugeTheory.HalfTracePrice
import Mathlib.Tactic

/-!
# Testing one factor against an alternating product

If changing only the initial letter in the homogeneous alternating
word increases its trace, the price of the new letter dominates the
original price.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.HalfTrace

open Matrix Finset
open scoped Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {m : ℕ} [NeZero m]

def swapped (m : ℕ) [NeZero m] (A B : Matrix ι ι ℝ) (t : ZMod (2*m)) :=
  if t = 0 then B else homAltWord Matrix.transpose A t

def remainder (m : ℕ) [NeZero m] (A : Matrix ι ι ℝ) :=
  chain (fun i => atNat (homAltWord (M := m) Matrix.transpose A) (i+1)) (2*m-1)

theorem swapped_trace (A B : Matrix ι ι ℝ) :
    cycle (swapped m A B) = trace (B * remainder m A) := by
  have hm := NeZero.pos m
  have hh := first (atNat (swapped m A B)) (2*m-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*m)] at hh
  unfold cycle
  rw [hh]
  congr 2
  · simp [atNat,swapped]
  · apply congr_chain
    intro i hi
    have hne : ((i+1:ℕ) : ZMod (2*m)) ≠ 0 := by
      intro he
      have hx := congrArg ZMod.val he
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hx
      omega
    simp only [atNat,swapped,ite_eq_right hne]

theorem cost_rem (A : Matrix ι ι ℝ) :
    price m A = trace (A * remainder m A) := by
  have he : swapped m A A = homAltWord Matrix.transpose A := by
    funext i
    by_cases h : i = 0
    · simp [h,swapped,homAltWord]
    simp [swapped,h]
  rw [← swapped_trace,he,uniform]

theorem swapped_price (A B : Matrix ι ι ℝ) :
    |cycle (swapped m A B)|^(2*m) ≤ price m B * price m A ^ (2*m-1) := by
  apply (holder (swapped m A B)).trans
  rw [← mul_prod_erase _ _ (mem_univ 0)]
  have hh : (∏ i ∈ (univ : Finset (ZMod (2*m))).erase 0, price m (swapped m A B i)) =
      ∏ _i ∈ (univ : Finset (ZMod (2*m))).erase 0, price m A := by
    refine prod_congr rfl fun i hi => ?_
    rw [swapped,ite_eq_right (mem_erase.mp hi).1,homAltWord]
    split
    · rfl
    exact price_flip _ _
  rw [hh,prod_const,card_erase_of_mem (mem_univ 0),card_univ,ZMod.card]
  simp [swapped]

theorem replacement {A B : Matrix ι ι ℝ}
    (h : price m A ≤ trace (B*remainder m A)) : price m A ≤ price m B := by
  by_cases ht : price m A ≤ 0
  · exact ht.trans (price_nonneg _ _)
  have hu := lt_of_not_ge ht
  have hq := pow_le_pow_left₀ hu.le
    ((h.trans_eq (swapped_trace A B).symm).trans (le_abs_self _)) (2*m)
  have hk := hq.trans (swapped_price A B)
  have hm := NeZero.pos m
  apply le_of_mul_le_mul_right _ (pow_pos hu (2*m-1))
  rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ 2*m)]
  exact hk

end TruthMines.Core.MeasureTheory.GaugeTheory.HalfTrace
