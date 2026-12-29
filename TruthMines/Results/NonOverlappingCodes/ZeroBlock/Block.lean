/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.ZeroBlock.Constructions

/-!
# Zero blocks as special initial intervals
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.ZeroBlock

open Finset ClassicalLengths SecondOrder
noncomputable section

open List
variable {k z n i j m r h a b : ℕ} {u v w : Word}

private lemma low_val (hw : w.length = k) (hz : z ≤ k) (hv : val w < 2^(k-z)) :
    replicate z 0 <+: w := by
  induction z generalizing k w with
  | zero => simp
  | succ z ih =>
    cases w with
    | nil => simp at hw; omega
    | cons b w =>
      rw [length_cons] at hw
      rw [show k-(z+1) = w.length-z by omega,val] at hv
      have ht := Nat.pow_le_pow_right (by decide : 0 < 2)
        (show w.length-z ≤ w.length by omega)
      have hb : b = 0 := by fin_cases b <;> norm_num at *; omega
      rw [replicate_succ,hb,cons_prefix_cons]
      exact ⟨rfl,ih rfl (by omega) (by omega)⟩

lemma tails_sub (hz : z ≤ k) : tails z k ⊆ allowed k (2^(k-z)) k := by
  intro w hw
  obtain ⟨hl,he,hno⟩ := mem_tails.mp hw
  refine mem_allowed.mpr ⟨hl,?_⟩
  intro p hp hv u hu ha hb
  rcases prefix_or_prefix_of_prefix ha (low_val hp hz hv) with h|h
  · have hl' : u.getLast? = some 1 := by
      obtain ⟨v,rfl⟩ := hb
      rcases he with he | he
      · simp at he; exact (hu he.2).elim
      rw [getLast?_append] at he
      cases hg : u.getLast? with
      | none => exact (hu (getLast?_eq_none_iff.mp hg)).elim
      | some a => simpa [hg] using he
    obtain ⟨v,hv⟩ := getLast?_eq_some_iff.mp hl'
    have := h.mem (show (1:Fin 2) ∈ u by simp [hv])
    simp at this
  exact hno (h.isInfix.trans hb.isInfix)

lemma block_le_minimum (k n : ℕ) : blockSize k n ≤ minimumSize k n := by
  unfold blockSize minimumSize
  refine Nat.mul_le_mul_right _ (Finset.sup_le ?_)
  intro z hz
  have := mem_Icc.mp hz
  have h : 2^(k-z) ∈ Icc 1 (2^(k-1)) := mem_Icc.mpr
    ⟨Nat.one_le_pow _ _ (by decide),Nat.pow_le_pow_right (by decide) (by omega)⟩
  refine le_trans ?_ (Finset.le_sup (f := fun m => m * (allowed k m k).card) h)
  exact Nat.mul_le_mul_left _ (card_le_card (tails_sub (by omega)))

lemma comp_le_tails (hz : 1 ≤ z) (k : ℕ) : comp z k ≤ (tails z k).card := by
  have h := classical_count hz (k+z+1)
  rw [gilbert,show k+z+1-z-1=k by omega] at h
  exact h.trans card_image_le

end

end TruthMines.NonOverlappingCodes.ZeroBlock
