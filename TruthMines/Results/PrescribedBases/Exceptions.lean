module

public import TruthMines.Results.PrescribedBases.Encoding
public import TruthMines.Results.FixedOrderBases.Repair
import TruthMines.Core.NumberTheory.MixedRadix

/-! # Shared radix digits for the discarded cells at any modulus -/

@[expose] public section

open Finset TruthMines.Results.FixedOrderBases TruthMines.Results.CyclicTripleBasis
open TruthMines.Core.NumberTheory.MixedRadix (radix_block)
open scoped Classical

namespace TruthMines.Results.PrescribedBases

variable {q k g M X n : ℕ}

theorem repair_cells (n : ℕ) (H : Finset ℕ) (hg : 0 < g) (hx : H.card ≤ X)
    (hp : 0 < M) (hm : M ≤ g * X ^ (k+1)) :
    ∃ (v : ℕ) (A : Finset (ZMod n)), v ^ (k+1) ≤ expense k * (H.card * g) ∧ A.card ≤ v * X ∧
      ∀ y : ℕ, y / M ∈ H → Reaches k A (y : ZMod n) := by
  by_cases h : H.card = 0
  · rw [card_eq_zero.mp h]
    exact ⟨0, ∅, by simp⟩
  obtain ⟨r, a, c, hr, ha, hc, hbudget⟩ := repair_widths (Nat.pos_of_ne_zero h) hg hx hm
  let f (z : Fin k × Fin a) : ZMod n := ((a ^ z.1.val * z.2.val : ℕ) : ZMod n)
  let d (x : H × Fin c) : ZMod n := ((x.1.val * M + a ^ k * x.2.val : ℕ) : ZMod n)
  refine ⟨(k+2) * r, outputs f ∪ outputs d, ?_, ?_, ?_⟩
  · rw [mul_pow, expense, mul_assoc]
    exact Nat.mul_le_mul_left _ hr
  · apply le_trans (card_union_le _ _)
    apply le_trans (Nat.add_le_add (card_outputs_le f) (card_outputs_le d))
    simpa only [Fintype.card_fin, Fintype.card_prod, Fintype.card_coe] using hbudget
  intro y hy
  obtain ⟨j, x, he⟩ := radix_block ha ((Nat.mod_lt y hp).trans_le hc)
  let w (i : Pos k) := i.elim (d (⟨y/M, hy⟩, j)) fun l => f (l,x l)
  refine ⟨w, ?_, ?_⟩
  · rintro (_ | i)
    · exact mem_union_right _ (mem_outputs.mpr ⟨_,rfl⟩)
    · exact mem_union_left _ (mem_outputs.mpr ⟨_,rfl⟩)
  · rw [Fintype.sum_option]
    change ((y/M * M + a ^ k * j.val : ℕ) : ZMod n) +
      (∑ i, ((a ^ i.val * (x i).val : ℕ) : ZMod n)) = y
    rw [← Nat.cast_sum, ← Nat.cast_add, add_assoc, he, Nat.div_add_mod']

lemma from_reaches [NeZero n] {A Z : Finset (ZMod n)} {H : Finset ℕ} (hm : 0 < M)
    (hn : n ≤ q * M) (ha : ∀ y : ℕ, y / M < q → y / M ∉ H → Reaches k A (y : ZMod n))
    (hz : ∀ y : ℕ, y / M ∈ H → Reaches k Z (y : ZMod n)) :
    IsBasis (k+1) (A ∪ Z) := by
  intro y
  have hh : Reaches k (A ∪ Z) y := by
    have hu := y.val_lt.trans_le hn
    rw [← ZMod.natCast_zmod_val y]
    by_cases h : y.val / M ∈ H
    · exact (hz _ h).mono subset_union_right
    · exact (ha _ ((Nat.div_lt_iff_lt_mul hm).mpr hu) h).mono subset_union_left
  obtain ⟨w, hw, he⟩ := hh
  let f : Fin (k+1) ≃ Pos k := (Fintype.equivFinOfCardEq (by simp [Pos])).symm
  exact ⟨w ∘ f, fun i => hw _, (Equiv.sum_comp f w).trans he⟩

lemma split_union {A U Z H : Finset (ZMod n)} (hs : Split A U Z) :
    Split (A ∪ H) (U ∪ H) (insert 0 Z) := by
  intro x hx
  rcases mem_union.mp hx with h | h
  · obtain ⟨u,hu,v,hv,he⟩ := hs x h
    exact ⟨u,mem_union_left _ hu,v,mem_insert_of_mem hv,he⟩
  · exact ⟨x,mem_union_right _ h,0,mem_insert_self ..,(add_zero _).symm⟩

end TruthMines.Results.PrescribedBases
