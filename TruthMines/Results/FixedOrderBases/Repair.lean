module

public import TruthMines.Results.FixedOrderBases.Good
public import TruthMines.Results.FixedOrderBases.Budget
import TruthMines.Core.NumberTheory.MixedRadix

/-! # Repairing exceptional marks with shared low digits -/

@[expose] public section

open Finset TruthMines.Results.CyclicTripleBasis
open TruthMines.Core.NumberTheory.MixedRadix (radix_block)
open scoped Classical

namespace TruthMines.Results.FixedOrderBases

variable {q k M : ℕ} [NeZero M]

def expense (k : ℕ) := (k+2) ^ (k+1) * 2 ^ (k+1)

lemma expense_pos (k : ℕ) : 0 < expense k := by unfold expense; positivity

theorem repair (H : Finset (ZMod q)) {g X : ℕ} (hg : 0 < g) (hx : H.card ≤ X)
    (hm : M ≤ g * X ^ (k+1)) (hh : expense k * (H.card * g) ≤ q) :
    ∃ (v : ℕ) (A : Finset (ZMod q × ZMod M)), v ^ (k+1) ≤ q ∧ A.card ≤ v * X ∧
      ∀ s ∈ H, ∀ y, Reaches k A (s,y) := by
  by_cases h : H.card = 0
  · rw [card_eq_zero.mp h]
    exact ⟨0, ∅, by simp⟩
  obtain ⟨r, a, c, hr, ha, hc, hbudget⟩ := repair_widths (Nat.pos_of_ne_zero h) hg hx hm
  let f (z : Fin k × Fin a) : ZMod q × ZMod M :=
    (0, ((a ^ z.1.val * z.2.val : ℕ) : ZMod M))
  let d (x : H × Fin c) : ZMod q × ZMod M := (x.1.val, ((a ^ k * x.2.val : ℕ) : ZMod M))
  refine ⟨(k+2) * r, outputs f ∪ outputs d, ?_, ?_, ?_⟩
  · rw [mul_pow]
    unfold expense at hh
    rw [mul_assoc] at hh
    exact (Nat.mul_le_mul_left _ hr).trans hh
  · apply le_trans (card_union_le _ _)
    apply le_trans (Nat.add_le_add (card_outputs_le f) (card_outputs_le d))
    simpa only [Fintype.card_fin, Fintype.card_prod, Fintype.card_coe] using hbudget
  · intro s hs y
    obtain ⟨j, x, he⟩ := radix_block ha (y.val_lt.trans_le hc)
    let w (i : Pos k) := i.elim (d (⟨s, hs⟩, j)) fun l => f (l, x l)
    refine ⟨w, ?_, ?_⟩
    · rintro (_ | i)
      · exact mem_union_right _ (mem_outputs.mpr ⟨_, rfl⟩)
      · exact mem_union_left _ (mem_outputs.mpr ⟨_, rfl⟩)
    · rw [Fintype.sum_option]
      apply Prod.ext
      · simp [w, d, f, Prod.fst_sum]
      · rw [Prod.snd_add, Prod.snd_sum]
        change ((a ^ k * j.val : ℕ) : ZMod M) +
          (∑ i, ((a ^ i.val * (x i).val : ℕ) : ZMod M)) = y
        rw [← Nat.cast_sum, ← Nat.cast_add, he, ZMod.natCast_zmod_val]

theorem combine_covers [NeZero q] (hc : q.Coprime M) (H : Finset (ZMod q))
    {g X u t : ℕ} (ht : 0 < t) (hu : u ^ (k+1) ≤ t ^ (k+1) * q)
    (hg : 0 < g) (hx : H.card ≤ X) (hm : M ≤ g * X ^ (k+1))
    (hh : expense k * (H.card * g) ≤ q)
    (A : Finset (ZMod q × ZMod M)) (hA : A.card ≤ u * X)
    (hreach : ∀ s ∉ H, ∀ y, Reaches k A (s,y)) :
    ∃ B : Finset (ZMod (q * M)), IsBasis (k+1) B ∧
      B.card ^ (k+1) ≤ (t + 1) ^ (k+1) * q * X ^ (k+1) := by
  obtain ⟨v, B, hv, hB, h⟩ := repair H hg hx hm hh
  let e := (ZMod.chineseRemainder hc).symm
  refine ⟨(A ∪ B).image e, ?_, ?_⟩
  · intro x
    have H' (z : ZMod q × ZMod M) : Reaches k (A ∪ B) z := by
      by_cases hz : z.1 ∈ H
      · exact (h z.1 hz z.2).mono subset_union_right
      · exact (hreach z.1 hz z.2).mono subset_union_left
    obtain ⟨a, ha, he⟩ := H' (e.symm x)
    let p : Fin (k+1) ≃ Pos k := (Fintype.equivFinOfCardEq (by simp [Pos])).symm
    refine ⟨fun i => e (a (p i)), fun i => mem_image_of_mem e (ha _), ?_⟩
    rw [← map_sum, Equiv.sum_comp p a, he, RingEquiv.apply_symm_apply]
  · have hsize : ((A ∪ B).image e).card ≤ (u + v) * X := by
      rw [add_mul]
      exact card_image_le.trans ((card_union_le _ _).trans (Nat.add_le_add hA hB))
    apply le_trans (Nat.pow_le_pow_left hsize (k+1))
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (add_budget ht hu hv)

end TruthMines.Results.FixedOrderBases
