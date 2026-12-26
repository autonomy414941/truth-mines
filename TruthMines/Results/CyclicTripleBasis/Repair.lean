module

public import TruthMines.Results.CyclicTripleBasis.LiftGood
public import TruthMines.Results.CyclicTripleBasis.CubeBudget

/-! # Repairing the exceptional marks

Share two low digits across all exceptional marks. Only the high digit
has to be paid for separately in each exceptional class.
-/

@[expose] public section

open Finset
open scoped Classical

namespace TruthMines.Results.CyclicTripleBasis

variable {q M : ℕ} [NeZero M]

theorem repair (H : Finset (ZMod q)) {g X : ℕ} (hg : 0 < g) (hx : H.card ≤ X)
    (hm : M ≤ g * X ^ 3) (hh : 512 * (H.card * g) ≤ q) :
    ∃ (v : ℕ) (A : Finset (ZMod q × ZMod M)), v ^ 3 ≤ q ∧ A.card ≤ v * X ∧
      ∀ s ∈ H, ∀ y, Reaches A (s,y) := by
  by_cases h : H.card = 0
  · rw [card_eq_zero.mp h]
    exact ⟨0, ∅, by simp⟩
  obtain ⟨r, a, c, hr, ha, hc, hbudget⟩ := repair_widths (Nat.pos_of_ne_zero h) hg hx hm
  let f (i : Fin a) : ZMod q × ZMod M := (0, i.val)
  let b (i : Fin a) : ZMod q × ZMod M := (0, ((a * i.val : ℕ) : ZMod M))
  let d (x : H × Fin c) : ZMod q × ZMod M := (x.1.val, ((a * a * x.2.val : ℕ) : ZMod M))
  refine ⟨4 * r, outputs f ∪ outputs b ∪ outputs d, ?_, ?_, ?_⟩
  · rw [mul_pow]
    nlinarith
  · apply le_trans (card_union_le _ _)
    apply le_trans (Nat.add_le_add (le_trans (card_union_le _ _)
      (Nat.add_le_add (card_outputs_le f) (card_outputs_le b))) (card_outputs_le d))
    simpa only [Fintype.card_fin, Fintype.card_prod, Fintype.card_coe, mul_assoc] using hbudget
  · intro s hs y
    obtain ⟨i, j, k, hk⟩ := three_digits ha ha (y.val_lt.trans_le hc)
    refine ⟨f i, mem_union_left _ (mem_union_left _ (mem_outputs.mpr ⟨i, rfl⟩)),
      b j, mem_union_left _ (mem_union_right _ (mem_outputs.mpr ⟨j, rfl⟩)),
      d (⟨s, hs⟩, k), mem_union_right _ (mem_outputs.mpr ⟨_, rfl⟩), ?_⟩
    apply Prod.ext
    · simp [f, b, d]
    · change (i.val : ZMod M) + ((a*j.val : ℕ) : ZMod M) +
        ((a*a*k.val : ℕ) : ZMod M) = y
      rw [← Nat.cast_add, ← Nat.cast_add, hk, ZMod.natCast_zmod_val]

theorem combine_covers [NeZero q] (hc : q.Coprime M) (H : Finset (ZMod q))
    {g X u t : ℕ} (ht : 0 < t) (hu : u ^ 3 ≤ t ^ 3 * q)
    (hg : 0 < g) (hx : H.card ≤ X) (hm : M ≤ g * X ^ 3) (hh : 512 * (H.card * g) ≤ q)
    (A : Finset (ZMod q × ZMod M)) (hA : A.card ≤ u * X)
    (hreach : ∀ s ∉ H, ∀ y, Reaches A (s,y)) :
    ∃ B : Finset (ZMod (q * M)), IsTripleBasis B ∧
      B.card ^ 3 ≤ (t + 1) ^ 3 * q * X ^ 3 := by
  obtain ⟨v, B, hv, hB, h⟩ := repair H hg hx hm hh
  let e := (ZMod.chineseRemainder hc).symm
  refine ⟨(A ∪ B).image e, ?_, ?_⟩
  · intro x
    have H' (z : ZMod q × ZMod M) : Reaches (A ∪ B) z := by
      by_cases hz : z.1 ∈ H
      · exact (h z.1 hz z.2).mono subset_union_right
      · exact (hreach z.1 hz z.2).mono subset_union_left
    obtain ⟨a, ha, b, hb, c, hc', he⟩ := H' (e.symm x)
    refine ⟨_, mem_image_of_mem e ha, _, mem_image_of_mem e hb, _, mem_image_of_mem e hc', ?_⟩
    rw [← map_add, ← map_add, he, RingEquiv.apply_symm_apply]
  · have hsize : ((A ∪ B).image e).card ≤ (u + v) * X := by
      rw [add_mul]
      exact card_image_le.trans ((card_union_le _ _).trans (Nat.add_le_add hA hB))
    apply le_trans (Nat.pow_le_pow_left hsize 3)
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (add_budget ht hu hv)

end TruthMines.Results.CyclicTripleBasis
