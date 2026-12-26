module

public import Mathlib.Combinatorics.SetFamily.Shatter
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Passing to maximal classes in the covering problem

We retain a distinguished subset of rows to count against a cover.
Adding one binary concept can raise VC dimension by at most one.
-/

@[expose] public section

namespace TruthMines.Results.ExtremalCover

open Finset

variable {Y : Type} [DecidableEq Y]

private theorem insert_vc (C : Finset (Finset Y)) (y : Finset Y) :
    (insert y C).vcDim ≤ C.vcDim + 1 := by
  apply Finset.sup_le
  intro s hs
  have sh := mem_shatterer.mp hs
  rcases s.eq_empty_or_nonempty with h | ⟨i, hi⟩
  · simp [h]
  have h' : C.Shatters (s.erase i) := by
    intro t ht
    have ns : i ∉ t := fun he => notMem_erase i s (ht he)
    have ts := ht.trans (erase_subset i s)
    by_cases hiy : i ∈ y
    · obtain ⟨u, hu, he⟩ := sh ts
      have ne : u ≠ y := by
        rintro rfl
        exact ns (he ▸ mem_inter.mpr ⟨hi,hiy⟩)
      refine ⟨u, (mem_insert.mp hu).resolve_left ne, ?_⟩
      rw [← inter_eq_left.mpr (erase_subset i s), inter_assoc, he, inter_eq_right.mpr ht]
    obtain ⟨u, hu, he⟩ := sh (insert_subset_iff.mpr ⟨hi,ts⟩)
    have ne : u ≠ y := by
      rintro rfl
      exact hiy (mem_inter.mp (he.symm ▸ mem_insert_self i t)).2
    refine ⟨u, (mem_insert.mp hu).resolve_left ne, ?_⟩
    rw [← inter_eq_left.mpr (erase_subset i s), inter_assoc, he]
    ext x
    by_cases e : x = i
    · subst x
      simp [ns]
    simp only [mem_inter, mem_insert, e, false_or, and_iff_right_of_imp (fun hx => ht hx)]
  rw [← card_erase_add_one hi]
  exact Nat.succ_le_succ h'.card_le_vcDim

theorem maximal_three [Fintype Y] (hy : 3 ≤ Fintype.card Y)
    {H : Finset (Finset Y)} (h : H.vcDim ≤ 3) :
    ∃ C : Finset (Finset Y), H ⊆ C ∧ C.vcDim = 3 ∧ ∀ D, C ⊂ D → 3 < D.vcDim := by
  classical
  let T := univ.filter fun D : Finset (Finset Y) => H ⊆ D ∧ D.vcDim ≤ 3
  obtain ⟨C, hc, best⟩ := T.exists_max_image card
    ⟨H, mem_filter.mpr ⟨mem_univ _, Subset.rfl, h⟩⟩
  obtain ⟨_, sub, vc⟩ := mem_filter.mp hc
  have mx (D) (he : C ⊂ D) : 3 < D.vcDim := by
    by_contra! hle
    exact (card_lt_card he).not_ge (best D
      (mem_filter.mpr ⟨mem_univ _, sub.trans he.1, hle⟩))
  refine ⟨C, sub, le_antisymm vc ?_, mx⟩
  by_cases full : ∀ y, y ∈ C
  · have hh := (shatters_univ.mpr (eq_univ_of_forall full)).card_le_vcDim
    rw [card_univ] at hh
    exact hy.trans hh
  obtain ⟨y, hy'⟩ := not_forall.mp full
  exact Nat.le_of_succ_le_succ ((mx _ (ssubset_insert hy')).trans_le (insert_vc C y))

theorem cover_bound {p a : ℕ} (hp : 0 < p) {H C : Finset (Finset Y)}
    (hs : H ⊆ C) (hc : H.card = p * p) (F : Finset (Finset (Finset Y)))
    (cov : C ⊆ F.biUnion id) (small : ∀ D ∈ F, (H ∩ D).card < a * p) :
    p ≤ F.card * a := by
  have he : H = F.biUnion (fun D => H ∩ D) := by
    exact (inter_eq_left.mpr (hs.trans cov)).symm.trans (inter_biUnion H F id)
  apply Nat.le_of_mul_le_mul_right _ hp
  calc
    p * p = H.card := hc.symm
    _ = (F.biUnion (fun D => H ∩ D)).card := congrArg card he
    _ ≤ _ := card_biUnion_le
    _ ≤ F.card • (a * p) := sum_le_card_nsmul _ _ _ fun D hd => (small D hd).le
    _ = _ := by rw [Nat.mul_assoc]; rfl

end TruthMines.Results.ExtremalCover
