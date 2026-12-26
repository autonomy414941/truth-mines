module

public import TruthMines.Results.HerzogComparison.Tiling
public import Mathlib.Data.Finset.Card

/-!
# Removing principal filters from intervals

Deleting a principal filter loses at most one unit at the top. The
same bound works for a family of filters if no original top lies in
more than one. We also use the one-filter bound repeatedly to lift
a partition through the full-block map.
-/

@[expose] public section

namespace TruthMines.Results.HerzogComparison

open Finset

variable {V : Type} {K : Set (Finset V)} {r : ℕ}

private theorem cut_box (B a b : Finset V) (hab : a ⊆ b) (hb : r + 1 ≤ b.card) :
    Tiled r {t ∈ box a b | ¬ B ⊆ t} := by
  classical
  induction B using Finset.induction_on generalizing a with
  | empty =>
    rw [show {t ∈ box a b | ¬ (∅ : Finset V) ⊆ t} = ∅ by ext; simp]
    exact .empty
  | @insert z B hz ih =>
    by_cases h : z ∈ b
    · by_cases ha : z ∈ a
      · rw [show {t ∈ box a b | ¬ insert z B ⊆ t} = {t ∈ box a b | ¬ B ⊆ t} by
          ext t
          simp only [Set.mem_ofPred, insert_subset_iff]
          exact and_congr_right fun ht => by rw [and_iff_right (ht.1 ha)]]
        exact ih a hab
      rw [show {t ∈ box a b | ¬ insert z B ⊆ t} =
          box a (b.erase z) ∪ {t ∈ box (insert z a) b | ¬ B ⊆ t} by
        ext t
        simp only [box, Set.mem_ofPred, Set.mem_union, insert_subset_iff, subset_erase]
        tauto]
      refine .join (.tile _ _ (subset_erase.mpr ⟨hab, ha⟩) ?_)
        (ih _ (insert_subset_iff.mpr ⟨h,hab⟩)) ?_
      · rw [card_erase_of_mem h]
        omega
      exact fun _ ht hu => notMem_erase _ _ (ht.2 (hu.1.1 (mem_insert_self ..)))
    rw [show {t ∈ box a b | ¬ insert z B ⊆ t} = box a b by
      ext t
      exact ⟨fun hh => hh.1, fun ht => ⟨ht, fun hc => h (ht.2 (hc (mem_insert_self ..)))⟩⟩]
    exact .tile _ _ hab (by omega)

theorem Tiled.remove (h : Tiled (r + 1) K) (B : Finset V) :
    Tiled r {t ∈ K | ¬ B ⊆ t} := by
  induction h with
  | empty =>
    rw [show {t ∈ (∅ : Set (Finset V)) | ¬ B ⊆ t} = ∅ by ext; simp]
    exact .empty
  | tile a b hab hb => exact cut_box B a b hab hb
  | @join A D _ _ hd ih jh =>
    rw [show {t ∈ A ∪ D | ¬ B ⊆ t} =
        {t ∈ A | ¬ B ⊆ t} ∪ {t ∈ D | ¬ B ⊆ t} by ext; simp [or_and_right]]
    exact .join ih jh (fun t a b => hd t a.1 b.1)

/-- The index set can be very large. Only one deletion per interval
is necessary when the filters do not meet inside the family. -/
theorem Tiled.remove_separated {I : Type} (h : Tiled (r + 1) K) (B : I → Finset V)
    (sep : ∀ t ∈ K, ∀ i j, B i ⊆ t → B j ⊆ t → i = j) :
    Tiled r {t ∈ K | ∀ i, ¬ B i ⊆ t} := by
  induction h with
  | empty =>
    rw [show {t ∈ (∅ : Set (Finset V)) | ∀ i, ¬ B i ⊆ t} = ∅ by ext; simp]
    exact .empty
  | tile a b hab hb =>
    by_cases hp : ∃ i, B i ⊆ b
    · obtain ⟨i, hi⟩ := hp
      rw [show {t ∈ box a b | ∀ j, ¬ B j ⊆ t} = {t ∈ box a b | ¬ B i ⊆ t} by
        ext t
        refine ⟨fun h => ⟨h.1, h.2 i⟩, fun h => ⟨h.1, fun j hj => ?_⟩⟩
        have he := sep b ⟨hab, Subset.rfl⟩ j i (hj.trans h.1.2) hi
        exact h.2 (he ▸ hj)]
      exact cut_box _ _ _ hab hb
    rw [show {t ∈ box a b | ∀ i, ¬ B i ⊆ t} = box a b by
      ext t
      exact ⟨fun h => h.1, fun h => ⟨h, fun i hi => hp ⟨i, hi.trans h.2⟩⟩⟩]
    exact .tile _ _ hab (by omega)
  | @join A D _ _ hd ih jh =>
    rw [show {t ∈ A ∪ D | ∀ i, ¬ B i ⊆ t} =
        {t ∈ A | ∀ i, ¬ B i ⊆ t} ∪ {t ∈ D | ∀ i, ¬ B i ⊆ t} by ext; simp [or_and_right]]
    exact .join (ih fun t ht => sep t (.inl ht)) (jh fun t ht => sep t (.inr ht))
      (fun t a b => hd t a.1 b.1)

end TruthMines.Results.HerzogComparison
