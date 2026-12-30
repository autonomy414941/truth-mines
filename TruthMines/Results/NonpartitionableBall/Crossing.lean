module

public import TruthMines.Results.NonpartitionableBall.Signed
public import TruthMines.Core.Combinatorics.ExtremalSetFamily

/-!
# Which faces belong to both halves?

Fixing any labels preserves extremality. Whenever a coordinate still
varies, down-compression detects an actual edge in that direction.
This lets us describe the entire intersection of the halves.
-/

@[expose] public section

namespace TruthMines.Results.NonpartitionableBall

open Finset

open TruthMines.Core.Combinatorics.ExtremalSetFamily

variable {X : Type} [DecidableEq X] {C : Finset (Finset X)} {s x y : Finset X} {i : X}

private theorem fixed_face (hc : C.card = C.shatterer.card) (s : Finset X)
    (u : Finset (X × Bool)) :
    (C.filter (fun z => u ⊆ signed s z)).card =
    (C.filter (fun z => u ⊆ signed s z)).shatterer.card := by
  induction u using Finset.induction_on with
  | empty => simpa using hc
  | @insert p u _ ih =>
    obtain ⟨j, b⟩ := p
    by_cases hj : j ∈ s
    · cases b
      · simpa only [filter_filter, insert_subset_iff, mem_signed, hj, true_and,
          decide_eq_false_iff_not, and_comm] using (fixed_sections ih j).2
      · simpa only [filter_filter, insert_subset_iff, mem_signed, hj, true_and,
          decide_eq_true_eq, and_comm] using (fixed_sections ih j).1
    have hz : (∅ : Finset (Finset X)).shatterer = ∅ := by
      apply eq_empty_of_forall_notMem
      intro t ht
      obtain ⟨_, hf, _⟩ := (mem_shatterer.mp ht).exists_superset
      exact notMem_empty _ hf
    simp [insert_subset_iff, hj, hz]

theorem common_faces (hc : C.card = C.shatterer.card) (s : Finset X) (i : X) :
    generated s (C.filter fun x => i ∈ x) ∩ generated s (C.filter fun x => i ∉ x) =
    generated (s.erase i) (edges i C) := by
  ext u
  constructor
  · rintro ⟨⟨x, hx, hux⟩, ⟨y, hy, huy⟩⟩
    obtain ⟨hx, hi⟩ := mem_filter.mp hx
    obtain ⟨hy, hj⟩ := mem_filter.mp hy
    obtain ⟨z, hz⟩ := edges_nonempty (fixed_face hc s u)
      (mem_filter.mpr ⟨hx, hux⟩) (mem_filter.mpr ⟨hy, huy⟩) hi hj
    obtain ⟨hi', hz, hw⟩ := mem_edges.mp hz
    refine ⟨z, mem_edges.mpr ⟨hi', (mem_filter.mp hz).1, (mem_filter.mp hw).1⟩, ?_⟩
    rintro ⟨k, b⟩ hk
    obtain ⟨hks, he⟩ := mem_signed.mp ((mem_filter.mp hz).2 hk)
    refine mem_signed.mpr ⟨mem_erase.mpr ⟨?_, hks⟩, he⟩
    rintro rfl
    have e := (mem_signed.mp (hux hk)).2.trans (mem_signed.mp (huy hk)).2.symm
    simp [hi, hj] at e
  rintro ⟨z, hz, hu⟩
  obtain ⟨hi, hz, hw⟩ := mem_edges.mp hz
  refine ⟨⟨z, mem_filter.mpr ⟨hz, hi⟩, hu.trans (signed_mono (erase_subset _ _))⟩,
    ⟨z.erase i, mem_filter.mpr ⟨hw, notMem_erase _ _⟩, ?_⟩⟩
  have he : signed (s.erase i) z = signed (s.erase i) (z.erase i) := by
    apply signed_agree
    intro k hk
    simp [(mem_erase.mp hk).1]
  rw [he] at hu
  exact hu.trans (signed_mono (erase_subset _ _))

end TruthMines.Results.NonpartitionableBall
