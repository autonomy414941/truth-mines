module

public import TruthMines.Results.NonpartitionableBall.Intervals

/-!
# Counting interval bottoms by their sets of colors

On each shattered set of colors all binary faces occur. Subtract
the counts for proper subsets. Exactly one interval bottom has each
shattered color set, leaving none for the other color sets.
-/

@[expose] public section

namespace TruthMines.Results.NonpartitionableBall

open Finset

open AmpleObstruction

variable {X : Type} [DecidableEq X] {C : Finset (Finset X)} {r : Finset X → Finset X}

private theorem Exact.multiplicity (h : Exact C r) (s : Finset X) (hs : C.Shatters s) :
    (C.filter fun x => r x = s).card = 1 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    let f := fun t => (C.filter fun x => r x = t).card
    have hc : ∑ t ∈ s.powerset, f t = ∑ _t ∈ s.powerset, (1 : ℕ) := by
      unfold f
      rw [sum_card_fiberwise_eq_card_filter, h.count hs]
      simp
    have hm : s ∈ s.powerset := mem_powerset.mpr Subset.rfl
    rw [← sum_erase_add _ _ hm, ← sum_erase_add _ (fun _ => (1 : ℕ)) hm] at hc
    have he : ∑ t ∈ s.powerset.erase s, f t = ∑ _t ∈ s.powerset.erase s, (1 : ℕ) := by
      refine sum_congr rfl ?_
      intro t ht
      obtain ⟨hne, ht⟩ := mem_erase.mp ht
      exact ih t (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp ht, hne⟩)
        (hs.mono_right (mem_powerset.mp ht))
    rw [he] at hc
    exact Nat.add_left_cancel hc

theorem Exact.represents (h : Exact C r) (hc : C.card = C.shatterer.card) :
    Represents C r := by
  have hsub : C.shatterer ⊆ C.image r := by
    intro s hs
    have hn := h.multiplicity s (mem_shatterer.mp hs)
    obtain ⟨x, hx⟩ := card_pos.mp (hn.symm ▸ Nat.zero_lt_one :
      0 < (C.filter fun x => r x = s).card)
    exact mem_image.mpr ⟨x, mem_filter.mp hx⟩
  have he := eq_of_subset_of_card_le hsub (card_image_le.trans hc.le)
  have hi : Set.InjOn r C := card_image_iff.mp (he.symm ▸ hc.symm)
  refine ⟨?_, fun _ hx _ hy hn => h.separates hx hy hn⟩
  rw [he]
  exact ⟨fun x hx => mem_image.mpr ⟨x, hx, rfl⟩, hi, fun _ hy => mem_image.mp hy⟩

theorem Partitionable.representation [Fintype X] (h : Partitionable (generated univ C))
    (hc : C.card = C.shatterer.card) : ∃ r, Represents C r := by
  obtain ⟨r, hr⟩ := Partitionable.exact h
  exact ⟨r, hr.represents hc⟩

end TruthMines.Results.NonpartitionableBall
