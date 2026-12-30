module

public import TruthMines.Results.NonpartitionableBall.Crossing

/-!
# Constructibility by splitting along a color

Induct on the row family. The two halves keep the rank and the
intersection drops exactly one color. Its row family is the set
of upper endpoints of edges crossing the split.
-/

@[expose] public section

namespace TruthMines.Results.NonpartitionableBall

open Finset

open TruthMines.Core.Combinatorics.ExtremalSetFamily

variable {X : Type} [DecidableEq X] {C : Finset (Finset X)}

private theorem divide (s : Finset X) (C : Finset (Finset X)) (i : X) :
    generated s C =
      generated s (C.filter fun x => i ∈ x) ∪ generated s (C.filter fun x => i ∉ x) := by
  ext u
  constructor
  · rintro ⟨x, hx, hu⟩
    by_cases hi : i ∈ x
    · exact .inl ⟨x, mem_filter.mpr ⟨hx, hi⟩, hu⟩
    exact .inr ⟨x, mem_filter.mpr ⟨hx, hi⟩, hu⟩
  rintro (⟨x, hx, hu⟩ | ⟨x, hx, hu⟩) <;> exact ⟨x, (mem_filter.mp hx).1, hu⟩

theorem constructible_generated (hc : C.card = C.shatterer.card) (hne : C.Nonempty)
    (s : Finset X) : Constructible s.card (generated s C) := by
  induction C using Finset.strongInductionOn generalizing s with
  | _ C ih =>
    by_cases h : ∃ i ∈ s, ∃ x ∈ C, ∃ y ∈ C, i ∈ x ∧ i ∉ y
    · obtain ⟨i, hi, x, hx, y, hy, hx', hy'⟩ := h
      have hp : (C.filter fun z => i ∈ z) ⊂ C := by
        refine ⟨filter_subset _ _, fun he => hy' (mem_filter.mp (he hy)).2⟩
      have hn : (C.filter fun z => i ∉ z) ⊂ C := by
        refine ⟨filter_subset _ _, fun he => (mem_filter.mp (he hx)).2 hx'⟩
      have he : edges i C ⊂ C := by
        constructor
        · exact fun _ hz => (mem_edges.mp hz).2.1
        exact fun ha => hy' (mem_edges.mp (ha hy)).1
      have h₀ := ih _ hp (fixed_sections hc i).1 ⟨x, mem_filter.mpr ⟨hx, hx'⟩⟩ s
      have h₁ := ih _ hn (fixed_sections hc i).2 ⟨y, mem_filter.mpr ⟨hy, hy'⟩⟩ s
      have h₂ := ih _ he (extremal_edges hc i) (edges_nonempty hc hx hy hx' hy') (s.erase i)
      have hs : s.card = (s.erase i).card + 1 := (card_erase_add_one hi).symm
      rw [divide s C i, hs]
      rw [hs] at h₀ h₁
      apply Constructible.glue h₀ h₁
      rwa [common_faces hc]
    obtain ⟨x, hx⟩ := hne
    have hu : generated s C = {t | t ⊆ signed s x} := by
      ext t
      constructor
      · rintro ⟨y, hy, ht⟩
        have hey : signed s y = signed s x := by
          apply signed_agree
          intro i hi
          exact ⟨fun hiy => by_contra fun hix => h ⟨i, hi, y, hy, x, hx, hiy, hix⟩,
            fun hix => by_contra fun hiy => h ⟨i, hi, x, hx, y, hy, hix, hiy⟩⟩
        rwa [hey] at ht
      exact fun ht => ⟨x, hx, ht⟩
    rw [hu]
    simpa only [card_signed] using Constructible.simplex (signed s x)

end TruthMines.Results.NonpartitionableBall
