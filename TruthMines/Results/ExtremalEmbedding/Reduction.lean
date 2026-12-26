module

public import TruthMines.Results.IntersectionEmbedding.Sections

/-!
# The upper endpoints of edges in a fixed direction

Down-compression preserves extremality. Its positive section at i consists
exactly of the upper endpoints of i-edges in the original family. This
section is extremal, and adjoining i lifts every shattered set.
-/

@[expose] public section

namespace TruthMines.Results.ExtremalEmbedding

open Finset IntersectionEmbedding
open scoped FinsetFamily

variable {X : Type} [DecidableEq X] {D : Finset (Finset X)} {i : X}

def edges (i : X) (D : Finset (Finset X)) : Finset (Finset X) :=
  (𝓓 i D).filter fun s => i ∈ s

theorem mem_edges {s : Finset X} : s ∈ edges i D ↔ i ∈ s ∧ s ∈ D ∧ s.erase i ∈ D := by
  rw [edges, mem_filter, Down.mem_compression]
  constructor
  · rintro ⟨h, hi⟩
    rw [insert_eq_of_mem hi] at h
    exact ⟨hi, h.resolve_right fun he => he.1 he.2⟩
  exact fun h => ⟨.inl h.2, h.1⟩

theorem extremal_edges (h : D.card = D.shatterer.card) (i : X) :
    (edges i D).card = (edges i D).shatterer.card := by
  have hc : (𝓓 i D).card = (𝓓 i D).shatterer.card := by
    refine le_antisymm (card_le_card_shatterer _) ?_
    rw [Down.card_compression, h]
    exact card_le_card (shatterer_compress_subset_shatterer i D)
  exact (fixed_sections hc i).1

private theorem lift {s : Finset X} (h : (edges i D).Shatters s) :
    i ∉ s ∧ D.Shatters (insert i s) := by
  constructor
  · intro hi
    obtain ⟨u, hu, he⟩ := h (empty_subset _)
    exact notMem_empty i (he ▸ mem_inter.mpr ⟨hi, (mem_edges.mp hu).1⟩)
  intro t ht
  obtain ⟨u, hu, he⟩ := h (subset_insert_iff.mp ht)
  obtain ⟨hi, h₁, h₂⟩ := mem_edges.mp hu
  by_cases hit : i ∈ t
  · exact ⟨u, h₁, by rw [insert_inter_of_mem hi, he, insert_erase hit]⟩
  refine ⟨u.erase i, h₂, ?_⟩
  rw [insert_inter_of_notMem (notMem_erase i u), inter_erase, he, erase_idem,
    erase_eq_of_notMem hit]

theorem vcDim_edges_lt (h : (edges i D).Nonempty) : (edges i D).vcDim < D.vcDim := by
  obtain ⟨s, hs, he⟩ := exists_mem_eq_sup (edges i D).shatterer
    ⟨∅, mem_shatterer.mpr (shatters_empty.mpr h)⟩ card
  obtain ⟨hi, hsh⟩ := lift (mem_shatterer.mp hs)
  have hc := hsh.card_le_vcDim
  rw [card_insert_of_notMem hi, ← he] at hc
  exact hc

end TruthMines.Results.ExtremalEmbedding
