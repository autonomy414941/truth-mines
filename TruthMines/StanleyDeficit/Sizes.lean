module

public import TruthMines.StanleyDeficit.Spaces
public import TruthMines.StanleyDeficit.Counting

/-!
# Each nonfacet top costs a free variable

A free block is contained in the top of the interval. Its size, plus
one for a strict subface of a facet, is bounded by the pure rank.
-/

@[expose] public section

namespace TruthMines.StanleyDeficit

open Finset

open NonpartitionableBall

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  {K : Set (Finset V)} {P : Finset (Space (I × V))} {r : ℕ}

omit [DecidableEq V] in
private theorem face_bound (h : ∀ f, Facet K f → f.card = r)
    {s : Finset V} (hs : s ∈ K) : s.card ≤ r ∧ (s.card = r → Facet K s) := by
  classical
  let L := univ.filter fun t : Finset V => t ∈ K ∧ s ⊆ t
  obtain ⟨f, hf, hm⟩ := exists_max_image L Finset.card
    ⟨s, mem_filter.mpr ⟨mem_univ _, hs, Subset.rfl⟩⟩
  obtain ⟨hf, hsf⟩ := (mem_filter.mp hf).2
  have ht : Facet K f := by
    refine ⟨hf, fun g hg hfg => ?_⟩
    exact (eq_of_subset_of_card_le hfg
      (hm _ (mem_filter.mpr ⟨mem_univ _, hg, hsf.trans hfg⟩))).symm
  rw [← h f ht]
  exact ⟨card_le_card hsf, fun he => (eq_of_subset_of_card_le hsf he.ge).symm ▸ ht⟩

private theorem Space.sum_blocks (p : Space (I × V)) :
    ∑ i, (p.block i).card = p.free.card := by
  have hb (i : I) : (p.block i).card = (p.free.filter fun z => z.1 = i).card := by
    apply card_bij fun v _ => (i, v)
    · exact fun _ hv => mem_filter.mpr ⟨(mem_filter.mp hv).2, rfl⟩
    · exact fun _ _ _ _ h => (Prod.mk.inj h).2
    rintro ⟨j, v⟩ hx
    obtain ⟨hx, hji⟩ := mem_filter.mp hx
    change j = i at hji
    subst j
    exact ⟨v, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩
  simp_rw [hb]
  rw [sum_card_fiberwise_eq_card_filter]
  simp

open scoped Classical in
theorem Space.cost (p : Space (I × V)) (hp : p ∈ P) (h : Decomposition K P)
    (hr : ∀ f, Facet K f → f.card = r) :
    p.free.card + (univ.filter fun i => ¬Facet K (p.top i)).card ≤ Fintype.card I * r := by
  classical
  rw [← p.sum_blocks, card_filter, ← sum_add_distrib, ← card_univ, ← Nat.nsmul_eq_mul,
    ← sum_const]
  apply sum_le_sum
  intro i _
  have hb : (p.block i).card ≤ (p.top i).card := card_le_card subset_union_right
  obtain ⟨hm, he⟩ := face_bound hr (p.top_mem h hp i)
  split <;> grind

end TruthMines.StanleyDeficit
