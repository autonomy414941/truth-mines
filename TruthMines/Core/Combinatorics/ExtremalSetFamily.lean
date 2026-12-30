module

public import Mathlib.Combinatorics.SetFamily.Shatter
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Tauto

/-!
# Sections and direction edges of shattering-extremal finite families

Equality in Pajor's variant of Sauer–Shelah passes to both coordinate
sections. When the full row belongs to the family, each proper row has
a one-coordinate extension. Flipping coordinate labels preserves the
shattered sets in the stated direction. Down-compression produces the
upper endpoints of edges in a fixed direction; for a nonempty edge
family extremality persists and VC dimension strictly drops.
These are the existing finite-family arguments over Mathlib's
Finset.Shatters, shatterer, vcDim and down-compression.
-/

@[expose] public section

namespace TruthMines.Core.Combinatorics.ExtremalSetFamily

open Finset
open scoped FinsetFamily

section Sections

variable {X : Type*} [DecidableEq X] {D : Finset (Finset X)}

private theorem fixed_bit {U : Finset (Finset X)} {s : Finset X} {i : X}
    (h : U.Shatters s) (hu : (∀ t ∈ U, i ∈ t) ∨ ∀ t ∈ U, i ∉ t) : i ∉ s := by
  intro hi
  rcases hu with hu | hu
  · obtain ⟨t, ht, he⟩ := h (empty_subset _)
    have hm := mem_inter.mpr ⟨hi, hu t ht⟩
    rw [he] at hm
    exact notMem_empty _ hm
  obtain ⟨t, ht, he⟩ := h.exists_superset
  exact hu t ht (he hi)

private theorem split_card (D : Finset (Finset X)) (i : X) :
    (D.filter (fun t => i ∈ t)).shatterer.card +
    (D.filter (fun t => i ∉ t)).shatterer.card ≤ D.shatterer.card := by
  let A := D.filter (fun t => i ∈ t)
  let B := D.filter (fun t => i ∉ t)
  let U := A.shatterer ∪ B.shatterer
  let V := A.shatterer ∩ B.shatterer
  have avoid (s) (hs : s ∈ U) : i ∉ s := by
    rcases mem_union.mp hs with h | h
    · exact fixed_bit (mem_shatterer.mp h) (.inl fun _ ht => (mem_filter.mp ht).2)
    exact fixed_bit (mem_shatterer.mp h) (.inr fun _ ht => (mem_filter.mp ht).2)
  have he : (V.image (insert i)).card = V.card := by
    apply card_image_of_injOn
    intro s hs t ht h
    have ns := avoid s (mem_union.mpr (.inl (mem_inter.mp hs).1))
    have nt := avoid t (mem_union.mpr (.inl (mem_inter.mp ht).1))
    simpa [ns, nt] using congrArg (fun u : Finset X => u.erase i) h
  have hd : Disjoint U (V.image (insert i)) := by
    apply disjoint_left.mpr
    intro s hs ht
    obtain ⟨v, _, rfl⟩ := mem_image.mp ht
    exact avoid _ hs (mem_insert_self ..)
  have hU : U ⊆ D.shatterer :=
    union_subset (shatterer_mono (filter_subset _ _)) (shatterer_mono (filter_subset _ _))
  have hV : V.image (insert i) ⊆ D.shatterer := by
    intro s hs
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hs
    obtain ⟨ha, hb⟩ := mem_inter.mp hv
    apply mem_shatterer.mpr
    intro t ht
    have hsub := subset_insert_iff.mp ht
    by_cases h : i ∈ t
    · obtain ⟨u, hu, heq⟩ := mem_shatterer.mp ha hsub
      obtain ⟨hu', hi⟩ := mem_filter.mp hu
      exact ⟨u, hu', by rw [insert_inter_of_mem hi, heq, insert_erase h]⟩
    obtain ⟨u, hu, heq⟩ := mem_shatterer.mp hb hsub
    obtain ⟨hu', hi⟩ := mem_filter.mp hu
    exact ⟨u, hu', by rw [insert_inter_of_notMem hi, heq, erase_eq_of_notMem h]⟩
  have hc := card_le_card (union_subset hU hV)
  rw [card_union_of_disjoint hd, he] at hc
  change A.shatterer.card + B.shatterer.card ≤ _
  rw [← card_union_add_card_inter]
  exact hc

/-- Both sections of an extremal class at a fixed coordinate are extremal. -/
theorem fixed_sections (h : D.card = D.shatterer.card) (i : X) :
    (D.filter (fun t => i ∈ t)).card = (D.filter (fun t => i ∈ t)).shatterer.card ∧
    (D.filter (fun t => i ∉ t)).card = (D.filter (fun t => i ∉ t)).shatterer.card := by
  have h₁ := split_card D i
  have h₂ := card_filter_add_card_filter_not (s := D) fun t => i ∈ t
  have h₃ := card_le_card_shatterer (D.filter fun t => i ∈ t)
  have h₄ := card_le_card_shatterer (D.filter fun t => i ∉ t)
  omega

private def restrictRows (D : Finset (Finset X)) (s u : Finset X) :=
  D.filter fun t => s ⊆ t ∧ ∀ i ∈ u, i ∉ t

private theorem mem_restrictRows {s u v : Finset X} :
    v ∈ restrictRows D s u ↔ v ∈ D ∧ s ⊆ v ∧ ∀ i ∈ u, i ∉ v :=
  mem_filter

private theorem section_card (h : D.card = D.shatterer.card) (s u : Finset X) :
    (restrictRows D s u).card = (restrictRows D s u).shatterer.card := by
  unfold restrictRows
  induction u using Finset.induction_on with
  | empty =>
    simp only [notMem_empty, false_implies, implies_true, and_true]
    induction s using Finset.induction_on with
    | empty => simpa using h
    | @insert i t _ ih =>
      simpa only [filter_filter, insert_subset_iff, and_comm] using (fixed_sections ih i).1
  | @insert i v _ ih =>
    have e : D.filter (fun t => s ⊆ t ∧ ∀ j ∈ insert i v, j ∉ t) =
        (D.filter (fun t => s ⊆ t ∧ ∀ j ∈ v, j ∉ t)).filter (fun t => i ∉ t) := by
      ext t
      simp only [mem_filter, forall_mem_insert]
      tauto
    rw [e]
    exact (fixed_sections ih i).2

private theorem distance_one {s t : Finset X}
    (h : ({s, t} : Finset (Finset X)).card = ({s, t} : Finset (Finset X)).shatterer.card)
    (hst : s ⊂ t) : ∃ i ∉ s, insert i s = t := by
  have one (i) (hi : i ∈ t \ s) : {i} ∈ ({s, t} : Finset (Finset X)).shatterer := by
    obtain ⟨ht, hs⟩ := mem_sdiff.mp hi
    apply mem_shatterer.mpr
    intro v hv
    rcases subset_singleton_iff.mp hv with rfl | rfl
    · exact ⟨s, by simp, by simp [hs]⟩
    exact ⟨t, by simp, inter_eq_left.mpr (singleton_subset_iff.mpr ht)⟩
  obtain ⟨i, hit, his⟩ := exists_of_ssubset hst
  refine ⟨i, his, Finset.Subset.antisymm (insert_subset_iff.mpr ⟨hit, hst.1⟩) ?_⟩
  intro j hj
  by_contra hn
  have hji : j ≠ i := fun e => hn (mem_insert.mpr (.inl e))
  have hjs : j ∉ s := fun he => hn (mem_insert.mpr (.inr he))
  have sub : ({∅, {i}, {j}} : Finset (Finset X)) ⊆ ({s, t} : Finset (Finset X)).shatterer := by
    simp only [insert_subset_iff, singleton_subset_iff]
    exact ⟨mem_shatterer.mpr (shatters_empty.mpr ⟨s, by simp⟩),
      one i (mem_sdiff.mpr ⟨hit, his⟩), one j (mem_sdiff.mpr ⟨hj, hjs⟩)⟩
  have hc := card_le_card sub
  rw [← h, card_pair (Finset.ssubset_iff_subset_ne.mp hst).2] at hc
  have ne : ({i} : Finset X) ≠ {j} := by simpa using hji.symm
  rw [card_insert_of_notMem (by simp), card_pair ne] at hc
  omega

variable [Fintype X]

/-- A finite extremal family containing the full row contains a one-coordinate extension
for every proper row. -/
theorem grow_of_extremal (h : D.card = D.shatterer.card) (hu : univ ∈ D) :
    ∀ s ∈ D, s ≠ univ → ∃ x ∉ s, insert x s ∈ D := by
  intro s hs hn
  obtain ⟨t, ht, hm⟩ := exists_min_image (D.filter fun t => s ⊂ t) Finset.card
    ⟨univ, mem_filter.mpr ⟨hu, ssubset_univ_iff.mpr hn⟩⟩
  obtain ⟨htD, hst⟩ := mem_filter.mp ht
  let u := tᶜ
  have he : restrictRows D s u = {s, t} := by
    ext v
    have eq : (∀ i ∈ u, i ∉ v) ↔ v ⊆ t := by
      simp only [u, mem_compl]
      exact ⟨fun h' i hi => by_contra fun hn' => h' i hn' hi, fun h' i hn' hv => hn' (h' hv)⟩
    rw [mem_restrictRows, eq, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hv, hv', hv''⟩
      by_cases sv : s = v
      · exact .inl sv.symm
      exact .inr (eq_of_subset_of_card_le hv'' (hm v (mem_filter.mpr
        ⟨hv, Finset.ssubset_iff_subset_ne.mpr ⟨hv', sv⟩⟩)))
    rintro (rfl | rfl)
    · exact ⟨hs, Subset.rfl, hst.1⟩
    exact ⟨htD, hst.1, Subset.rfl⟩
  have hc := section_card h s u
  rw [he] at hc
  obtain ⟨i, hi, heq⟩ := distance_one hc hst
  exact ⟨i, hi, heq.symm ▸ htD⟩

/-- Flipping the labels at a fixed set of coordinates preserves shattering. -/
theorem unflip {X : Type*} [DecidableEq X] {D : Finset (Finset X)}
    {s F : Finset X} (h : (D.image (symmDiff F)).Shatters s) :
    D.Shatters s := by
  intro t ht
  obtain ⟨v, hv, he⟩ := h (inter_subset_left (s₁ := s) (s₂ := symmDiff F t))
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
  refine ⟨u, hu, ?_⟩
  ext i
  have hc : i ∈ s ∩ symmDiff F u ↔ i ∈ s ∩ symmDiff F t := by rw [he]
  have hi : i ∈ t → i ∈ s := fun him => ht him
  simp only [mem_inter, mem_symmDiff] at hc ⊢
  tauto

end Sections

section DirectionEdges

variable {X : Type*} [DecidableEq X] {D : Finset (Finset X)} {i : X}

def edges (i : X) (D : Finset (Finset X)) : Finset (Finset X) :=
  (𝓓 i D).filter fun s => i ∈ s

theorem mem_edges {s : Finset X} : s ∈ edges i D ↔ i ∈ s ∧ s ∈ D ∧ s.erase i ∈ D := by
  rw [edges, mem_filter, Down.mem_compression]
  constructor
  · rintro ⟨h, hi⟩
    rw [insert_eq_of_mem hi] at h
    exact ⟨hi, h.resolve_right fun he => he.1 he.2⟩
  exact fun h => ⟨.inl h.2, h.1⟩

/-- Down-compression does not lose shattered sets in the equality case of Pajor's bound. -/
theorem shatterer_down_compression_eq (h : D.card = D.shatterer.card) (i : X) :
    (𝓓 i D).shatterer = D.shatterer := by
  refine eq_of_subset_of_card_le (shatterer_compress_subset_shatterer i D) ?_
  rw [← h, ← Down.card_compression i D]
  exact card_le_card_shatterer _

/-- Down-compression preserves extremality. -/
theorem extremal_down_compression (h : D.card = D.shatterer.card) (i : X) :
    (𝓓 i D).card = (𝓓 i D).shatterer.card := by
  rw [Down.card_compression, shatterer_down_compression_eq h i, h]

/-- If a coordinate varies in an extremal family, there is an edge in that direction. -/
theorem edges_nonempty (h : D.card = D.shatterer.card) {x y : Finset X}
    (hx : x ∈ D) (hy : y ∈ D) (hi : i ∈ x) (hj : i ∉ y) : (edges i D).Nonempty := by
  have hs : {i} ∈ (𝓓 i D).shatterer := by
    rw [shatterer_down_compression_eq h i, mem_shatterer]
    intro t ht
    rcases subset_singleton_iff.mp ht with rfl | rfl
    · exact ⟨y, hy, by simp [hj]⟩
    exact ⟨x, hx, by simp [hi]⟩
  obtain ⟨w, hw, hwi⟩ := (mem_shatterer.mp hs).exists_superset
  exact ⟨w, mem_filter.mpr ⟨hw, singleton_subset_iff.mp hwi⟩⟩

theorem extremal_edges (h : D.card = D.shatterer.card) (i : X) :
    (edges i D).card = (edges i D).shatterer.card :=
  (fixed_sections (extremal_down_compression h i) i).1

private theorem lift {s : Finset X} (h : (edges i D).Shatters s) :
    i ∉ s ∧ D.Shatters (insert i s) := by
  constructor
  · exact fixed_bit h (.inl fun u hu => (mem_edges.mp hu).1)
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

end DirectionEdges

end TruthMines.Core.Combinatorics.ExtremalSetFamily
