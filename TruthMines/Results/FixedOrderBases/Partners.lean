module

public import TruthMines.Results.FixedOrderBases.Statement

/-! # Minimal families of competing representations

The weight of a partner set counts the original vertices already supplied
by that representation. A family becomes critical when its common
intersection and the supplied vertices together number at least h.
-/

@[expose] public section

open Finset
open scoped Classical

namespace TruthMines.Results.FixedOrderBases

variable {T I : Type} [Fintype T] [Fintype I] {h : ℕ}

noncomputable def core (P : I → Finset T) (s : Finset I) : Finset T :=
  univ.filter fun l => ∀ i ∈ s, l ∈ P i

lemma mem_core {P : I → Finset T} {s : Finset I} {l : T} :
    l ∈ core P s ↔ ∀ i ∈ s, l ∈ P i := by simp [core]

def wt (h : ℕ) (P : I → Finset T) (i : I) := h - (P i).card

structure Critical (h : ℕ) (P : I → Finset T) : Prop where
  many : 2 ≤ Fintype.card I
  bound : Fintype.card I ≤ h
  small : ∀ i, (P i).card < h
  full : h ≤ (core P univ).card + ∑ i, wt h P i
  proper : ∀ s : Finset I, 2 ≤ s.card → s.card < Fintype.card I →
    (core P s).card + ∑ i ∈ s, wt h P i < h

/-- Only one critical subfamily needs to be tested. -/
theorem critical_subfamily (P : I → Finset T) (hm : 2 ≤ Fintype.card I)
    (hb : Fintype.card I ≤ h) (hs : ∀ i, (P i).card < h) (hw : h ≤ ∑ i, wt h P i) :
    ∃ s : Finset I, Critical h (fun i : s => P i) := by
  let S := (univ : Finset (Finset I)).filter fun s =>
    2 ≤ s.card ∧ h ≤ (core P s).card + ∑ i ∈ s, wt h P i
  have hu : univ ∈ S := mem_filter.mpr ⟨mem_univ _, by rw [card_univ]; exact ⟨hm, by omega⟩⟩
  obtain ⟨s, hs', hmin⟩ := exists_min_image S Finset.card ⟨_, hu⟩
  obtain ⟨hm', hw'⟩ := (mem_filter.mp hs').2
  let Q : s → Finset T := fun i => P i
  have he (r : Finset s) :
      (core Q r).card + ∑ i ∈ r, wt h Q i =
      (core P (r.image Subtype.val)).card + ∑ i ∈ r.image Subtype.val, wt h P i := by
    have heq : core Q r = core P (r.image Subtype.val) := by
      ext l
      simp [mem_core, Q]
    rw [heq, sum_image Subtype.val_injective.injOn]
    rfl
  refine ⟨s, (by simpa using hm'), (by simpa using (card_le_univ s).trans hb), fun i => hs i, ?_, ?_⟩
  · rw [he]
    simpa using hw'
  · intro r hr hr'
    rw [he]
    by_contra! hle
    have hc := card_image_of_injective r (Subtype.val_injective (p := fun i => i ∈ s))
    have ht := hmin _ (mem_filter.mpr ⟨mem_univ _, hc.symm ▸ hr, hle⟩)
    rw [Fintype.card_coe] at hr'
    omega

/-- The only critical two-member family with no spare unit has union of size h. -/
theorem critical_cases {P : I → Finset T} (hp : Critical h P) :
    (2 < Fintype.card I ∨ h < (core P univ).card + ∑ i, wt h P i) ∨
    ∃ i j, i ≠ j ∧ (univ : Finset I) = {i, j} ∧ (P i ∪ P j).card = h := by
  by_cases hstrong : 2 < Fintype.card I ∨ h < (core P univ).card + ∑ i, wt h P i
  · exact Or.inl hstrong
  push Not at hstrong
  have hfull := hp.full
  have hc : (univ : Finset I).card = 2 := by rw [card_univ]; exact hstrong.1.antisymm hp.many
  obtain ⟨i, j, hij, he⟩ := card_eq_two.mp hc
  refine Or.inr ⟨i, j, hij, he, ?_⟩
  have he' : core P univ = P i ∩ P j := by ext; simp [mem_core, he]
  have hw := hstrong.2
  rw [he', he, sum_pair hij] at hw hfull
  unfold wt at hw hfull
  have := card_union_add_card_inter (P i) (P j)
  have := hp.small i
  have := hp.small j
  omega

end TruthMines.Results.FixedOrderBases
