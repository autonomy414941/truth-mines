module

public import TruthMines.Results.PrescribedBases.Dilation

/-! # Keeping track of the offset of every competing representation -/

@[expose] public section

open Finset TruthMines.Results.FixedOrderBases TruthMines.Results.CyclicTripleBasis
open scoped Classical

namespace TruthMines.Results.PrescribedBases

abbrev Tag (T : Type) (h b : ℕ) := Fin b × Band T h

variable {T I : Type} {h b : ℕ}

namespace Mix

variable (p : Band T h) (a : T → Tag T h b)

noncomputable def used := p.val.image a
noncomputable def fixed (i : Tag T h b) := p.val.filter fun l => a l = i
noncomputable def partners (i : Tag T h b) := i.2.val \ fixed p a i
def Valid := ∀ l ∈ p.val, l ∈ (a l).2.val

lemma fixed_subset {p : Band T h} {a : T → Tag T h b} (ha : Valid p a) (i : Tag T h b) :
    fixed p a i ⊆ i.2.val := by
  intro l hl
  obtain ⟨hl, he⟩ := mem_filter.mp hl
  rw [← he]
  exact ha l hl

theorem extract [Fintype T] {p : Band T h} {a : T → Tag T h b} (ha : Valid p a)
    (hm : 2 ≤ (used p a).card) :
    ∃ S : Finset (used p a), Critical h (fun i : S => partners p a i.val.val) := by
  let I := used p a
  let P (i : I) := partners p a i
  have hc (i : I) : (P i).card + (fixed p a i).card = h :=
    (card_sdiff_add_card_eq_card (fixed_subset ha i)).trans i.val.2.property
  apply critical_subfamily P
  · simpa using hm
  · rw [Fintype.card_coe]
    exact card_image_le.trans p.property.le
  · intro i
    have hn : (fixed p a i).Nonempty := by
      obtain ⟨l, hl, he⟩ := mem_image.mp i.property
      exact ⟨l, mem_filter.mpr ⟨hl, he⟩⟩
    exact lt_of_lt_of_eq (Nat.lt_add_of_pos_right (card_pos.mpr hn)) (hc i)
  · have he (i : I) : wt h P i = (fixed p a i).card := by
      have := hc i
      unfold wt
      omega
    simp_rw [he]
    rw [sum_coe_sort I (fun i => (fixed p a i).card)]
    unfold fixed I used
    rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem (fun l hl => mem_image_of_mem a hl)]
    exact p.property.ge

end Mix

/-- Two tags with the same label set force the critical family to be that pair. -/
theorem only_pair [Fintype T] [Fintype I] {P : I → Finset T}
    (hp : Critical h P) {i j : I} (hij : i ≠ j) (hu : (P i ∪ P j).card ≤ h) :
    ∀ a : I, a = i ∨ a = j := by
  have he : core P {i,j} = P i ∩ P j := by
    ext x
    simp [mem_core]
  have hc : ({i,j} : Finset I).card = 2 := card_pair hij
  have hs : ({i,j} : Finset I) = univ := by
    by_contra ht
    have hlt : ({i,j} : Finset I).card < Fintype.card I :=
      (card_lt_card ⟨subset_univ _, fun h => ht (Subset.antisymm (subset_univ _) h)⟩).trans_eq
        (card_univ)
    have h := hp.proper _ hc.ge hlt
    rw [he, sum_pair hij] at h
    unfold wt at h
    have := card_union_add_card_inter (P i) (P j)
    omega
  intro a
  have hh : a ∈ ({i,j} : Finset I) := hs.symm ▸ mem_univ a
  simpa using hh

lemma distinct_offsets [Fintype I] {tag : I → Tag T h b}
    (ht : Function.Injective tag) (hm : 2 ≤ Fintype.card I)
    (he : ∀ i j, (tag i).2 = (tag j).2) :
    ∃ i j, (tag i).1.val < (tag j).1.val := by
  have ha : 1 < (univ : Finset I).card := by rw [card_univ]; exact hm
  obtain ⟨i, _, j, _, hij⟩ := one_lt_card.mp ha
  have hd : (tag i).1.val ≠ (tag j).1.val := fun h =>
    hij (ht (Prod.ext (Fin.ext h) (he i j)))
  rcases hd.lt_or_gt with h | h
  · exact ⟨i, j, h⟩
  · exact ⟨j, i, h⟩

end TruthMines.Results.PrescribedBases
