module

public import TruthMines.Results.FixedOrderBases.Tests

/-! # Assigning the original labels to competing representations -/

@[expose] public section

open Finset TruthMines.Results.CyclicTripleBasis
open scoped Classical

namespace TruthMines.Results.FixedOrderBases

abbrev Band (T : Type) (h : ℕ) := {s : Finset T // s.card = h}

variable {T G : Type} {h : ℕ}

lemma card_band [Fintype T] : Fintype.card (Band T h) = (Fintype.card T).choose h :=
  Fintype.card_finset_len h

namespace Band

variable (p : Band T h)

noncomputable def enum : Fin h ≃ p.val :=
  (Fintype.equivFinOfCardEq (α := p.val) ((Fintype.card_coe _).trans p.2)).symm

noncomputable def labels : Fin h ↪ T := p.enum.toEmbedding.trans (Function.Embedding.subtype _)

lemma label_mem (i : Fin h) : p.labels i ∈ p.val := (p.enum i).property

lemma label_onto (l : T) (hl : l ∈ p.val) : ∃ i, p.labels i = l :=
  ⟨p.enum.symm ⟨l, hl⟩, congrArg Subtype.val (p.enum.apply_symm_apply ⟨l, hl⟩)⟩

lemma sum_labels [AddCommMonoid G] (g : T → G) :
    ∑ i, g (p.labels i) = ∑ l ∈ p.val, g l :=
  (Equiv.sum_comp p.enum (fun l => g l.val)).trans (sum_coe_sort p.val g)

def shift [AddCommGroup G] : (T → G) →+ G where
  toFun t := ∑ x ∈ p.val, t x
  map_zero' := by simp
  map_add' _ _ := by simp [sum_add_distrib]

noncomputable def impulse [AddCommGroup G] (l : T) (x : G) : T → G :=
  fun i => if l = i then x else 0

lemma shift_impulse [AddCommGroup G] (l : T) (x : G) :
    p.shift (impulse l x) = if l ∈ p.val then x else 0 :=
  sum_ite_eq _ l (fun _ => x)

lemma distinguish {p q : Band T h} (h : p ≠ q) : ∃ l ∈ p.val, l ∉ q.val := by
  apply not_subset.mp
  exact fun hs => h (Subtype.ext (eq_of_subset_of_card_le hs (by rw [p.2, q.2])))

variable (a : T → Band T h)

noncomputable def used := p.val.image a
noncomputable def fixed (q : Band T h) := p.val.filter fun l => a l = q
noncomputable def partners (q : Band T h) := q.val \ p.fixed a q

def Valid : Prop := ∀ l ∈ p.val, l ∈ (a l).val

lemma fixed_subset (ha : p.Valid a) (q : Band T h) : p.fixed a q ⊆ q.val := by
  intro l hl
  obtain ⟨hl, he⟩ := mem_filter.mp hl
  rw [← he]
  exact ha l hl

lemma fixed_card (ha : p.Valid a) (q : Band T h) :
    (p.partners a q).card + (p.fixed a q).card = h :=
  (card_sdiff_add_card_eq_card (p.fixed_subset a ha q)).trans q.property

theorem critical_partners [Fintype T] (ha : p.Valid a) (hm : 2 ≤ (p.used a).card) :
    ∃ S : Finset (p.used a), Critical h (fun i : S => p.partners a i.val.val) := by
  let I := p.used a
  let P (i : I) := p.partners a i
  apply critical_subfamily P
  · simpa using hm
  · rw [Fintype.card_coe]
    exact card_image_le.trans p.property.le
  · intro i
    have hc := p.fixed_card a ha i
    have hn : (p.fixed a i).Nonempty := by
      obtain ⟨l, hl, he⟩ := mem_image.mp i.property
      exact ⟨l, mem_filter.mpr ⟨hl, he⟩⟩
    have := card_pos.mpr hn
    unfold P
    omega
  · have he (i : I) : wt h P i = (p.fixed a i).card := by
      have := p.fixed_card a ha i
      unfold wt P
      omega
    simp_rw [he]
    rw [sum_coe_sort I (fun i => (p.fixed a i).card)]
    unfold fixed I used
    rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem (fun l hl => mem_image_of_mem a hl)]
    exact p.property.ge

end Band

end TruthMines.Results.FixedOrderBases
