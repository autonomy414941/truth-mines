-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.OneQuery.Program

/-!
# Cardinality bounds for product tapes
-/

@[expose] public section
namespace TruthMines.Results.OneQuery
noncomputable section

open Classical Finset

variable {α β : Type} [Fintype α] [Fintype β] {a b : ℕ} {s t : α → Prop}

theorem Count.mono (h : ∀ x, s x → t x) : Count s ≤ Count t :=
  Finset.card_le_card (by
    intro i hi
    obtain ⟨u,v⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨u,h _ v⟩)

theorem Count.total : Count (fun _ : α => True) = Fintype.card α := by
  simp [Count]

theorem Count.split (s : α → Prop) : Count s + Count (fun x => ¬s x) = Fintype.card α :=
  by
    have h := (card_filter_add_card_filter_not (s := univ) s).trans card_univ
    unfold Count
    refine Eq.trans ?_ h
    congr 2
    ext x
    simp

theorem Count.or_le (s t : α → Prop) : Count (fun x => s x ∨ t x) ≤ Count s + Count t := by
  unfold Count
  refine le_trans ?_ (card_union_le _ _)
  apply card_le_card
  intro x h
  simpa using h

theorem Rare.mono (h : Rare a s) (g : ∀ x, t x → s x) : Rare a t :=
  (Nat.mul_le_mul_left a (Count.mono g)).trans h

theorem Rare.weaken (h : Rare a s) (g : b ≤ a) : Rare b s :=
  (Nat.mul_le_mul_right _ g).trans h

theorem Rare.union (h : Rare (2*a) s) (g : Rare (2*a) t) : Rare a (fun x => s x ∨ t x) := by
  have u := Nat.mul_le_mul_left a (Count.or_le s t)
  rw [Nat.mul_add] at u
  unfold Rare at *
  rw [Nat.mul_assoc] at h g
  omega

theorem Rare.avoid [Nonempty α] (h : Rare a s) (ha : 1 < a) : ∃ x, ¬s x := by
  by_contra! he
  have e : Count s = Fintype.card α := by
    rw [show s = fun _ => True by ext x; exact iff_true_intro (he x),Count.total]
  unfold Rare at h
  rw [e] at h
  have k := Nat.mul_le_mul_right (Fintype.card α) (show 2 ≤ a from ha)
  have := Fintype.card_pos (α := α)
  omega

theorem Rare.never (h : ∀ x, ¬s x) : Rare a s := by
  simp [Rare,Count,h]

theorem Count.rect (s : α → Prop) (t : β → Prop) :
    Count (fun x : α × β => s x.1 ∧ t x.2) = Count s * Count t := by
  unfold Count
  rw [← card_product]
  congr 1
  ext x
  simp

theorem Rare.first (h : Rare a s) : Rare a (fun y : α × β => s y.1) := by
  have u := Count.rect s (fun _ : β => True)
  simp only [and_true, Count.total] at u
  unfold Rare
  rw [u,Fintype.card_prod,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ h

theorem Rare.second (h : Rare a s) : Rare a (fun y : β × α => s y.2) := by
  have u := Count.rect (fun _ : β => True) s
  simp only [true_and, Count.total] at u
  unfold Rare
  rw [u,Fintype.card_prod,Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ h

end
end TruthMines.Results.OneQuery
