module

public import TruthMines.ErasureMAC.Capacity

/-!
# A constant-output rectangle in one coordinate, uniformly in the alphabet
-/

@[expose] public section

noncomputable section

namespace TruthMines.ErasureGap

open Finset Function Real
open scoped Classical

open ErasureMAC

variable {A B C : Type}

/-- Report the common symbol, with a single erasure for all disagreements. -/
def channel (x y : C) : Option C := if x = y then some x else none

variable [Fintype C]

def sectionOf (S : Finset A) (f : A → C) (D : Finset C) := S.filter fun a ↦ f a ∈ D

theorem split_alphabet (S : Finset A) (f : A → C) :
    (∃ i : C, S.card ≤ 4*(S.filter (fun a ↦ f a = i)).card) ∨
    (∃ D : Finset C, S.card ≤ 4*(sectionOf S f D).card ∧
      4*(sectionOf S f D).card ≤ 3*S.card) := by
  by_cases h : ∃ i : C, S.card ≤ 4*(S.filter (fun a ↦ f a = i)).card
  · exact Or.inl h
  push Not at h
  right
  let V := univ.filter (fun D : Finset C ↦ S.card ≤ 2*(sectionOf S f D).card)
  have hn : V.Nonempty := ⟨univ,mem_filter.mpr ⟨mem_univ _,by simp [sectionOf]; omega⟩⟩
  obtain ⟨D,hD,hm⟩ := V.exists_min_image Finset.card hn
  have hd := (mem_filter.mp hD).2
  refine ⟨D,by omega,?_⟩
  rcases D.eq_empty_or_nonempty with he|he
  · simp [he,sectionOf]
  obtain ⟨i,hi⟩ := he
  have hh : 2*(sectionOf S f (D.erase i)).card < S.card := by
    by_contra! h'
    have hc := hm _ (mem_filter.mpr ⟨mem_univ _,h'⟩)
    exact (card_erase_lt_of_mem hi).not_ge hc
  let W := S.filter fun a ↦ f a = i
  have he : sectionOf S f D ⊆ sectionOf S f (D.erase i) ∪ W := by
    intro a ha
    simp [sectionOf,W] at ha ⊢
    tauto
  have hw : 4*W.card < S.card := h i
  have hc := (card_le_card he).trans (card_union_le _ _)
  omega

omit [Fintype C] in
theorem sizes {S U : Finset A} {T V : Finset B} (ha : S.card ≤ 4*U.card)
    (hb : T.card ≤ 2*V.card) : S.card*T.card ≤ 8*(U.card*V.card) :=
  (Nat.mul_le_mul ha hb).trans_eq (by ring)

theorem one_row (S : Finset A) (T : Finset B) (f : A → C) (g : B → C) :
    ∃ U ⊆ S, ∃ V ⊆ T, S.card*T.card ≤ 8*(U.card*V.card) ∧
      ∃ z, ∀ a ∈ U, ∀ b ∈ V, channel (f a) (g b) = z := by
  rcases split_alphabet S f with ⟨i,hi⟩|⟨D,hD,hD'⟩
  · refine ⟨S.filter (fun a ↦ f a = i),filter_subset _ _,?_⟩
    have hh := card_filter_add_card_filter_not (s := T) (fun b ↦ g b = i)
    rcases le_total T.card (2 * (T.filter fun b ↦ g b = i).card) with h|h
    · refine ⟨_,filter_subset _ _,sizes hi h,some i,?_⟩
      intro a ha b hb
      simp [channel,(mem_filter.mp ha).2,(mem_filter.mp hb).2]
    · refine ⟨_,filter_subset _ _,sizes hi
        (show T.card ≤ 2*(T.filter (fun b ↦ ¬g b=i)).card by omega),none,?_⟩
      intro a ha b hb
      simp [channel,(mem_filter.mp ha).2,Ne.symm (mem_filter.mp hb).2]
  have hh := card_filter_add_card_filter_not (s := T) (fun b ↦ g b ∈ D)
  have hu := card_filter_add_card_filter_not (s := S) (fun a ↦ f a ∈ D)
  unfold sectionOf at hD hD'
  rcases le_total T.card (2 * (T.filter fun b ↦ g b ∈ D).card) with h|h
  · refine ⟨_,filter_subset _ _,_,filter_subset _ _,sizes
      (show S.card ≤ 4*(S.filter (fun a ↦ f a ∉ D)).card by omega) h,none,?_⟩
    intro a ha b hb
    unfold channel
    exact ite_eq_right (fun (he : f a = g b) ↦ (mem_filter.mp ha).2 (he.symm ▸ (mem_filter.mp hb).2))
  · refine ⟨_,filter_subset _ _,_,filter_subset _ _,sizes hD
      (show T.card ≤ 2*(T.filter (fun b ↦ g b ∉ D)).card by omega),none,?_⟩
    intro a ha b hb
    unfold channel
    exact ite_eq_right (fun (he : f a = g b) ↦ (mem_filter.mp hb).2 (he ▸ (mem_filter.mp ha).2))

end TruthMines.ErasureGap
