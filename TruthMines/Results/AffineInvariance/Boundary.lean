module

public import TruthMines.Results.AffineInvariance.Moves

/-! # Outgoing points under affine permutations -/

@[expose] public section

namespace TruthMines.Results.AffineInvariance

open Finset
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {a b : ZMod p}

/-- Points that leave a set under one application of the map. -/
def outgoing (A : Finset (ZMod p)) (a b : ZMod p) :=
  A.filter fun x => a * x + b ∉ A

lemma changes_eq (A : Finset (ZMod p)) (ha : a ≠ 0) :
    changes A a b = 2 * ((outgoing A a b).card : ℝ) := by
  let B := univ.filter fun x => a * x + b ∈ A
  have hc : B.card = A.card := by
    refine card_bij' (fun x _ => affine a b ha x) (fun y _ => (affine a b ha).symm y)
      (fun x h => (mem_filter.mp h).2) (fun y h => mem_filter.mpr ⟨mem_univ _, ?_⟩)
      (fun x _ => Equiv.symm_apply_apply _ x) (fun y _ => Equiv.apply_symm_apply _ y)
    change affine a b ha ((affine a b ha).symm y) ∈ A
    rwa [Equiv.apply_symm_apply]
  have h₁ : outgoing A a b = A \ B := by ext; simp [outgoing, B]
  have h₂ : (univ.filter fun x => ¬(x ∈ A ↔ a * x + b ∈ A)) = A \ B ∪ B \ A := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_sdiff, B]
    tauto
  have h₃ : Disjoint (A \ B) (B \ A) := by
    exact disjoint_left.mpr fun x hx hy => (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
  have h₄ : (A \ B).card = (B \ A).card := by
    have e := card_sdiff_add_card_inter B A
    rw [inter_comm, hc] at e
    exact Nat.add_right_cancel ((card_sdiff_add_card_inter A B).trans e.symm)
  unfold changes
  rw [h₂, card_union_of_disjoint h₃, h₁, h₄, Nat.cast_add, two_mul]

lemma outgoing_union (A B : Finset (ZMod p)) (a b : ZMod p) :
    (outgoing (A ∪ B) a b).card ≤ (outgoing A a b).card + (outgoing B a b).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro x hx
  obtain ⟨h, hn⟩ := mem_filter.mp hx
  rcases mem_union.mp h with h | h
  · exact mem_union_left _ (mem_filter.mpr ⟨h, fun he => hn (mem_union_left _ he)⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨h, fun he => hn (mem_union_right _ he)⟩)

lemma outgoing_trim {A B : Finset (ZMod p)} (h : B ⊆ A) (ha : a ≠ 0) :
    (outgoing B a b).card ≤ (outgoing A a b).card + (A \ B).card := by
  have he : outgoing B a b ⊆ outgoing A a b ∪ (A \ B).image (affine a b ha).symm := by
    intro x hx
    obtain ⟨hx, hn⟩ := mem_filter.mp hx
    by_cases ht : a * x + b ∈ A
    · exact mem_union_right _ (mem_image.mpr
        ⟨affine a b ha x, mem_sdiff.mpr ⟨ht, hn⟩, Equiv.symm_apply_apply _ x⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨h hx, ht⟩)
  exact (card_le_card he).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

end TruthMines.Results.AffineInvariance
