module

public import TruthMines.Results.AffineTriples.Defect

/-! # Removing the diagonal and attaining the interval lower bound -/

@[expose] public section

open Finset
open scoped Classical

namespace TruthMines.Results.AffineTriples

theorem hits_copies (X : ISet) : hits X X X 0 = (copies X : ℝ) + wt X := by
  let S := (X ×ˢ X).filter (fun (x,y) => x + 3*(y-x) ∈ X)
  have he : (triples X X X 0).card = S.card := by
    refine card_nbij' (fun (x,y,z) => (x,y)) (fun (x,y) => (x,y,x+3*(y-x))) ?_ ?_ ?_ ?_
    · rintro ⟨x,y,z⟩ h
      obtain ⟨a,b,c,h⟩ := mem_triples.mp h
      exact mem_filter.mpr ⟨mem_product.mpr ⟨a,b⟩,by
        change x+3*(y-x) ∈ X
        rwa [show x+3*(y-x) = z by omega]⟩
    · rintro ⟨x,y⟩ h
      obtain ⟨h,c⟩ := mem_filter.mp h
      obtain ⟨a,b⟩ := mem_product.mp h
      exact mem_triples.mpr ⟨a,b,c,by omega⟩
    · rintro ⟨x,y,z⟩ h
      have := (mem_triples.mp h).2.2.2
      change (x,y,x+3*(y-x)) = (x,y,z)
      rw [show x+3*(y-x)=z by omega]
    · rintro ⟨x,y⟩ _; rfl
  have hc : (S.filter fun p => p.1 ≠ p.2).card = copies X := by
    unfold copies
    congr 1
    ext ⟨x,y⟩
    simp only [S,mem_filter]
    tauto
  have hd : (S.filter fun p => ¬p.1 ≠ p.2).card = X.card := by
    refine card_nbij' Prod.fst (fun x => (x,x)) ?_ ?_ ?_ ?_
    · rintro ⟨x,y⟩ h
      exact (mem_product.mp (mem_filter.mp (mem_filter.mp h).1).1).1
    · intro x hx
      simp [S,show x ∈ X from hx]
    · rintro ⟨x,y⟩ h
      simp only [Prod.mk.injEq]
      exact ⟨trivial,not_not.mp (mem_filter.mp h).2⟩
    · intro x _; rfl
  have h := card_filter_add_card_filter_not (s := S) (fun p => p.1 ≠ p.2)
  rw [hc,hd] at h
  rw [hits,he,← h,Nat.cast_add,wt]

def segment (n : ℕ) := Finset.Ico (0:ℤ) n

@[simp] theorem card_segment (n : ℕ) : (segment n).card = n := by simp [segment,Int.card_Ico]

private theorem segment_block (n : ℕ) (r : ℤ) :
    let X := slice (segment n) 3 r
    wt X * wt X ≤ hits X (segment n) X 0 := by
  dsimp only [wt,hits]
  rw [← Nat.cast_mul,← card_product,Nat.cast_le]
  apply card_le_card_of_injOn (fun (x,z) => (x,(2*x+z)/3,z))
  · rintro ⟨x,z⟩ h
    obtain ⟨a,b⟩ := mem_product.mp h
    refine mem_triples.mpr ⟨a,?_,b,?_⟩
    all_goals
      simp only [mem_slice,segment,mem_Ico] at a b ⊢
      omega
  · rintro ⟨x,z⟩ _ ⟨a,b⟩ _ h
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨h.1,h.2.2⟩

theorem segment_lower (n : ℕ) : n^2 ≤ 3 * (copies (segment n) + n) := by
  let X := segment n
  have h : pair (bins X 1) (bins X 1) ≤ hits X X X 0 := by
    rw [equal_thirds X X X (s := 1) (Or.inl rfl)]
    exact add_le_add (add_le_add (segment_block n 0) (segment_block n 1)) (segment_block n 2)
  have hsq := trit_sq (bins X 1)
  rw [bins_tot X (Or.inl rfl)] at hsq
  have hx : wt X = n := by simp [wt,X]
  rw [hits_copies,hx] at h
  rw [hx] at hsq
  exact_mod_cast (show (n:ℝ)^2 ≤ 3*((copies X : ℝ)+n) by linarith only [hsq,h])

theorem copies_bounded (n : ℕ) :
    BddAbove {k | ∃ A : ISet, A.card = n ∧ k = copies A} := by
  refine ⟨n*n,?_⟩
  rintro k ⟨X,rfl,rfl⟩
  exact (card_filter_le _ _).trans (card_product _ _).le

theorem attain (n : ℕ) : ∃ X : ISet, X.card = n ∧ extremal n = copies X :=
  Nat.sSup_mem (s := {k | ∃ X : ISet, X.card = n ∧ k = copies X}) ⟨_,segment n,card_segment n,rfl⟩ (copies_bounded n)

theorem extremal_lower (n : ℕ) : n^2 ≤ 3*(extremal n + n) := by
  have hg : copies (segment n) ≤ extremal n :=
    le_csSup (copies_bounded n) ⟨segment n,card_segment n,rfl⟩
  exact (segment_lower n).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hg _))

end TruthMines.Results.AffineTriples
