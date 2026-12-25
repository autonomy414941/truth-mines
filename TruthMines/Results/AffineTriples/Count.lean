module

public import TruthMines.Results.AffineTriples.Statement
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Pair projections and partitions of the solution set -/

@[expose] public section

open Finset
open scoped Classical

namespace TruthMines.Results.AffineTriples

noncomputable section

abbrev ISet := Finset ℤ

/-- All estimates use real cardinalities. -/
def wt (A : ISet) : ℝ := A.card

theorem wt_nonneg (A : ISet) : 0 ≤ wt A := by unfold wt; positivity

theorem wt_pos {A : ISet} (ha : A.Nonempty) : 1 ≤ wt A := by
  unfold wt
  exact_mod_cast card_pos.mpr ha

@[simp] theorem wt_empty : wt ∅ = 0 := by simp [wt]

def triples (A B C : ISet) (d : ℤ) : Finset (ℤ × ℤ × ℤ) :=
  (A ×ˢ B ×ˢ C).filter fun (x,y,z) => 2*x + z = 3*y + d

@[simp] theorem mem_triples {A B C : ISet} {x y z d : ℤ} :
    (x,y,z) ∈ triples A B C d ↔ x ∈ A ∧ y ∈ B ∧ z ∈ C ∧ 2*x+z = 3*y+d := by
  simp [triples, and_assoc]

def hits (A B C : ISet) (d : ℤ) : ℝ := (triples A B C d).card

theorem cap_first (A B C : ISet) (d : ℤ) : hits A B C d ≤ wt A * wt B := by
  unfold hits wt
  rw [← Nat.cast_mul, ← card_product, Nat.cast_le]
  apply card_le_card_of_injOn (fun p => (p.1, p.2.1))
  · rintro ⟨x,y,z⟩ h
    obtain ⟨hx,hy,_,_⟩ := mem_triples.mp h
    exact mem_product.mpr ⟨hx,hy⟩
  · rintro ⟨x,y,z⟩ h ⟨u,v,w⟩ g he
    simp only [mem_coe, mem_triples, Prod.mk.injEq] at h g he ⊢
    omega

theorem cap_ends (A B C : ISet) (d : ℤ) : hits A B C d ≤ wt A * wt C := by
  unfold hits wt
  rw [← Nat.cast_mul, ← card_product, Nat.cast_le]
  apply card_le_card_of_injOn (fun p => (p.1, p.2.2))
  · rintro ⟨x,y,z⟩ h
    obtain ⟨hx,_,hz,_⟩ := mem_triples.mp h
    exact mem_product.mpr ⟨hx,hz⟩
  · rintro ⟨x,y,z⟩ h ⟨u,v,w⟩ g he
    simp only [mem_coe, mem_triples, Prod.mk.injEq] at h g he ⊢
    omega

theorem cap_last (A B C : ISet) (d : ℤ) : hits A B C d ≤ wt B * wt C := by
  unfold hits wt
  rw [← Nat.cast_mul, ← card_product, Nat.cast_le]
  apply card_le_card_of_injOn (fun p => p.2)
  · rintro ⟨x,y,z⟩ h
    obtain ⟨_,hy,hz,_⟩ := mem_triples.mp h
    exact mem_product.mpr ⟨hy,hz⟩
  · rintro ⟨x,y,z⟩ h ⟨u,v,w⟩ g he
    simp only [mem_coe, mem_triples, Prod.mk.injEq] at h g he ⊢
    omega

/-- A two-part disjoint partition of a finite set. -/
structure Parts (A X Y : ISet) : Prop where
  mem : ∀ i, i ∈ A ↔ i ∈ X ∨ i ∈ Y
  sep : ∀ i ∈ X, i ∉ Y

namespace Parts

variable {A X Y : ISet} (p : Parts A X Y)
include p

theorem weight : wt A = wt X + wt Y := by
  have he : A = X ∪ Y := by ext i; rw [p.mem, mem_union]
  rw [he, wt, card_union_of_disjoint (disjoint_left.mpr p.sep), Nat.cast_add]
  rfl

theorem left (B C : ISet) (d : ℤ) :
    hits A B C d = hits X B C d + hits Y B C d := by
  have he : triples A B C d = triples X B C d ∪ triples Y B C d := by
    ext ⟨x,y,z⟩
    simp only [mem_union, mem_triples, p.mem]
    tauto
  have hd : Disjoint (triples X B C d) (triples Y B C d) := by
    refine disjoint_left.mpr ?_
    rintro ⟨x,y,z⟩ h g
    exact p.sep x (mem_triples.mp h).1 (mem_triples.mp g).1
  simp only [hits, he, card_union_of_disjoint hd, Nat.cast_add]

theorem mid (B C : ISet) (d : ℤ) :
    hits B A C d = hits B X C d + hits B Y C d := by
  have he : triples B A C d = triples B X C d ∪ triples B Y C d := by
    ext ⟨x,y,z⟩
    simp only [mem_union, mem_triples, p.mem]
    tauto
  have hd : Disjoint (triples B X C d) (triples B Y C d) := by
    refine disjoint_left.mpr ?_
    rintro ⟨x,y,z⟩ h g
    exact p.sep y (mem_triples.mp h).2.1 (mem_triples.mp g).2.1
  simp only [hits, he, card_union_of_disjoint hd, Nat.cast_add]

end Parts

end

end TruthMines.Results.AffineTriples
