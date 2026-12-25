module

public import TruthMines.Results.LatticeSandglass.Relation

/-!
# Reading messages from joins and meets

The join keeps a label specifying the word and the meet keeps
a label specifying the position. It suffices to show these labels
survive. This avoids computing any other concepts in the lattice.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.LatticeSandglass

open Finset Concept
open scoped Classical

variable {n : ℕ}

theorem join_label (i : Word n) (j : Pos n) :
    Sum.inr (i,color i j) ∈ (a i ⊔ b j).intent := by
  rw [intent_sup]
  refine ⟨(a_intent ..).mpr rfl,?_⟩
  rw [← (b j).upperPolar_extent]
  intro x hx
  rw [b_extent] at hx
  rcases x with u|⟨j',l⟩
  · exact False.elim hx
  have he : j' = j := hx
  subst j'
  exact Or.inr rfl

theorem meet_label (i : Word n) (j : Pos n) :
    Sum.inr (j,color i j) ∈ (a i ⊓ b j).extent := by
  rw [extent_inf]
  refine ⟨?_,(b_extent ..).mpr rfl⟩
  rw [← (a i).lowerPolar_intent]
  intro y hy
  rw [a_intent] at hy
  rcases y with v|⟨i',k⟩
  · exact False.elim hy
  have he : i = i' := hy
  subst i'
  exact Or.inl rfl

theorem recovers (n : ℕ) : Recovers (first n) (second n) := by
  intro x hx y hy x' hx' y' hy'
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  obtain ⟨i',_,rfl⟩ := mem_image.mp hx'
  obtain ⟨j',_,rfl⟩ := mem_image.mp hy'
  constructor
  · intro he
    have hh := join_label i j
    rw [he,intent_sup] at hh
    have hi : i' = i := (a_intent ..).mp hh.1
    exact congrArg a hi.symm
  intro he
  have hh := meet_label i j
  rw [he,extent_inf] at hh
  have hj : j = j' := (b_extent ..).mp hh.2
  exact congrArg b hj


end TruthMines.Results.LatticeSandglass
