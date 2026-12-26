module

public import TruthMines.Results.GraphSpectrum.Basic
import Mathlib.Basic.Finite.Set

/-!
# Finite targets of a sum or product

Factor the comparison to a finite graph through the same operation on
finite targets of the individual operands. Only existence of maps is
required, without any commuting diagram.
-/

@[expose] public noncomputable section

open scoped Classical

namespace TruthMines.Results.GraphSpectrum.Graph

variable {G H A B C : Graph}

private def imageGraph (C : Graph) (s : Set C.V) : Graph :=
  ⟨s, ⟨fun x y => C.D.Adj x.1 y.1, ⟨fun _ _ h => C.D.symm.symm _ _ h⟩,
    ⟨fun x => C.D.loopless.irrefl x.1⟩⟩⟩

theorem join_factor (c : C.Small) (p : (G.join H).Maps C) :
    ∃ A B : Graph, A.Small ∧ B.Small ∧ G.Maps A ∧ H.Maps B ∧ (A.join B).Maps C := by
  obtain ⟨f, hf⟩ := p
  let L : G.V → C.V := fun x => f (.inl x)
  let R : H.V → C.V := fun y => f (.inr y)
  let A := imageGraph C (Set.range L)
  let B := imageGraph C (Set.range R)
  have : Finite C.V := c
  refine ⟨A, B, inferInstanceAs (Finite (Set.range L)),
    inferInstanceAs (Finite (Set.range R)),
    ⟨fun x => ⟨L x, x, rfl⟩, fun x y h => hf (x := .inl x) (y := .inl y) h⟩,
    ⟨fun x => ⟨R x, x, rfl⟩, fun x y h => hf (x := .inr x) (y := .inr y) h⟩,
    Sum.elim Subtype.val Subtype.val, ?_⟩
  rintro (a|a) (b|b) h
  · exact h
  · change C.D.Adj a.val b.val
    obtain ⟨x, hx⟩ := a.property
    obtain ⟨y, hy⟩ := b.property
    rw [← hx, ← hy]
    exact hf (x := .inl x) (y := .inr y) trivial
  · change C.D.Adj a.val b.val
    obtain ⟨x, hx⟩ := a.property
    obtain ⟨y, hy⟩ := b.property
    rw [← hx, ← hy]
    exact hf (x := .inr x) (y := .inl y) trivial
  · exact h

/-- An image set (row or column) with an auxiliary tag. The tag is
a finite colouring, keeping the relation irreflexive even for empty rows. -/
private def rows (A C : Graph) (r : G.V → A.V × Set C.V) : Graph where
  V := Set.range r
  D := {
    Adj := fun x y => A.D.Adj x.val.1 y.val.1 ∧
      ∀ a ∈ x.val.2, ∀ b ∈ y.val.2, C.D.Adj a b
    symm := ⟨fun _ _ h => ⟨h.1.symm, fun a ha b hb => (h.2 b hb a ha).symm⟩⟩
    loopless := ⟨fun x h => A.D.loopless.irrefl x.val.1 h.1⟩ }

private theorem rows_small (a : A.Small) (c : C.Small) (r : G.V → A.V × Set C.V) :
    (rows A C r).Small := by
  have : Finite A.V := a
  have : Finite C.V := c
  exact inferInstanceAs (Finite (Set.range r))

/-- The row of `x` and the column of `y` always intersect, at the
colour of `(x,y)`. Choosing an intersection colour for every pair
works, since adjacent rows (or columns) are completely joined. -/
theorem prod_factor (g : G.Eligible) (h : H.Eligible) (c : C.Small)
    (p : (G.prod H).Maps C) :
    ∃ A B : Graph, A.Small ∧ B.Small ∧ G.Maps A ∧ H.Maps B ∧ (A.prod B).Maps C := by
  obtain ⟨A, a, l, hl⟩ := g.target
  obtain ⟨B, b, r, hr⟩ := h.target
  obtain ⟨f, hf⟩ := p
  let L : G.V → A.V × Set C.V := fun x => (l x, Set.range fun y => f (x,y))
  let R : H.V → B.V × Set C.V := fun y => (r y, Set.range fun x => f (x,y))
  let X := rows A C L
  let Y := rows B C R
  have meet (u : X.V) (v : Y.V) : ∃ z, z ∈ u.val.2 ∧ z ∈ v.val.2 := by
    obtain ⟨x, hx⟩ := u.property
    obtain ⟨y, hy⟩ := v.property
    rw [← hx, ← hy]
    exact ⟨f (x,y), ⟨y, rfl⟩, x, rfl⟩
  choose t ht using meet
  refine ⟨X, Y, rows_small a c L, rows_small b c R, ⟨fun x => ⟨L x, x, rfl⟩, ?_⟩,
    ⟨fun y => ⟨R y, y, rfl⟩, ?_⟩, fun z => t z.1 z.2, ?_⟩
  · intro x x' e
    refine ⟨hl e, ?_⟩
    rintro _ ⟨y, rfl⟩ _ ⟨y', rfl⟩
    exact hf (x := (x,y)) (y := (x',y')) (Or.inl e)
  · intro y y' e
    refine ⟨hr e, ?_⟩
    rintro _ ⟨x, rfl⟩ _ ⟨x', rfl⟩
    exact hf (x := (x,y)) (y := (x',y')) (Or.inr e)
  · rintro ⟨u, v⟩ ⟨u', v'⟩ (e|e)
    · exact e.2 _ (ht u v).1 _ (ht u' v').1
    · exact e.2 _ (ht u v).2 _ (ht u' v').2

end TruthMines.Results.GraphSpectrum.Graph
