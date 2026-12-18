module

public import Mathlib.Order.Concept
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Positivity

/-!
# Recovering pairs in the concept lattice of a ternary relation

Give each ordered pair of messages a color in {0,1,2}.
Each word i has a private object and each position j a private
attribute. There are also three potential join labels per i and
three potential meet labels per j.

A label (j,l) is incident with a label (i,k) precisely when at
least one of l,k equals the color of (i,j). In particular all
labels over i are incident with the label over j of that color,
and conversely.
-/

@[expose] public section

noncomputable section

namespace TruthMines.LatticeSandglass

open Finset Concept
open scoped Classical

/-- The two recovery conditions for lattices in Ahlswede and Simonyi. -/
def Recovers {L : Type*} [Lattice L] (A B : Finset L) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ∀ a' ∈ A, ∀ b' ∈ B,
    (a ⊔ b = a' ⊔ b' → a = a') ∧ (a ⊓ b = a' ⊓ b' → b = b')

/-- Size of the full sandglass with center c. -/
def sand {L : Type*} [Lattice L] [Fintype L] (c : L) : ℕ :=
  Fintype.card (Set.Iic c) * Fintype.card (Set.Ici c)

abbrev Color := Fin 3

/-- Enough copies to absorb all subsets of the position-color types. -/
def copies (n : ℕ) := 2^(n*3)

abbrev Word (n : ℕ) := (Fin n → Color) × Fin (copies n)
abbrev Pos (n : ℕ) := Fin n × Fin (copies n)
abbrev Object (n : ℕ) := Word n ⊕ (Pos n × Color)
abbrev Attribute (n : ℕ) := Pos n ⊕ (Word n × Color)

variable {n : ℕ}

def color (i : Word n) (j : Pos n) := i.1 j.1

def incidence (n : ℕ) : Object n → Attribute n → Prop
  | .inl _, .inl _ => False
  | .inl i, .inr (i',_) => i = i'
  | .inr (j,_), .inl j' => j = j'
  | .inr (j,l), .inr (i,k) => color i j = l ∨ color i j = k

/-- A finite complete lattice ordered by inclusion of extents. -/
abbrev Model (n : ℕ) := Concept (Object n) (Attribute n) (incidence n)

instance modelFintype (n : ℕ) : Fintype (Model n) :=
  Fintype.ofInjective _ Concept.extent_injective

def a (i : Word n) : Model n := ofObject (incidence n) (.inl i)

def b (j : Pos n) : Model n := ofAttribute (incidence n) (.inl j)

theorem a_intent (i : Word n) (y : Attribute n) :
    y ∈ (a i).intent ↔ incidence n (.inl i) y :=
  mem_upperPolar_singleton _

theorem b_extent (j : Pos n) (x : Object n) :
    x ∈ (b j).extent ↔ incidence n x (.inl j) :=
  mem_lowerPolar_singleton _

theorem a_inj : Function.Injective (a (n := n)) := by
  intro i i' he
  have hh : Sum.inr (i,0) ∈ (a i).intent := (a_intent ..).mpr rfl
  rw [he,a_intent] at hh
  exact Eq.symm hh

theorem b_inj : Function.Injective (b (n := n)) := by
  intro j j' he
  have hh : Sum.inr (j,0) ∈ (b j).extent := (b_extent ..).mpr rfl
  rw [he,b_extent] at hh
  exact hh

def first (n : ℕ) := univ.image (a (n := n))
def second (n : ℕ) := univ.image (b (n := n))

theorem first_card (n : ℕ) : (first n).card = 3^n * copies n := by
  rw [first,card_image_of_injective _ a_inj,card_univ]
  simp [Word,Color]

theorem second_card (n : ℕ) : (second n).card = n * copies n := by
  rw [second,card_image_of_injective _ b_inj,card_univ]
  simp [Pos]


end TruthMines.LatticeSandglass
