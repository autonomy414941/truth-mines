module

public import TruthMines.Results.TriangularCapacity.Recursion
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases

/-!
# Three-dimensional templates

The low alphabet consists of eight vectors and one exceptional letter.
A short piece has two ordinary sides of size two and one singleton side.
It will be extended in that last direction using other blocks.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical
open TruthMines.Results.TriangularCapacity
namespace TruthMines.Results.CycleSeparation

abbrev D := Fin 3
abbrev V := ZMod 2 × ZMod 2 × ZMod 2
abbrev Small := Option V
abbrev Joint := Option (Bool × V)
abbrev Word (X : Type) := D → X
abbrev Brick (X : Type) := Box D X

def tri {X : Type} (x y z : X) (i : D) : X :=
  if i = 0 then x else if i = 1 then y else z

theorem tri_eta {X : Type} (w : Word X) : tri (w 0) (w 1) (w 2) = w := by
  funext i
  fin_cases i <;> rfl

theorem sum_tri {G : Type} [AddCommMonoid G] (p : Word G) :
    ∑ i, p i = p 0 + p 1 + p 2 := by
  simp [Fin.sum_univ_succ, add_assoc]

theorem cardV : Fintype.card V = 8 := by simp [V, ZMod.card]

theorem twiceV (x : V) : x+x = 0 := by
  have h : ∀ a : ZMod 2, a+a = 0 := by decide
  exact Prod.ext (h _) (Prod.ext (h _) (h _))

def AtMostOne {X : Type} (w : Word (Option X)) : Prop :=
  ∀ i j, w i = none → w j = none → i = j

def Plain {X : Type} (w : Word (Option X)) : Prop := ∀ i, w i ≠ none

def Center (w : Word Small) : Prop :=
  (∃ i, w i ≠ none) ∧ (Plain w → ∑ i, (w i).getD 0 ≠ 0)

def Normal (w : Word Small) : Prop := Center w ∧ AtMostOne w

def inside (w : Word Small) : Word Joint :=
  fun i => (w i).map (fun v => (false,v))

def outside (v : V) : Joint := some (true,v)

def Combined (w : Word Joint) : Prop :=
  (∃ u, Normal u ∧ w = inside u) ∨
    (∃ x y z, w = tri (some (false,x)) (outside y) (some (false,z)))

structure Supply {X : Type} (P : Region D X) (n : ℕ) where
  box : Fin n → Brick X
  fits : ∀ i w, P (point (box i) w)
  sep : ∀ i j w z, point (box i) w = point (box j) z → i = j ∧ w = z

def pair {X : Type} (x y : X) (b : Bool) : X := if b then y else x

theorem pair_inj {X : Type} {x y : X} (h : x ≠ y) : Function.Injective (pair x y) := by
  rintro (_|_) (_|_) e <;> first | rfl | exact (h e).elim | exact (h e.symm).elim

structure Strip where
  order : D ≃ D
  x : V
  y : V
  y' : Small
  z : V
  z' : V
  hy : some y ≠ y'
  hz : z ≠ z'

def Strip.tip (r : Strip) : Brick Small := fun i =>
  tri (fun _ => some r.x) (pair (some r.y) r.y') (pair (some r.z) (some r.z')) (r.order.symm i)

structure Design where
  cubes : Supply Center 34
  strip : Fin 96 → Strip
  tips : ∀ i w, Center (point (strip i).tip w)
  separate : ∀ i j w z, point (strip i).tip w = point (strip j).tip z → i = j
  apart : ∀ i j w z, point (cubes.box i) w ≠ point (strip j).tip z

def unitV : V := (1,0,0)

def reserved (star : Bool) : Brick Joint :=
  tri (pair (some (false,0)) (some (false,unitV)))
    (pair (outside 0) (if star then none else outside unitV))
    (pair (some (false,0)) (some (false,unitV)))

def Remains (star : Bool) (w : Word Joint) : Prop :=
  Combined w ∧ ∀ z, w ≠ point (reserved star) z

end TruthMines.Results.CycleSeparation
