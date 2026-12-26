module

public import TruthMines.Results.TriangularCapacity.Layers
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Equiv.Basic

/-!
# Boxes on two sum layers of a binary vector space

If the sum layers differ by h, toggle h separately in every position.
Each orbit is a box. Choose its initial point in the first layer
using representatives in every position except the first.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.Results.TriangularCapacity

variable {G : Type} [AddCommGroup G]

def move (h x : G) (b : Bool) : G := if b then x+h else x

theorem move_sep {h x : G} (ne : h ≠ 0) : Function.Injective (move h x) := by
  rintro (_|_) (_|_) e <;> simp [move, ne, eq_comm (a := x)] at *

variable [Fintype G]

theorem transversal (char : ∀ a : G, a+a = 0) (h : G) (ne : h ≠ 0) :
    ∃ r : Fin (Fintype.card G / 2) → G,
      ∀ i j b c, move h (r i) b = move h (r j) c → i = j ∧ b = c := by
  let f := Fintype.equivFin G
  let p := fun x => f x < f (x+h)
  have no (x : G) : f x ≠ f (x+h) := f.injective.ne (by simpa using ne)
  have swap (x : G) : p x ↔ ¬p (x+h) := by
    unfold p
    rw [add_assoc, char, add_zero, not_lt]
    exact lt_iff_le_and_ne.trans (and_iff_left (no x))
  have card : Fintype.card {x // p x} = Fintype.card G / 2 := by
    have e : {x // p x} ≃ {x // ¬p x} := (Equiv.addRight h).subtypeEquiv swap
    have he := Fintype.card_congr e
    rw [Fintype.card_subtype_compl] at he
    have le := Fintype.card_subtype_le p
    omega
  let e := (Fintype.equivFinOfCardEq card).symm
  refine ⟨fun i => (e i).val, ?_⟩
  have diff (i j) : (e i).val ≠ (e j).val + h := by
    intro he
    exact (swap _).mp (e j).property (he ▸ (e i).property)
  rintro i j (_|_) (_|_) eq
  · exact ⟨e.injective (Subtype.ext eq), rfl⟩
  · exact (diff i j eq).elim
  · exact (diff j i eq.symm).elim
  · exact ⟨e.injective (Subtype.ext (add_right_cancel eq)), rfl⟩

def rep (char : ∀ a : G, a+a = 0) (h : G) : Fin (Fintype.card G / 2) → G :=
  if ne : h ≠ 0 then (transversal char h ne).choose else fun _ => 0

variable {k : ℕ}

abbrev Orbits (G : Type) [Fintype G] (k : ℕ) := Fin k → Fin (Fintype.card G / 2)

def start (char : ∀ a : G, a+a = 0) (s h : G) (i : Orbits G k) : Fin (k+1) → G :=
  Fin.cons (s - ∑ j, rep char h (i j)) (fun j => rep char h (i j))

def orbit (char : ∀ a : G, a+a = 0) (s h : G) (i : Orbits G k) : Box (Fin (k+1)) G :=
  fun j => move h (start char s h i j)

theorem orbit_sep (char : ∀ a : G, a+a = 0) (s h : G) (ne : h ≠ 0)
    (i j : Orbits G k) (w z : Fin (k+1) → Bool)
    (e : point (orbit char s h i) w = point (orbit char s h j) z) :
    i = j ∧ w = z := by
  have ij : i = j := by
    funext t
    apply ((transversal char h ne).choose_spec (i t) (j t) (w t.succ) (z t.succ) ?_).1
    simpa [point, orbit, start, rep, ne] using congrFun e t.succ
  subst j
  exact ⟨rfl, funext fun a => move_sep ne (congrFun e a)⟩

theorem orbit_sum (char : ∀ a : G, a+a = 0) (s h : G) (i : Orbits G k)
    (w : Fin (k+1) → Bool) :
    (∑ j, orbit char s h i j (w j)) = s ∨ (∑ j, orbit char s h i j (w j)) = s+h := by
  have flip (u : Finset (Fin (k+1))) :
      (∑ j ∈ u, if w j then h else 0) = 0 ∨ (∑ j ∈ u, if w j then h else 0) = h := by
    induction u using Finset.induction_on with
    | empty => simp
    | @insert j u nj ih =>
      rw [sum_insert nj]
      rcases ih with p|p <;> cases a : w j <;> simp [p, char]
  have orig : (∑ j, start char s h i j) = s := by simp [start, Fin.sum_univ_succ]
  have split (j) : orbit char s h i j (w j) =
      start char s h i j + if w j then h else 0 := by cases e : w j <;> simp [orbit, move]
  simp_rw [split]
  rw [sum_add_distrib, orig]
  rcases flip univ with p|p <;> simp [p]

end TruthMines.Results.TriangularCapacity
