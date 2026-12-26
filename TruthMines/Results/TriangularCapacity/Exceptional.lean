module

public import TruthMines.Results.TriangularCapacity.Binary
public import TruthMines.Results.TriangularCapacity.Mixing
public import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Reserving one sum for each position

The extra letter is paired with an ordinary letter of bit zero on
the reserved sum layer. All other coordinates in such a box keep
their group value fixed and vary their bit.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.Results.TriangularCapacity

abbrev Alpha (G : Type) := Option (G × Bool)

variable {G A : Type} [AddCommGroup G] [Fintype A]

def value : Alpha G → G
  | none => 0
  | some (g,_) => g

def bit : Alpha G → Bool
  | none => false
  | some (_,b) => b

def total (x : A → Alpha G) := ∑ i, value (x i)

def face (c : A ↪ G) (a : A) : Region A (Alpha G) :=
  fun x => (∀ j, j ≠ a → x j ≠ none) ∧
    (x a = none ∨ (bit (x a) = false ∧ total x = c a))

def outer (c : A ↪ G) : Region A (Alpha G) := fun x => ∃ a, face c a x

theorem face_disjoint (c : A ↪ G) (i j : A) (x : A → Alpha G)
    (hi : face c i x) (hj : face c j x) : i = j := by
  by_contra e
  have a := hi.2.resolve_left (hj.1 i e)
  have b := hj.2.resolve_left (hi.1 j (Ne.symm e))
  exact e (c.injective (a.2.symm.trans b.2))

variable {k : ℕ}

def labels (c : Fin (k+1) ↪ G) (i : Fin (k+1)) (v : Fin k → G) : Fin (k+1) → G :=
  i.insertNth (α := fun _ => G) (c i - ∑ j, v j) v

def special (c : Fin (k+1) ↪ G) (i : Fin (k+1)) (v : Fin k → G) :
    Box (Fin (k+1)) (Alpha G) :=
  fun j b => if j = i ∧ b = true then none else some (labels c i v j,b)

theorem special_fits (c : Fin (k+1) ↪ G) (i : Fin (k+1))
    (v : Fin k → G) (w : Fin (k+1) → Bool) : face c i (point (special c i v) w) := by
  refine ⟨fun j e => by simp [point, special, e], ?_⟩
  cases h : w i
  · right
    constructor
    · simp [bit, point, special, h]
    unfold total
    rw [Fin.sum_univ_succAbove _ i]
    simp [value, point, special, h, Fin.succAbove_ne, labels]
  · left
    simp [point, special, h]

theorem special_sep (c : Fin (k+1) ↪ G) (i : Fin (k+1))
    (v u : Fin k → G) (w z : Fin (k+1) → Bool)
    (h : point (special c i v) w = point (special c i u) z) :
    v = u ∧ w = z := by
  have away (j : Fin k) : v j = u j ∧ w (i.succAbove j) = z (i.succAbove j) := by
    simpa [point, special, Fin.succAbove_ne, labels] using congrFun h (i.succAbove j)
  refine ⟨funext (fun j => (away j).1), ?_⟩
  funext j
  refine i.succAboveCases ?_ (fun a => (away a).2) j
  have hi := congrFun h i
  cases e : w i <;> cases f : z i <;> first | rfl | simp [point, special, e, f] at hi

theorem outer_rate [Fintype G] (c : Fin (k+1) ↪ G) :
    Rate (outer c) (((k : ℝ)+1) * (Fintype.card G : ℝ)^k) := by
  have h := mix_rates (face c) (outer c) (face_disjoint c) (fun i _ h => ⟨i,h⟩)
    (fun _ => (Fintype.card (Fin k → G) : ℝ))
    (fun i => repeated (special c i) (special_fits c i) (special_sep c i))
  simpa using h

end TruthMines.Results.TriangularCapacity
