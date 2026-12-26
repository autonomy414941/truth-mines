module

public import TruthMines.Results.CycleSeparation.Shapes
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Lifting low letters to a block

Fix a triple of high labels, of sum zero. One exceptional letter
erases just one label, which is recovered from the other two. On
a transversal of triples every single label determines the triple.
This lets those blocks accommodate two erasures.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical
open TruthMines.Results.TriangularCapacity
namespace TruthMines.Results.CycleSeparation

abbrev Letter (G : Type) := Option (G × V)
abbrev Room (G : Type) := Region D (Letter G)

variable {G : Type}

def place (p : Word G) (a : D) (x : Small) : Letter G := x.map (fun v => (p a, v))

def put (p : Word G) (w : Word Small) : Word (Letter G) := fun i => place p i (w i)

def localRoom (p : Word G) (P : Region D Small) : Room G :=
  fun w => ∃ u, P u ∧ w = put p u

abbrev small (p : Word G) := localRoom p Normal
abbrev large (p : Word G) := localRoom p Center
abbrev pureRoom (p : Word G) := localRoom p Plain

theorem put_inj {p q : Word G} {u v : Word Small} (e : put p u = put q v) : u = v := by
  funext i
  have h := congrFun e i
  simp only [put, place] at h
  cases hu : u i <;> cases hv : v i <;> simp [hu,hv] at h ⊢
  exact h.2

theorem put_high {p q : Word G} {u v : Word Small} (e : put p u = put q v)
    {i : D} (h : u i ≠ none) : p i = q i := by
  rw [← put_inj e] at e
  have a := congrFun e i
  simp only [put, place] at a
  cases hu : u i <;> simp [hu] at h a
  exact a

theorem pure_unique {p q : Word G} {P : Region D Small} {w : Word (Letter G)}
    (hp : pureRoom p w) (hq : localRoom q P w) : p = q := by
  obtain ⟨u,h,rfl⟩ := hp
  obtain ⟨v,_,e⟩ := hq
  exact funext fun i => put_high e (h i)

variable [AddCommGroup G]

def tot (p : Word G) := ∑ i, p i

theorem unique_normal {p q : Word G} (h : tot p = tot q)
    {P : Region D Small} {w : Word (Letter G)} (hp : small p w) (hq : localRoom q P w) :
    p = q := by
  obtain ⟨u,hu,rfl⟩ := hp
  obtain ⟨v,_,e⟩ := hq
  funext i
  by_cases a : u i = none
  · have eq : ∑ j ∈ univ.erase i, p j = ∑ j ∈ univ.erase i, q j := by
      exact sum_congr rfl fun j hj => put_high e
        (fun b => (mem_erase.mp hj).1 (hu.2 j i b a))
    unfold tot at h
    rw [← add_sum_erase _ p (mem_univ i), ← add_sum_erase _ q (mem_univ i),eq] at h
    exact add_right_cancel h
  exact put_high e a

omit [AddCommGroup G] in
theorem unique_special {f : G → Word G} (inj : ∀ i, Function.Injective fun b => f b i)
    {b c : G} {w : Word (Letter G)} (hp : large (f b) w) (hq : large (f c) w) :
    b = c := by
  obtain ⟨u,⟨⟨i,hi⟩,_⟩,rfl⟩ := hp
  obtain ⟨v,_,e⟩ := hq
  exact inj i (put_high e hi)

end TruthMines.Results.CycleSeparation
