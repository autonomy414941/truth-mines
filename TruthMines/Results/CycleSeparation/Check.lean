module

public import TruthMines.Results.CycleSeparation.Shapes
public import TruthMines.Results.TriangularPacking.CheckTiles

/-!
# Verifying finite lists of boxes

Use the endpoint separation test from the packing problem. Here we
also test the available region, and for the central design allow a
second list in which one side is a singleton.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical
open TruthMines.Results.TriangularCapacity
namespace TruthMines.Results.CycleSeparation

open TruthMines.Results.TriangularPacking.Tile

namespace Check

def vector (x : ℕ) : V :=
  ((x % 2 : ℕ), ((x / 2) % 2 : ℕ), ((x / 4) % 2 : ℕ))

def dec (x : Fin 9) : Small :=
  if x.val = 8 then none else some (vector x.val)

def joint (x : Fin 17) : Joint :=
  if x.val = 8 then none
  else if x.val < 8 then some (false,vector x.val)
  else outside (vector (x.val-9))

theorem dec_inj : Function.Injective dec := by
  intro x y
  exact (by decide +kernel : ∀ a b, dec a = dec b → a = b) _ _

theorem joint_inj : Function.Injective joint := by
  intro x y
  exact (by decide +kernel : ∀ a b, joint a = joint b → a = b) _ _

variable {X : Type} {n : ℕ}

def toBrick (f : Fin n → X) (p : Row n) : Brick X :=
  tri (f ∘ side p.1) (f ∘ side p.2.1) (f ∘ side p.2.2)

private theorem side_apart {s t : Edge n} (h : apart s t) (b c : Bool) :
    side s b ≠ side t c := by
  simp [apart] at h
  cases b <;> cases c <;> simp [side, h]

theorem disjoint {f : Fin n → X} (hf : Function.Injective f) {p q : Row n}
    (h : separated p q) (w z : Word Bool) :
    point (toBrick f p) w ≠ point (toBrick f q) z := by
  intro e
  simp only [separated, Bool.or_eq_true] at h
  rcases h with (h|h)|h
  · exact side_apart h (w 0) (z 0) (hf (congrFun e 0))
  · exact side_apart h (w 1) (z 1) (hf (congrFun e 1))
  · exact side_apart h (w 2) (z 2) (hf (congrFun e 2))

def checkAll (g : X → X → X → Bool) (f : Fin n → X) (p : Row n) : Bool :=
  [false, true].all fun i => [false, true].all fun j => [false, true].all fun k =>
    g (f (side p.1 i)) (f (side p.2.1 j)) (f (side p.2.2 k))

theorem check_all {P : Region D X} {g : X → X → X → Bool} {f : Fin n → X}
    (hg : ∀ x y z, g x y z → P (tri x y z)) {p : Row n} (hp : checkAll g f p) (w : Word Bool) :
    P (point (toBrick f p) w) := by
  have mem : ∀ a : Bool, a ∈ [false,true] := by decide
  simp only [checkAll, List.all_eq_true] at hp
  rw [← tri_eta (point (toBrick f p) w)]
  exact hg _ _ _ (hp (w 0) (mem _) (w 1) (mem _) (w 2) (mem _))

def full (r : Row n) : Bool := good r.1 && good r.2.1 && good r.2.2

private theorem side_inj {p : Edge n} (h : good p) : Function.Injective (side p) := by
  simp [good] at h
  rintro (_|_) (_|_) e <;> simp_all [side, Ne.symm h]

def boxes {f : Fin n → X} (hf : Function.Injective f)
    (l : List (Row n)) (h : l.all full)
    (sep : l.Pairwise (fun p q => separated p q = true))
    {P : Region D X} (fit : ∀ p ∈ l, ∀ w, P (point (toBrick f p) w)) :
    Supply P l.length where
  box i := toBrick f (l.get i)
  fits i := fit _ (l.get_mem i)
  sep := by
    intro i j w z eq
    rcases lt_trichotomy i j with ij|rfl|ji
    · exact (disjoint hf (List.pairwise_iff_get.mp sep i j ij) w z eq).elim
    · have hp := List.all_eq_true.mp h _ (l.get_mem i)
      simp only [full, Bool.and_eq_true] at hp
      refine ⟨rfl, funext fun a => ?_⟩
      fin_cases a
      · exact side_inj hp.1.1 (hf (congrFun eq 0))
      · exact side_inj hp.1.2 (hf (congrFun eq 1))
      · exact side_inj hp.2 (hf (congrFun eq 2))
    · exact (disjoint hf (List.pairwise_iff_get.mp sep j i ji) z w eq.symm).elim

end Check

end TruthMines.Results.CycleSeparation
