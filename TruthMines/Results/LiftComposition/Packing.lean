module

public import TruthMines.Results.LiftComposition.Exchange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Split a block into lanes, one for each group of opposite ports. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.LiftComposition

open Finset TruthMines.Core TruthMines.Core.InformationTheory
open scoped Classical InnerProductSpace

namespace Grid

variable {I R : Type} [Fintype I] {q : ℕ}

abbrev Cell (I : Type) := I × I
abbrev Word (R : Type) := Vertex R → Letter R
abbrev Width (I : Type) [Fintype I] (q : ℕ) := Fintype.card I * q
abbrev Raw (I R : Type) [Fintype I] (q : ℕ) := Layout (I × R) (Bits (Width I q))
abbrev Aux (I R : Type) [Fintype I] (q : ℕ) :=
  (Bool × Part (I × R) × Part (I × R)) → Bits (Width I q)
abbrev Packed (I R : Type) [Fintype I] (q : ℕ) := (Cell I → Word R) × Aux I R q

def lane (I : Type) [Fintype I] (q : ℕ) : I × Fin q ≃ Fin (Width I q) :=
  ((Fintype.equivFin I).prodCongr (Equiv.refl _)).trans finProdFinEquiv

/-- At a left vertex of group i, cell (i,j) uses lane j.
At a right vertex of group j it uses lane i. -/
def seat (I R : Type) : Cell I × Vertex R ≃ Vertex (I × R) × I where
  toFun
    | ((i,j),(s,false,b,x)) => ((s,false,b,i,x),j)
    | ((i,j),(s,true,b,x)) => ((s,true,b,j,x),i)
  invFun
    | ((s,false,b,i,x),j) => ((i,j),(s,false,b,x))
    | ((s,true,b,j,x),i) => ((i,j),(s,true,b,x))
  left_inv := by rintro ⟨⟨_,_⟩,_,_|_,_,_⟩ <;> rfl
  right_inv := by rintro ⟨⟨_,_|_,_,_,_⟩,_⟩ <;> rfl

def addr (q : ℕ) (c : Cell I) (v : Vertex R) (l : Fin q) :
    Site (I × R) × Fin (Width I q) :=
  (.inl (seat I R (c,v)).1, lane I q ((seat I R (c,v)).2,l))

theorem addr_inj (c c' : Cell I) (v v' : Vertex R) (l l' : Fin q) :
    addr q c v l = addr q c' v' l' ↔ c = c' ∧ v = v' ∧ l = l' := by
  have h : (seat I R (c,v)).1 = (seat I R (c',v')).1 ∧
      (seat I R (c,v)).2 = (seat I R (c',v')).2 ↔ c = c' ∧ v = v' := by
    rw [← Prod.ext_iff,(seat I R).injective.eq_iff, Prod.mk.injEq]
  simp only [addr, Prod.mk.injEq,Sum.inl.injEq,Equiv.apply_eq_iff_eq]
  rw [← and_assoc,h,and_assoc]

variable (e : Bits q ≃ Letter R)

def pack (I : Type) [Fintype I] : Raw I R q ≃ Packed I R q where
  toFun x := (fun c v => e (fun l => Function.uncurry x (addr q c v l)),
    fun z => x (.inr z))
  invFun w
    | .inr z => w.2 z
    | .inl a => fun k =>
      let p := (lane I q).symm k
      let t := (seat I R).symm (a,p.1)
      e.symm (w.1 t.1 t.2) p.2
  left_inv := by
    intro x
    funext a k
    cases a with
    | inr => rfl
    | inl a =>
      obtain ⟨⟨i,l⟩,rfl⟩ := (lane I q).surjective k
      simp [addr]
  right_inv := by
    intro w
    apply Prod.ext
    · funext c v
      simp [addr]
    rfl

theorem address (x : Raw I R q) (c : Cell I) (v : Vertex R) (l : Fin q) :
    Function.uncurry x (addr q c v l) = e.symm ((pack e I x).1 c v) l := by
  simp [pack]

def turn (c : Cell I) (a b : Vertex R) (w : Packed I R q) : Packed I R q :=
  (Function.update w.1 c (w.1 c ∘ Equiv.swap a b), w.2)

theorem twice (c : Cell I) (a b : Vertex R) :
    Function.Involutive (turn (q := q) c a b) := by
  intro x
  have h (g : Word R) : (g ∘ Equiv.swap a b) ∘ Equiv.swap a b = g := by
    funext v
    simp
  simp [turn,Function.update_idem,h]

def perm (c : Cell I) (a b : Vertex R) (x : Raw I R q) :=
  (pack e I).symm (turn c a b (pack e I x))

theorem involution (c : Cell I) (a b : Vertex R) :
    Function.Involutive (perm e c a b) := by
  intro x
  simp [perm,twice c a b (pack e I x)]

end Grid

end TruthMines.Results.LiftComposition
