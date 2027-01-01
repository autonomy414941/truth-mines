module

public import TruthMines.Core.Combinatorics.GraphSpectrum.Basic
public import Mathlib.Algebra.Ring.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Sum

@[expose] public noncomputable section

open scoped Classical
namespace TruthMines.Core.Combinatorics.GraphSpectrum

/-!
## The semiring of homomorphism classes

The vertices of a graph may live in any type in universe zero.
Bundle the finiteness proof before quotienting by mutual maps.
-/

namespace FiniteGraphs

structure Obj where
  G : Graph
  small : G.Small

instance : Setoid Obj where
  r a b := a.G.Maps b.G ∧ b.G.Maps a.G
  iseqv := {
    refl := fun _ => ⟨.refl _, .refl _⟩
    symm := fun h => h.symm
    trans := fun h k => ⟨h.1.trans k.1, k.2.trans h.2⟩ }

def Q := Quotient (inferInstance : Setoid Obj)

def cl (G : Graph) (h : G.Small) : Q := ⟦⟨G, h⟩⟧

def order (a b : Q) : Prop :=
  Quotient.liftOn₂ a b (fun u v : Obj => u.G.Maps v.G) (by
    intro u v w z hw hz
    exact propext ⟨fun h => hw.2.trans (h.trans hz.1), fun h => hw.1.trans (h.trans hz.2)⟩)

theorem order_cl {G H : Graph} (g : G.Small) (h : H.Small) :
    order (cl G g) (cl H h) ↔ G.Maps H := Iff.rfl

theorem cl_eq {G H : Graph} {g : G.Small} {h : H.Small}
    (m : G.Maps H) (n : H.Maps G) : cl G g = cl H h :=
  Quotient.sound (a := (⟨G, g⟩ : Obj)) (b := (⟨H, h⟩ : Obj)) ⟨m, n⟩

theorem iso {G H : Graph} {g : G.Small} {h : H.Small} (e : G.V ≃ H.V)
    (p : ∀ a b, G.D.Adj a b ↔ H.D.Adj (e a) (e b)) :
    cl G g = cl H h := by
  refine cl_eq ⟨e, fun a b => (p a b).mp⟩ ⟨e.symm, ?_⟩
  intro a b hab
  exact (p _ _).mpr (by simpa)

instance : Zero Q := ⟨cl _ (Graph.small_clique 0)⟩
instance : One Q := ⟨cl _ (Graph.small_clique 1)⟩

instance : Add Q := ⟨Quotient.map₂
  (fun a b : Obj => (⟨a.G.join b.G, a.small.join b.small⟩ : Obj))
  (fun _ _ h _ _ k => ⟨h.1.join k.1, h.2.join k.2⟩)⟩

instance : Mul Q := ⟨Quotient.map₂
  (fun a b : Obj => (⟨a.G.prod b.G, a.small.prod b.small⟩ : Obj))
  (fun _ _ h _ _ k => ⟨h.1.prod k.1, h.2.prod k.2⟩)⟩

theorem cl_add {G H : Graph} (g : G.Small) (h : H.Small) :
    cl G g + cl H h = cl (G.join H) (g.join h) := rfl

theorem cl_mul {G H : Graph} (g : G.Small) (h : H.Small) :
    cl G g * cl H h = cl (G.prod H) (g.prod h) := rfl

theorem induction {p : Q → Prop} (x : Q) (h : ∀ G (a : G.Small), p (cl G a)) : p x :=
  Quotient.inductionOn x fun g : Obj => h g.G g.small

theorem commute_add (x y : Q) : x+y = y+x := by
  induction x using induction with | _ G g =>
  induction y using induction with | _ H h =>
  rw [cl_add, cl_add]
  apply iso (Equiv.sumComm G.V H.V)
  rintro (a|a) (b|b) <;> exact Iff.rfl

theorem commute_mul (x y : Q) : x*y = y*x := by
  induction x using induction with | _ G g =>
  induction y using induction with | _ H h =>
  rw [cl_mul, cl_mul]
  apply iso (Equiv.prodComm G.V H.V)
  exact fun _ _ => or_comm

theorem assoc_add (x y z : Q) : (x+y)+z = x+(y+z) := by
  induction x using induction with | _ G g =>
  induction y using induction with | _ H h =>
  induction z using induction with | _ K k =>
  simp only [cl_add]
  apply iso (Equiv.sumAssoc G.V H.V K.V)
  rintro ((a|a)|a) ((b|b)|b) <;> exact Iff.rfl

theorem assoc_mul (x y z : Q) : (x*y)*z = x*(y*z) := by
  induction x using induction with | _ G g =>
  induction y using induction with | _ H h =>
  induction z using induction with | _ K k =>
  simp only [cl_mul]
  apply iso (Equiv.prodAssoc G.V H.V K.V)
  exact fun _ _ => or_assoc

theorem right_dist (x y z : Q) : (x+y)*z = x*z + y*z := by
  induction x using induction with | _ G g =>
  induction y using induction with | _ H h =>
  induction z using induction with | _ K k =>
  simp only [cl_mul, cl_add]
  apply iso (Equiv.sumProdDistrib G.V H.V K.V)
  rintro ⟨a|a, u⟩ ⟨b|b, v⟩
  · exact Iff.rfl
  · exact ⟨fun _ => trivial, fun _ => Or.inl trivial⟩
  · exact ⟨fun _ => trivial, fun _ => Or.inl trivial⟩
  · exact Iff.rfl

theorem plus_zero (x : Q) : x + 0 = x := by
  induction x using induction with | _ G g =>
  change cl (G.join (Graph.clique 0)) _ = cl G g
  apply iso (Equiv.sumEmpty G.V (Fin 0))
  rintro (a|a) (b|b)
  · exact Iff.rfl
  · exact Fin.elim0 b
  · exact Fin.elim0 a
  · exact Fin.elim0 a

theorem times_one (x : Q) : 1 * x = x := by
  induction x using induction with | _ G g =>
  change cl ((Graph.clique 1).prod G) _ = cl G g
  apply iso (Equiv.uniqueProd G.V (Fin 1))
  rintro ⟨i, a⟩ ⟨j, b⟩
  change ((Graph.clique 1).D.Adj i j ∨ G.D.Adj a b) ↔ G.D.Adj a b
  exact ⟨fun h => h.resolve_left (fun e => e.ne (Subsingleton.elim (α := Fin 1) i j)), Or.inr⟩

theorem times_zero (x : Q) : 0 * x = 0 := by
  induction x using induction with | _ G g =>
  change cl ((Graph.clique 0).prod G) _ = cl (Graph.clique 0) _
  exact cl_eq ⟨fun p => p.1, fun p => Fin.elim0 p.1⟩ ⟨Fin.elim0, fun p => Fin.elim0 p⟩

theorem clique_succ (n : ℕ) :
    cl _ (Graph.small_clique (n+1)) = cl _ (Graph.small_clique n) + 1 := by
  change _ = cl ((Graph.clique n).join (Graph.clique 1)) _
  symm
  let e : Fin n ⊕ Fin 1 ≃ Fin (n+1) := Fintype.equivOfCardEq (by simp)
  apply iso e
  intro x y
  change _ ↔ e x ≠ e y
  refine Iff.trans ?_ (e.injective.ne_iff (x := x) (y := y)).symm
  rcases x with (a|a) <;> rcases y with (b|b)
  · exact ⟨fun h e' => h (Sum.inl.inj e'), fun h e' => h (congrArg Sum.inl e')⟩
  · exact ⟨fun _ => (by intro h; cases h), fun _ => trivial⟩
  · exact ⟨fun _ => (by intro h; cases h), fun _ => trivial⟩
  · exact ⟨fun h e' => h (Sum.inr.inj e'), fun h e' => h (congrArg Sum.inr e')⟩

instance : CommSemiring Q where
  add_assoc := assoc_add
  add_comm := commute_add
  add_zero := plus_zero
  zero_add x := (commute_add ..).trans (plus_zero x)
  nsmul := nsmulRec
  mul_assoc := assoc_mul
  mul_comm := commute_mul
  one_mul := times_one
  mul_one x := (commute_mul ..).trans (times_one x)
  zero_mul := times_zero
  mul_zero x := (commute_mul ..).trans (times_zero x)
  right_distrib := right_dist
  left_distrib x y z := by rw [commute_mul, right_dist, commute_mul y, commute_mul z]
  natCast n := cl _ (Graph.small_clique n)
  natCast_succ := clique_succ

theorem cl_nat (n : ℕ) : cl _ (Graph.small_clique n) = (n : Q) := rfl

end FiniteGraphs
end TruthMines.Core.Combinatorics.GraphSpectrum
