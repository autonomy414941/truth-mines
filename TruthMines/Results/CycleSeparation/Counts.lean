module

public import TruthMines.Results.CycleSeparation.Border
import Mathlib.Tactic.Ring

/-! # Counting the blocks that do not participate in an exchange -/

@[expose] public noncomputable section

open Finset
open scoped Classical
open TruthMines.Results.TriangularCapacity
namespace TruthMines.Results.CycleSeparation

abbrev LeftOver {X Y : Type} (f : X → Y) := {y : Y // ¬∃ x, f x = y}

theorem left_count {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y) [Fintype (LeftOver f)]
    (inj : Function.Injective f) :
    Fintype.card (LeftOver f) + Fintype.card X = Fintype.card Y := by
  let g : X → {y : Y // ∃ x, f x = y} := fun x => ⟨f x,x,rfl⟩
  have b : Function.Bijective g := by
    refine ⟨fun _ _ h => inj (congrArg Subtype.val h), ?_⟩
    rintro ⟨y,x,rfl⟩
    exact ⟨x,rfl⟩
  have l := Fintype.card_subtype_le (fun y => ∃ x, f x = y)
  rw [Fintype.card_of_bijective b]
  exact (Fintype.card_subtype_compl (fun y => ∃ x, f x = y) ▸ Nat.sub_add_cancel l)

variable {G I : Type} [AddCommGroup G]

abbrev ZeroBlock (G : Type) [AddCommGroup G] := {p : Word G // tot p = 0}

def complete (s x y : G) : Word G := tri x y (s-(x+y))

theorem complete_tot (s x y : G) : tot (complete s x y) = s := by
  rw [tot,sum_tri]
  simp [complete,tri]

theorem complete_unique (p : Word G) (s : G) (h : tot p = s) :
    complete s (p 0) (p 1) = p := by
  rw [tot,sum_tri] at h
  simp only [complete, ← h, add_sub_cancel_left,tri_eta]

theorem zero_count [Fintype G] :
    Fintype.card (ZeroBlock G) = Fintype.card G ^ 2 := by
  let g : G × G → ZeroBlock G := fun xy => ⟨complete 0 xy.1 xy.2, complete_tot _ _ _⟩
  have b : Function.Bijective g := by
    refine ⟨fun x y h => ?_,fun p => ⟨(p.val 0,p.val 1),Subtype.ext (complete_unique _ _ p.property)⟩⟩
    exact Prod.ext (congrFun (congrArg Subtype.val h) 0) (congrFun (congrArg Subtype.val h) 1)
  rw [← Fintype.card_of_bijective b,Fintype.card_prod,pow_two]

namespace Plan

variable (a : Plan G I) (d : Design)

abbrev Side := {p : Word G // ∃ j, tot p = a.step j}

theorem side_count [Fintype G] [Fintype I] :
    Fintype.card a.Side = Fintype.card (Job I) * Fintype.card G ^ 2 := by
  let g : Job I × G × G → a.Side := fun z =>
    ⟨complete (a.step z.1) z.2.1 z.2.2, z.1, complete_tot _ _ _⟩
  have b : Function.Bijective g := by
    refine ⟨?_,?_⟩
    · rintro ⟨j,x,y⟩ ⟨k,u,v⟩ e
      have h := congrArg Subtype.val e
      refine Prod.ext (a.inj ?_) (Prod.ext (congrFun h 0) (congrFun h 1))
      have ht := congrArg tot h
      simpa only [g,complete_tot] using ht
    · rintro ⟨p,j,hj⟩
      exact ⟨(j,p 0,p 1),Subtype.ext (complete_unique _ _ hj)⟩
  rw [← Fintype.card_of_bijective b,Fintype.card_prod,Fintype.card_prod G G,pow_two]

def zeros : G × Option (Job I) → ZeroBlock G
  | (b,none) => ⟨a.base b,a.total _⟩
  | (b,some j) => ⟨a.finalBlock d b j,a.ftot _ _ _⟩

def sides (u : G × Job I) : a.Side :=
  ⟨a.middle d u.1 u.2,u.2,a.mtot _ _ _⟩

theorem zeros_inj : Function.Injective (a.zeros d) := by
  rintro ⟨b,_|j⟩ ⟨c,_|k⟩ e <;> have h := congrArg Subtype.val e
  · exact Prod.ext (a.unique 0 (congrFun h 0)) rfl
  · exact (a.end_ne d c b k h.symm).elim
  · exact (a.end_ne d b c j h).elim
  · obtain ⟨bc,jk⟩ := a.end_eq d (b := b) (c := c) (j := j) (k := k) h
    rw [bc,jk]

theorem sides_inj : Function.Injective (a.sides d) := by
  intro x y e
  have h := a.mid_eq d (b := x.1) (c := y.1) (j := x.2) (k := y.2)
    (congrArg Subtype.val e)
  exact Prod.ext h.1 h.2

end Plan

end TruthMines.Results.CycleSeparation
