module

public import TruthMines.SetAgreement.Space.Decisions

/-!
# An interval factor on a complex of executions

Each generator carries a set of possible histories. A face has a
smaller set. A new coordinate may skip a step, perform it, or allow
either possibility when the local eligibility test is satisfied.
-/

@[expose] public section

namespace TruthMines.SwapWait

open Finset Function
open SetAgreement (Box Chain unitTerm boundary)
open SetAgreement.Space (Ch On pt bind twice cancel cancel_left cancel_right
  pt_bind add_bind zero_bind sum_bind sum_eval bind_bind)

variable {X Y Z : Type}

theorem bind_add {P : X → Prop} {z : Ch X} (h : On P z) (f g : X → Ch Y) :
    bind z (fun x => f x + g x) = bind z f + bind z g := h.distrib f g

def aug (d : ℕ) : ZMod 2 := if d = 0 then 1 else 0

structure Frame (X V : Type) where
  dim : X → ℕ
  view : X → Set V
  good : X → Prop
  bd : X → Ch X
  faces : ∀ x, good x → On (fun y =>
    good y ∧ dim y + 1 = dim x ∧ view y ⊆ view x) (bd x)
  square : ∀ x, good x → bind (bd x) bd = 0
  zero : ∀ x, good x → bd x (fun y => aug (dim y)) = 0

inductive Layer (X : Type)
  | low (x : X)
  | high (x : X)
  | bridge (x : X)

namespace Frame

open Layer

variable {V : Type} (F : Frame X V) (step : V → V) (go : Set V → Prop)

def down : Layer X → Ch (Layer X)
  | low x => bind (F.bd x) (fun y => pt (low y))
  | high x => bind (F.bd x) (fun y => pt (high y))
  | bridge x => pt (low x) + pt (high x) + bind (F.bd x) (fun y => pt (bridge y))

def degree : Layer X → ℕ
  | low x | high x => F.dim x
  | bridge x => F.dim x + 1

def rangeOf : Layer X → Set V
  | low x => F.view x
  | high x => step '' F.view x
  | bridge x => F.view x ∪ step '' F.view x

def legal : Layer X → Prop
  | low x => F.good x
  | high x | bridge x => F.good x ∧ go (F.view x)

def Stable (go : Set V → Prop) : Prop := ∀ {s t : Set V}, s ⊆ t → go t → go s

theorem down_faces (mon : Stable go) (x : Layer X) (h : F.legal go x) :
    On (fun y => F.legal go y ∧ F.degree y + 1 = F.degree x ∧
      F.rangeOf step y ⊆ F.rangeOf step x) (F.down x) := by
  cases x with
  | low x =>
    exact (F.faces x h).subst (fun _ a => .atom a)
  | high x =>
    exact (F.faces x h.1).subst fun _ a =>
      .atom ⟨⟨a.1,mon a.2.2 h.2⟩,a.2.1,Set.image_mono a.2.2⟩
  | bridge x =>
    exact .add (.add (.atom ⟨h.1,rfl,Set.subset_union_left⟩)
      (.atom ⟨h,rfl,Set.subset_union_right⟩))
      ((F.faces x h.1).subst fun _ a =>
        .atom ⟨⟨a.1,mon a.2.2 h.2⟩,congrArg Nat.succ a.2.1,
          Set.union_subset_union a.2.2 (Set.image_mono a.2.2)⟩)

theorem down_square (x : Layer X) (h : F.legal go x) :
    bind (F.down x) F.down = 0 := by
  cases x with
  | low x =>
    change bind (bind (F.bd x) F.bd) (fun y => pt (low y)) = 0
    rw [F.square x h,zero_bind]
  | high x =>
    change bind (bind (F.bd x) F.bd) (fun y => pt (high y)) = 0
    rw [F.square x h.1,zero_bind]
  | bridge x =>
    have e := F.faces x h.1
    change F.down (low x) + F.down (high x) +
      bind (F.bd x) (fun y => pt (low y) + pt (high y) +
        bind (F.bd y) (fun z => pt (bridge z))) = 0
    rw [e.distrib (fun y => pt (low y) + pt (high y)),e.distrib (fun y => pt (low y)),
      ← bind_bind, F.square x h.1,zero_bind,add_zero]
    exact cancel _

theorem down_zero (x : Layer X) (h : F.legal go x) :
    F.down x (fun y => aug (F.degree y)) = 0 := by
  cases x with
  | low x => exact F.zero x h
  | high x => exact F.zero x h.1
  | bridge x =>
    change aug (F.dim x) + aug (F.dim x) + F.bd x (fun _ => 0) = 0
    rw [twice,zero_add]
    have eq := (F.faces x h.1).vanish (F := fun _ => (0 : Ch X)) (fun _ _ => rfl)
    exact congrFun eq (fun _ => 0)

def lift (mon : Stable go) : Frame (Layer X) V where
  dim := F.degree
  view := F.rangeOf step
  good := F.legal go
  bd := F.down
  faces := F.down_faces step go mon
  square := F.down_square go
  zero := F.down_zero go

end Frame
end TruthMines.SwapWait
