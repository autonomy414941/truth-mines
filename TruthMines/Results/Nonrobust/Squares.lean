module

public import TruthMines.Core.Distributed.WaitFreeSystems
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Tactic.DeriveFintype

/-!
# Two matchings on each of seventeen squares
-/

@[expose] public noncomputable section

namespace TruthMines.Results.Nonrobust

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems

abbrev Label := Fin 17
abbrev Keys := Label → Bool
abbrev Half := Bool × Label × Keys
structure Actor where
  win : Bool
  rest : Half

instance : Finite Actor := Finite.of_injective (fun i : Actor => (i.win,i.rest))
  (by rintro ⟨_,_⟩ ⟨_,_⟩ h; simpa using h)

instance : Fintype Actor := Fintype.ofFinite _

def name (w d : Bool) (x : Label) (k : Keys := fun _ => false) : Actor := ⟨w,d,x,k⟩
def special (x : Label) : Actor := name false false x
def normal : Actor := name true false 0

def square (i : Actor) : Option Label :=
  if i = special i.rest.2.1 then some i.rest.2.1 else none

@[simp] theorem square_special (x : Label) : square (special x) = some x :=
  ite_eq_left rfl

@[simp] theorem square_normal : square normal = none := by
  apply ite_eq_right
  intro h; exact (by decide : true ≠ false) (congrArg Actor.win h)

theorem many : 34 < Fintype.card Actor := by
  let j : Bool × Bool × Label → Actor := fun a => name a.1 a.2.1 a.2.2
  have hj : Injective j := by
    rintro ⟨w,d,x⟩ ⟨w',d',x'⟩ h; simpa [j,name] using h
  refine lt_of_lt_of_le ?_ (Fintype.card_le_of_injective j hj)
  simp [Label]

theorem third (i j : Actor) : ∃ k, k ≠ i ∧ k ≠ j := by
  by_contra! h
  have he : ({i,j} : Finset Actor) = univ := eq_univ_of_forall (by
    intro k; simp only [mem_insert,mem_singleton]; exact or_iff_not_imp_left.mpr (h k))
  have g : ({i,j} : Finset Actor).card ≤ 2 := card_le_two
  rw [he,card_univ] at g
  exact (not_lt.mpr g) (lt_trans (by decide) many)

def side (d : Bool) (z : Label) : Label :=
  if d then (if z = 4 then 0 else if z = 5 then 1 else z)
  else (if z = 1 then 0 else if z = 5 then 4 else z)

def box (z : Label) : Label :=
  if z = 0 ∨ z = 1 ∨ z = 4 ∨ z = 5 then 0 else z

/-- Each special role has one block of four. Other blocks are singletons. -/
def block (i : Actor) (x : Label) : Label :=
  match square i with
  | none => x
  | some a => box (x-a)

/-- Refinement of a block according to a shared challenge. -/
def face (i : Actor) (d : Bool) (x : Label) : Label :=
  match square i with
  | none => x
  | some a => side d (x-a)

def stride (d : Bool) : Label := if d then 4 else 1

def Step (d : Bool) (z : Label) : Prop := z = 0 ∨ z = stride d ∨ z = -stride d
instance (d : Bool) (z : Label) : Decidable (Step d z) := by unfold Step; infer_instance

abbrev Near (d : Bool) (x y : Label) := Step d (x-y)

set_option maxHeartbeats 1600000 in
theorem side_test : ∀ (d : Bool) (x y : Label),
    side d x = side d y ↔ box x = box y ∧ Step d (x-y) := by decide

theorem face_eq (i : Actor) (d : Bool) (x y : Label) :
    face i d x = face i d y ↔ block i x = block i y ∧ Near d x y := by
  unfold face block Near
  cases square i with
  | none =>
    simp only
    exact ⟨fun h => ⟨h,Or.inl (sub_eq_zero.mpr h)⟩,And.left⟩
  | some a => simp only [side_test,sub_sub_sub_cancel_right]

end TruthMines.Results.Nonrobust
