module

public import TruthMines.Core.Distributed.ExecutionCells.Parity
public import Mathlib.Algebra.BigOperators.Pi

/-!
# Finite mod-two chains and passage through a filtration

A chain acts on tests by summing their values. The predicate `On` both
asserts finite support and specifies the permitted generators. Keeping
the tests arbitrary lets us compare boundaries by evaluating them.
-/

@[expose] public section

namespace TruthMines.Core.Distributed.ExecutionCells.Space

open Finset

abbrev Test (X : Type) := X → ZMod 2
abbrev Ch (X : Type) := Test X → ZMod 2

variable {X Y W : Type}

@[simp] theorem cancel (z : Ch X) : z + z = 0 := by
  funext f
  exact CharTwo.add_self_eq_zero _

@[simp] theorem cancel_left (z w : Ch X) : z + (z + w) = w := by
  rw [← add_assoc, cancel, zero_add]

@[simp] theorem cancel_right (z w : Ch X) : z + w + w = z := by
  rw [add_assoc, cancel, add_zero]

def pt (x : X) : Ch X := fun f => f x

def bind (z : Ch X) (F : X → Ch Y) : Ch Y := fun f => z (fun x => F x f)

@[simp] theorem pt_bind (x : X) (f : X → Ch Y) : bind (pt x) f = f x := rfl
@[simp] theorem bind_pt (z : Ch X) : bind z pt = z := rfl
@[simp] theorem zero_bind (F : X → Ch Y) : bind 0 F = 0 := rfl
@[simp] theorem add_bind (z w : Ch X) (F : X → Ch Y) :
    bind (z + w) F = bind z F + bind w F := rfl

theorem bind_bind (z : Ch X) (F : X → Ch Y) (G : Y → Ch W) :
    bind (bind z F) G = bind z (fun x => bind (F x) G) := rfl

theorem sum_eval {I : Type} (s : Finset I) (z : I → Ch X) (f : Test X) :
    (∑ i ∈ s, z i) f = ∑ i ∈ s, z i f :=
  Finset.sum_apply f s z

@[simp] theorem sum_bind {I : Type} (s : Finset I) (z : I → Ch X) (F : X → Ch Y) :
    bind (∑ i ∈ s, z i) F = ∑ i ∈ s, bind (z i) F := by
  funext f
  simp only [bind, sum_eval]

inductive On (P : X → Prop) : Ch X → Prop
  | zero : On P 0
  | atom {x : X} : P x → On P (pt x)
  | add {z w : Ch X} : On P z → On P w → On P (z + w)

namespace On

variable {P Q : X → Prop} {R : Y → Prop} {z : Ch X} {F G : X → Ch Y}

theorem sum {I : Type} {s : Finset I} {w : I → Ch X}
    (h : ∀ i ∈ s, On P (w i)) : On P (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact .zero
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact .add (h a (mem_insert_self ..)) (ih fun i hi => h i (mem_insert_of_mem hi))

theorem mono (h : On P z) (e : ∀ x, P x → Q x) : On Q z := by
  induction h with
  | zero => exact .zero
  | atom hx => exact .atom (e _ hx)
  | add _ _ h g => exact .add h g

theorem subst (h : On P z) (e : ∀ x, P x → On R (F x)) : On R (bind z F) := by
  induction h with
  | zero => exact .zero
  | atom hx => exact e _ hx
  | add _ _ h g => exact .add h g

theorem cong (h : On P z) (e : ∀ x, P x → F x = G x) : bind z F = bind z G := by
  induction h with
  | zero => rfl
  | atom hx => exact e _ hx
  | add _ _ h g => exact congrArg₂ (· + ·) h g

theorem vanish (h : On P z) (e : ∀ x, P x → F x = 0) : bind z F = 0 := by
  induction h with
  | zero => rfl
  | atom hx => exact e _ hx
  | add _ _ h g => rw [add_bind, h, g, zero_add]

theorem distrib (h : On P z) (F G : X → Ch Y) :
    bind z (fun x => F x + G x) = bind z F + bind z G := by
  induction h with
  | zero => exact (zero_add _).symm
  | atom _ => rfl
  | add _ _ h g => rw [add_bind, h, g, add_bind, add_bind, add_add_add_comm]

theorem eq_zero (h : On P z) (e : ∀ x, P x → False) : z = 0 :=
  h.vanish (F := pt) fun x hx => (e x hx).elim

theorem elim (h : On P z) {w : Ch X} (g : On P (z + w)) : On P w := by
  simpa only [cancel_left] using h.add g

theorem finite (h : On P z) : ∃ s : Finset X, On (fun x => P x ∧ x ∈ s) z := by
  classical
  induction h with
  | zero => exact ⟨∅, .zero⟩
  | @atom x hx => exact ⟨{x}, .atom ⟨hx, mem_singleton_self _⟩⟩
  | add _ _ h g =>
    obtain ⟨s,hs⟩ := h
    obtain ⟨t,ht⟩ := g
    exact ⟨s ∪ t, .add (hs.mono fun _ a => ⟨a.1, mem_union_left _ a.2⟩)
      (ht.mono fun _ b => ⟨b.1, mem_union_right _ b.2⟩)⟩

end On

noncomputable def keep (P : X → Prop) (z : Ch X) : Ch X := by
  classical
  exact bind z fun x => if P x then pt x else 0

namespace On

variable {P Q : X → Prop} {z : Ch X}

theorem kept (h : On P z) (Q : X → Prop) : On (fun x => P x ∧ Q x) (keep Q z) := by
  classical
  apply h.subst
  intro x hx
  by_cases e : Q x
  · rw [ite_eq_left e]
    exact .atom ⟨hx,e⟩
  rw [ite_eq_right e]
  exact .zero

theorem keep_eq (h : On P z) : keep P z = z := by
  classical
  exact h.cong (G := pt) fun _ hx => ite_eq_left hx

theorem both (h : On P z) (g : On Q z) : On (fun x => P x ∧ Q x) z :=
  g.keep_eq ▸ h.kept Q

theorem rest (h : On P z) (Q : X → Prop) : On (fun x => P x ∧ ¬ Q x) (z + keep Q z) := by
  classical
  induction h with
  | zero => simpa [keep] using (On.zero (P := fun x => P x ∧ ¬ Q x))
  | @atom x hx =>
    by_cases e : Q x
    · simp [keep,e]; exact .zero
    simp [keep,e]
    exact .atom ⟨hx,e⟩
  | add _ _ h g =>
    unfold keep at *
    rw [add_bind, add_add_add_comm]
    exact .add h g

end On

/-- Move a chain into a designated subset relative to that subset.
The hypothesis on the boundary is needed only at the input. -/
def Move (D : X → Ch X) (P L B : X → Prop) : Prop :=
  ∀ z, On P z → On B (bind z D) → ∃ w, On L w ∧ On B (z + bind w D)

namespace On

theorem eval_eq {X : Type} {z : Ch X} {Q : X → Prop} (h : On Q z)
    (f g : Test X) (e : ∀ x, Q x → f x = g x) : z f = z g := by
  induction h with
  | zero => rfl
  | atom hx => exact e _ hx
  | add _ _ h g => rw [Pi.add_apply, Pi.add_apply, h, g]

theorem eval_zero {X : Type} {z : Ch X} {Q : X → Prop} (h : On Q z)
    (f : Test X) (e : ∀ x, Q x → f x = 0) : z f = 0 := by
  induction h with
  | zero => rfl
  | atom hx => exact e _ hx
  | add _ _ h g => rw [Pi.add_apply, h, g, zero_add]

end On

theorem On.over_sum {X Y I : Type} {P : X → Prop} {z : Ch X}
    (h : On P z) (s : Finset I) (f : I → X → Ch Y) :
    bind z (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, bind z (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact h.vanish fun _ _ => rfl
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    rw [h.distrib (f a),ih]

theorem On.exists_eval_ne_zero {Q : X → Prop} {z : Ch X} (h : On Q z)
    {u : X → ZMod 2} (e : z u ≠ 0) : ∃ x, Q x ∧ u x ≠ 0 := by
  classical
  by_contra! h'
  exact e (On.eval_zero h _ h')

end TruthMines.Core.Distributed.ExecutionCells.Space
