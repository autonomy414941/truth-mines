module

public import TruthMines.SwapWait.Frame

/-!
# Moving all eligible cells across an interval

Take the upper copy when eligible. At a facet where eligibility
changes include the entire interval over that facet. This commutes
with boundary because the correction is a chain homotopy.
-/

@[expose] public section

namespace TruthMines.SwapWait

open Finset Function
open SetAgreement (Box Chain unitTerm boundary)
open SetAgreement.Space (Ch On pt bind twice cancel cancel_left cancel_right
  pt_bind add_bind zero_bind sum_bind sum_eval bind_bind)

variable {X Y Z : Type}

namespace Frame

open Layer

variable {V : Type} (F : Frame X V) (go : Set V → Prop) {x : X}

noncomputable def H (x : X) : Ch (Layer X) := by
  classical
  exact if go (F.view x) then pt (bridge x) else 0

noncomputable def move (x : X) : Ch (Layer X) :=
  pt (low x) + bind (F.H go x) F.down + bind (F.bd x) (F.H go)

theorem commute (h : F.good x) :
    bind (F.move go x) F.down = bind (F.bd x) (F.move go) := by
  have sq : bind (bind (F.H go x) F.down) F.down = 0 := by
    unfold H
    split
    next hx => exact F.down_square go (bridge x) ⟨h,hx⟩
    rfl
  have e := F.faces x h
  unfold move
  rw [add_bind,add_bind,sq,add_zero,pt_bind,
      e.distrib (fun y => pt (low y) + bind (F.H go y) F.down),
      e.distrib (fun y => pt (low y)),← bind_bind (F.bd x) F.bd,
      F.square x h,zero_bind,add_zero]
  rfl

theorem moved (mon : Stable go) (h : F.good x) (yes : go (F.view x)) :
    F.move go x = pt (high x) := by
  have e : bind (F.bd x) (F.H go) = bind (F.bd x) (fun y => pt (bridge y)) :=
    (F.faces x h).cong fun _ hy => ite_eq_left (mon hy.2.2 yes)
  rw [move,e,H,ite_eq_left yes,pt_bind,down,add_assoc,add_assoc,
    cancel,add_zero,cancel_left]

theorem stayed (no : ¬ go (F.view x)) :
    F.move go x = pt (low x) + bind (F.bd x) (F.H go) := by
  rw [move,H,ite_eq_right no,zero_bind,add_zero]

inductive Reached (x : X) : Layer X → Prop
  | low (no : ¬ go (F.view x)) : Reached x (.low x)
  | high (yes : go (F.view x)) : Reached x (.high x)
  | bridge (no : ¬ go (F.view x)) (y : X) (good : F.good y) (sub : F.view y ⊆ F.view x)
      (deg : F.dim y + 1 = F.dim x) (yes : go (F.view y)) : Reached x (.bridge y)

theorem support (mon : Stable go) (h : F.good x) : On (F.Reached go x) (F.move go x) := by
  by_cases he : go (F.view x)
  · rw [F.moved go mon h he]
    exact .atom (.high he)
  rw [F.stayed go he]
  refine .add (.atom (.low he)) ((F.faces x h).subst ?_)
  intro y hy
  unfold H
  split
  next yes => exact .atom (.bridge he y hy.1 hy.2.2 hy.2.1 yes)
  exact .zero

theorem checked (h : F.good x) {z : Layer X} (hz : F.Reached go x z) :
    F.legal go z ∧ F.degree z = F.dim x := by
  cases hz with
  | low => exact ⟨h,rfl⟩
  | high yes => exact ⟨⟨h,yes⟩,rfl⟩
  | bridge _ _ good _ deg yes => exact ⟨⟨good,yes⟩,deg⟩

theorem aug_move (h : F.good x) : F.move go x (fun y => aug (F.degree y)) = aug (F.dim x) := by
  have e : bind (F.H go x) F.down (fun y => aug (F.degree y)) = 0 := by
    unfold H
    split
    next yes => exact F.down_zero go (bridge x) ⟨h,yes⟩
    rfl
  have q : ∀ y, F.H go y (fun z => aug (F.degree z)) = 0 := by
    intro y
    unfold H
    split <;> simp [pt,degree,aug]
  have z : bind (F.bd x) (F.H go) (fun z => aug (F.degree z)) = 0 := by
    change F.bd x (fun y => F.H go y (fun z => aug (F.degree z))) = 0
    simp only [q]
    have eq := (F.faces x h).vanish (F := fun _ => (0 : Ch X)) (fun _ _ => rfl)
    exact congrFun eq (fun _ => 0)
  rw [move,Pi.add_apply,Pi.add_apply,e,z,add_zero,add_zero]
  rfl

end Frame
end TruthMines.SwapWait
