module

public import TruthMines.Results.Nonrobust.Replies

/-!
# Frame conditions for the two objects and the voting instances
-/

@[expose] public noncomputable section

namespace TruthMines.Results.Nonrobust

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems
open Core.Distributed.SharedMemory.Config

namespace Mixed
variable {l w : List Actor} {p q a b : Actor} {u : Actor → Bool} {v : Bool → Bool}

def changed (v : Bool → Bool) (a b : Actor) (l : List Actor) (j : Slot) (z : State) :
    Memory Actor kit := {memory v a b l with cells := update (cells v a b l) j z}

theorem cell_update (t : Slot) (h : l.count p ≠ 1)
    (other : ∀ j, j ≠ t → cells v a b (l ++ [p]) j = cells v a b l j) :
    changed v a b l t (cells v a b (l ++ [p]) t) = memory v a b (l ++ [p]) := by
  have he : update (cells v a b l) t (cells v a b (l ++ [p]) t) = cells v a b (l ++ [p]) := by
    funext j
    by_cases hj : j = t
    · subst j; exact update_self _ _ _
    · exact (update_of_ne hj _ _).trans (other j hj).symm
  simp only [changed,memory,same_registers v l p h]
  exact congrArg (fun z : Slot → State => (⟨z,regs v l,fun _ => []⟩ : Memory Actor kit)) he

theorem on_vote (v : Bool → Bool) (a b : Actor) (h : l.count p = 0) :
    changed v a b l (.vote p.win) (votersCell v (l ++ [p]) p.win) =
      memory v a b (l ++ [p]) := by
  refine cell_update _ (by omega) ?_
  rintro (j|_|_) ne
  · exact same_vote _ _ _ _ (by rintro ⟨_,rfl⟩; contradiction)
  · exact same_check _ _ _ _ (by omega) (by omega) (by omega)
  · exact same_supply _ _ _ (by omega) (by omega) (by omega)

theorem on_check (v : Bool → Bool) (a b : Actor)
    (h : l.count p = 2 ∨ l.count p = 5 ∨ l.count p = 7) :
    changed v a b l .check (checks a b (l ++ [p])) = memory v a b (l ++ [p]) := by
  refine cell_update _ (by omega) ?_
  rintro (j|_|_) ne
  · exact same_vote _ _ _ _ (by omega)
  · contradiction
  · exact same_supply _ _ _ (by omega) (by omega) (by omega)

theorem on_source (v : Bool → Bool) (a b : Actor)
    (h : l.count p = 3 ∨ l.count p = 4 ∨ l.count p = 6) :
    changed v a b l .source (supplies b (l ++ [p])) = memory v a b (l ++ [p]) := by
  refine cell_update _ (by omega) ?_
  rintro (j|_|_) ne
  · exact same_vote _ _ _ _ (by omega)
  · exact same_check _ _ _ _ (by omega) (by omega) (by omega)
  · contradiction

theorem same_cells (v : Bool → Bool) (a b : Actor) (h : l.count p = 1 ∨ 8 ≤ l.count p) :
    cells v a b (l ++ [p]) = cells v a b l := by
  funext j
  cases j with
  | vote j => exact same_vote _ _ _ _ (by omega)
  | check => exact same_check _ _ _ _ (by omega) (by omega) (by omega)
  | source => exact same_supply _ _ _ (by omega) (by omega) (by omega)

def action (p : Actor) (m : Memory Actor kit) (pc : PC) : Memory Actor kit × PC :=
  match next p pc with
  | .done _ => (m,pc)
  | .ask op f =>
    let w := op.eval p m
    (w.1,f w.2)

/-- An object action changes only that object's state and the caller's
private state. -/
theorem object {pc : PC} {t : Slot} {op : Op} {f : Reply → PC} {z : State} {r : Reply}
    (call : next p pc = .ask (.use t op) f)
    (resp : applyOp (part t) op (cells v a b l t) = (z,r))
    (hm : changed v a b l t z = memory v a b (l ++ [p])) :
    action p (memory v a b l) pc = (memory v a b (l ++ [p]),f r) := by
  unfold action
  rw [call]
  change (changed v a b l t (applyOp (part t) op (cells v a b l t)).1,
    f (applyOp (part t) op (cells v a b l t)).2) = _
  rw [resp]; exact congrArg (fun m => (m,f r)) hm

end Mixed

end TruthMines.Results.Nonrobust
