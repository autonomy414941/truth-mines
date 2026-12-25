module

public import TruthMines.Results.Nonrobust.Store

/-!
# Each process follows the predicted state sequence
-/

@[expose] public noncomputable section

namespace TruthMines.Results.Nonrobust

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems
open Core.Distributed.SharedMemory.Config

namespace Mixed
variable {l w : List Actor} {p q a b : Actor} {u : Actor → Bool} {v : Bool → Bool}

theorem unchanged (v : Bool → Bool) (a b : Actor) (h : 8 ≤ l.count p) :
    memory v a b (l ++ [p]) = memory v a b l := by
  simp only [memory,same_cells v a b (.inr h),same_registers v l p (by omega)]

theorem act (h : Firsts l u v a b) (hs : Firsts (l ++ [p]) u v a b) :
    action p (memory v a b l) (code u v a b p (l.count p)) =
      (memory v a b (l ++ [p]),code u v a b p (l.count p + 1)) := by
  generalize he : l.count p = n
  match n with
  | 0 =>
    exact object (t := .vote p.win) (op := .mark (vote p (u p))) (f := fun z => .publish z.1)
      rfl (vote_step he hs) (on_vote _ _ _ he)
  | 1 =>
    have pub : @update Bool (fun _ => Bool) (Classical.typeDecidableEq Bool)
        (regs v l) p.win (v p.win) = regs v (l ++ [p]) := by
      rw [Subsingleton.elim (Classical.typeDecidableEq Bool) (inferInstance : DecidableEq Bool)]
      exact published he v
    change (Memory.mk (K := kit) (P := Actor) (cells v a b l)
        (@update Bool (fun _ => Bool) (Classical.typeDecidableEq Bool) (regs v l) p.win (v p.win))
        (fun _ => []),PC.startX) = _
    simp only [memory,same_cells v a b (.inl he),pub]; rfl
  | 2 =>
    exact object (t := .check) (op := .mark p) (f := fun _ => .startY) rfl
      (mark_step (z := 5) (t := 7) (fun r => block r b.rest.2.1) .X (by decide)
        (by decide) he hs.check) (on_check _ _ _ (.inl he))
  | 3 =>
    exact object (t := .source) (op := .mark p) (f := fun _ => .askY) rfl
      (mark_step (z := 4) (t := 6) (fun _ => 0) .Y (by decide)
        (by decide) he hs.source) (on_source _ _ _ (.inl he))
  | 4 =>
    exact object (t := .source) (op := .reserve p 0) (f := PC.sendX) rfl
      (reserve_step (j := 3) (t := 6) (fun _ => 0) .Y b (by decide) (by decide) he)
      (on_source _ _ _ (.inr (.inl he)))
  | 5 =>
    have e : (offer .Y b p).2 = block p b.rest.2.1 := by cases hq : square p <;> simp [offer,hq]
    refine object (t := .check) (op := .reserve p (offer .Y b p).2)
      (f := fun z => .askAgain (offer .Y b p) z.1) (r := offer .X a p) rfl ?_
      (on_check _ _ _ (.inr (.inl he)))
    rw [e]
    exact reserve_step (j := 2) (t := 7) (fun r => block r b.rest.2.1) .X a (by decide)
      (by decide) he
  | 6 =>
    obtain ⟨z,hz,eq⟩ := ask_y a b he
    change _ = (_,PC.pay (face p a.rest.1 b.rest.2.1))
    rw [←eq]
    exact object (t := .source) (op := .redeem p 0 (offer .X a p).1 (offer .Y b p).1)
      (f := fun w => .pay (target p (offer .Y b p) w)) rfl hz (on_source _ _ _ (.inr (.inr he)))
  | 7 =>
    exact object (t := .check) (op := .redeem p (face p a.rest.1 b.rest.2.1) false false)
      (f := fun z => .read z.1) rfl (pay_x he h) (on_check _ _ _ (.inr (.inr he)))
  | 8 =>
    rw [unchanged v a b he.ge]
    change (_,PC.halt (regs v l a.win)) = _
    rw [fetch he h]; rfl
  | _+9 => rw [unchanged v a b (by omega)]; rfl

theorem same_pc (h : Firsts l u v a b) (hs : Firsts (l ++ [p]) u v a b) :
    protocol.step (model u v a b l) p = model u v a b (l ++ [p]) := by
  let x := model u v a b l
  have local_step : ((protocol.step x p).mem,(protocol.step x p).pc p) =
      action p x.mem (x.pc p) := by
    unfold System.step action
    change _ = match protocol.next p (x.pc p) with
      | .done _ => (x.mem,x.pc p)
      | .ask op f => ((op.eval p x.mem).1,f (op.eval p x.mem).2)
    cases e : protocol.next p (x.pc p) <;> simp only [update_self]
  have eq := local_step.trans (act h hs)
  have extW {x y : View} (hm : x.mem = y.mem) (he : x.pc = y.pc) : x = y := by
    cases x; cases y; congr
  refine extW (congrArg Prod.fst eq) ?_
  funext j
  by_cases e : j = p
  · subst j
    simp only [model,more]
    exact congrArg Prod.snd eq
  · rw [protocol.other _ e]
    simp only [model,stays _ e]

end Mixed

end TruthMines.Results.Nonrobust
