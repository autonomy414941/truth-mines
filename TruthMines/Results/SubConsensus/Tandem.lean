module

public import TruthMines.Results.SubConsensus.Link
public import TruthMines.Results.SubConsensus.Critical

/-!
# Keeping two configurations indistinguishable
-/

@[expose] public section

namespace TruthMines.Results.SubConsensus

open Function
open scoped Classical
open Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems

variable {P I K V : Type} {x y : Config P (bank I K V) Bool} {i : I} {p q : P}

def cell (x : Config P (bank I K V) Bool) (i : I) : State := x.mem.cells i

/-- All private states and all other shared data match. -/
structure Together (i : I) (x y : Config P (bank I K V) Bool) : Prop where
  localEq : x.pc = y.pc
  regs : x.mem.regs = y.mem.regs
  logs : x.mem.logs = y.mem.logs
  rest : ∀ j : I, j ≠ i → x.mem.cells j = y.mem.cells j

def Press (i : I) (p : P) (x : Config P (bank I K V) Bool) : Prop :=
  ∃ (v : Letter) (f : Letter → Tree P (bank I K V) Bool), x.pc p = .ask (.use i (.pulse v)) f

namespace Together

variable {c : Call P (bank I K V)} {f : c.Result → Tree P (bank I K V) Bool}

theorem pulse {v : Letter}
    {g : Letter → Tree P (bank I K V) Bool}
    (h : Together i x y) (e : x.pc p = .ask (.use i (.pulse v)) g) :
    Together i (x.move p) (y.move p) ∧
      cell (x.move p) i = (cell x i).pulse v ∧ cell (y.move p) i = (cell y i).pulse v := by
  have ey := (congrFun h.localEq p).symm.trans e
  rw [Config.moved e,Config.moved ey]
  constructor
  · constructor
    · simp only [Call.eval,bank,device,State.step,h.localEq]
    · exact h.regs
    · exact h.logs
    · intro j hj
      simp only [Call.eval,update_of_ne hj,h.rest j hj]
  · simp only [cell,Call.eval,update_self]; exact ⟨rfl,rfl⟩

theorem single (h : Together i x y) (hp : Press i p x)
    (adv : ∀ v, State.Link ((cell x i).pulse v) ((cell y i).pulse v)) :
    Together i (x.move p) (y.move p) ∧ State.Link (cell (x.move p) i) (cell (y.move p) i) := by
  obtain ⟨v,f,e⟩ := hp
  obtain ⟨t,a,b⟩ := h.pulse e
  exact ⟨t,by rw [a,b]; apply adv⟩

theorem double (h : Together i x y) (hp : Press i p x) (hq : Press i q x)
    (ne : q ≠ p) (adv : ∀ v w, State.Link (((cell x i).pulse v).pulse w)
      (((cell y i).pulse v).pulse w)) :
    Together i ((x.move p).move q) ((y.move p).move q) ∧
      State.Link (cell ((x.move p).move q) i) (cell ((y.move p).move q) i) := by
  obtain ⟨v,f,e⟩ := hp
  obtain ⟨w,g,e'⟩ := hq
  obtain ⟨t,a,b⟩ := h.pulse e
  obtain ⟨t',a',b'⟩ := t.pulse ((Config.other ne).trans e')
  exact ⟨t',by rw [a',b',a,b]; apply adv⟩

theorem silent (h : Together i x y) (s : State.Link (cell x i) (cell y i))
    (e : x.pc p = .ask c f) (hp : ¬Press i p x) :
    Together i (x.move p) (y.move p) ∧ State.Link (cell (x.move p) i) (cell (y.move p) i) := by
  have ey := (congrFun h.localEq p).symm.trans e
  rw [Config.moved e,Config.moved ey]
  cases c with
  | read => exact ⟨⟨by simp [Call.eval,h.regs,h.localEq],h.regs,h.logs,h.rest⟩,s⟩
  | write => exact ⟨⟨by simp [Call.eval,h.localEq],by simp [Call.eval,h.regs],h.logs,h.rest⟩,s⟩
  | post j v =>
    by_cases hj : p = j
    · simp only [Call.eval,ite_eq_left hj]
      exact ⟨⟨by rw [h.localEq],h.regs,h.logs,h.rest⟩,s⟩
    · simp only [Call.eval,ite_eq_right hj]
      exact ⟨⟨by rw [h.localEq,h.logs],h.regs,by rw [h.logs],h.rest⟩,s⟩
  | use j a =>
    by_cases hj : j = i
    · subst j
      change Op at a
      have hh : (State.step a (cell x i)).2 = (State.step a (cell y i)).2 ∧
          (State.step a (cell x i)).1 = cell x i ∧ (State.step a (cell y i)).1 = cell y i := by
        cases a with
        | read => exact ⟨s.still.1,rfl,rfl⟩
        | mark v => exact ⟨rfl,s.still.2 v⟩
        | pulse v => exact (hp ⟨v,f,e⟩).elim
      refine ⟨⟨?_,h.regs,h.logs,?_⟩,?_⟩
      · exact congrArg₂ (fun t z => update t p (f z)) h.localEq hh.1
      · intro j hj
        simp only [Call.eval,update_of_ne hj,h.rest j hj]
      · simp only [cell,Call.eval,update_self]
        change State.Link (State.step a (cell x i)).1 (State.step a (cell y i)).1
        rwa [hh.2.1,hh.2.2]
    · refine ⟨⟨?_,h.regs,h.logs,?_⟩,?_⟩
      · simp only [Call.eval,h.localEq,h.rest j hj]
      · intro k hk
        by_cases e : k = j
        · subst k; simp only [Call.eval,update_self,h.rest j hj]
        · simp only [Call.eval,update_of_ne e,h.rest k hk]
      · simpa only [cell,Call.eval,update_of_ne (Ne.symm hj)] using s

end Together

end TruthMines.Results.SubConsensus
