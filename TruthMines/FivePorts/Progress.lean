module

public import TruthMines.FivePorts.Steps

/-!
# Local step bounds and wait-freedom
-/

@[expose] public noncomputable section

namespace TruthMines.FivePorts

open scoped Classical
open Finset Function

open Core.Distributed.LinearizableObjects Core.Distributed.SharedMemory
open Core.Distributed.WaitFreeSystems

variable {P V D : Type} {s : Setup P V} {w y : W s D} {i j : Actor}


/-- The remaining object calls plus at most eight register accesses. -/
def cost (l : PC D) : ℕ :=
  match l.phase with
  | .start => l.todo.length + 8
  | .work => l.todo.length + 7
  | .flag _ js g => (js.length + 1) * 2 + g.length
  | .seek js => js.length
  | .copy _ _ => 0

theorem Move.shorter (a : Move s w i y) (ha : (s.protocol D).Active w i) :
    cost (y.pc i) < cost (w.pc i) := by
  cases a with
  | post e => simp [cost,write,PC.set,e]
  | request e f => simp [cost,issue,PC.answered,e,f]
  | mark e f n => simp [write,cost,e,f,PC.set]
  | @flag j js g e =>
    cases js <;> simp only [cost,advance,update_self,e,PC.check,PC.advance,PC.set]
    all_goals split <;> simp
    all_goals omega
  | @seek j js e => cases w.mem.regs j <;> simp [cost,advance,e,PC.take,PC.set]
  | stop h => exact (ha _ (done.mpr h)).elim

theorem progress (s : Setup P V) (D : Type) : (s.protocol D).WaitFree :=
  (s.protocol D).waitFree_of_measure cost fun w i ha => (moves s w i).shorter ha

/-- Each read continuation depends on just one register. -/
abbrev Narrow (M : System Actor (s.kit (D := D)) (PC D) D) : Prop := M.Narrow

theorem width (s : Setup P V) (D : Type) : Narrow (s := s) (s.protocol D) := by
  intro p l g h
  simp only [Setup.protocol] at h
  cases e : l.phase <;> rw [e] at h
  case work =>
    cases f : l.todo <;> rw [f] at h
    · simp only at h; split at h <;> cases h
    · cases h
  case flag j js k => cases h; exact ⟨j,fun a b e => by simp [e]⟩
  case seek js =>
    cases js with
    | nil => cases h
    | cons j js => cases h; exact ⟨j,fun a b e => by simp [e]⟩
  all_goals cases h

theorem ordinary (s : Setup P V) (D : Type) : (s.protocol D).Ordinary := by
  intro u l p q v g hh
  generalize ((s.protocol D).run u l).pc p = x at hh
  simp only [Setup.protocol] at hh
  cases e : x.phase <;> rw [e] at hh
  case work =>
    cases f : x.todo <;> rw [f] at hh
    · simp only at hh; split at hh <;> cases hh
    · cases hh
  case seek js => cases js <;> cases hh
  all_goals cases hh

end TruthMines.FivePorts
