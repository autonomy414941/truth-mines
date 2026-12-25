module

public import TruthMines.Results.FivePorts.Protocol

/-!
# Atomic steps of the three-process algorithm
-/

@[expose] public noncomputable section

namespace TruthMines.Results.FivePorts

open scoped Classical
open Finset Function

open Core.Distributed.LinearizableObjects Core.Distributed.SharedMemory
open Core.Distributed.WaitFreeSystems

variable {P V D : Type} {s : Setup P V} {w y : W s D} {i j : Actor}


theorem update_agrees {α : Type} (f : Actor → α) (i : Actor) (v : α) :
    @update Actor (fun _ => α) (fun a b => Classical.propDecidable (a = b)) f i v =
      update f i v := by
  rw [Subsingleton.elim (fun a b : Actor => Classical.propDecidable (a = b))
    (inferInstance : DecidableEq Actor)]

def advance (w : W s D) (i : Actor) (l : PC D) : W s D :=
  { w with pc := update w.pc i l }

def write (w : W s D) (i : Actor) (flag : Bool) (l : PC D) : W s D :=
  ⟨{ w.mem with regs := update w.mem.regs i (some ((w.pc i).input,flag)) },
    update w.pc i l⟩

def issue (w : W s D) (i : Actor) (x : Name) (xs : Word) : W s D :=
  let v := s.table (w.mem.cells ()) (s.op x)
  ⟨{ w.mem with cells := fun _ => s.op x :: w.mem.cells () },
    update w.pc i ((w.pc i).answered x xs (invFun s.labels v))⟩

def Own (s : Setup P V) (w : W s D) (i : Actor) : Prop :=
  (w.pc i).phase = .work ∧ (w.pc i).todo = [] ∧ s.winner i (w.pc i).replies

def Done (s : Setup P V) (w : W s D) (i : Actor) (d : D) : Prop :=
  (Own s w i ∧ d = (w.pc i).input) ∨ (∃ j, (w.pc i).phase = .copy j d) ∨
    ((w.pc i).phase = .seek [] ∧ d = (w.pc i).input)

theorem done {d : D} : (s.protocol D).Decided w i d ↔ Done s w i d := by
  unfold System.Decided Done Own
  cases h : (w.pc i).phase with
  | work =>
    cases he : (w.pc i).todo with
    | nil =>
      by_cases hw : s.winner i (w.pc i).replies <;>
        simp [Setup.protocol,h,he,hw,eq_comm]
    | cons => simp [Setup.protocol,h,he]
  | seek qs =>
    cases qs <;> simp [Setup.protocol,h]
    exact eq_comm
  | _ => simp [Setup.protocol,h]

inductive Move (s : Setup P V) (w : W s D) (i : Actor) : W s D → Prop
  | post : (w.pc i).phase = .start →
      Move s w i (write w i false ((w.pc i).set .work))
  | request {x xs} : (w.pc i).phase = .work → (w.pc i).todo = x::xs →
      Move s w i (issue w i x xs)
  | mark : (w.pc i).phase = .work → (w.pc i).todo = [] → ¬s.winner i (w.pc i).replies →
      Move s w i (write w i true ((w.pc i).set (.flag .main [.one,.two] [])))
  | flag {j js g} : (w.pc i).phase = .flag j js g →
      Move s w i (advance w i ((w.pc i).check j js g (w.mem.regs j)))
  | seek {j js} : (w.pc i).phase = .seek (j::js) →
      Move s w i (advance w i ((w.pc i).take j js (w.mem.regs j)))
  | stop {d} : Done s w i d → Move s w i w

theorem moves (s : Setup P V) (w : W s D) (i : Actor) :
    Move s w i ((s.protocol D).step w i) := by
  by_cases hd : ∃ d, (s.protocol D).Decided w i d
  · obtain ⟨d,h⟩ := hd
    rw [System.stopped h]
    exact .stop (done.mp h)
  cases h : (w.pc i).phase with
  | start =>
    convert Move.post (s := s) (w := w) (i := i) h using 1
    simp [System.step,Setup.protocol,h,Call.eval,write,update_agrees]
  | work =>
    cases he : (w.pc i).todo with
    | nil =>
      have f : ¬s.winner i (w.pc i).replies :=
        fun e => hd ⟨_,done.mpr (.inl ⟨⟨h,he,e⟩,rfl⟩)⟩
      convert Move.mark (s := s) (w := w) (i := i) h he f using 1
      simp [System.step,Setup.protocol,h,he,f,Call.eval,write,update_agrees]
    | cons x xs =>
      convert Move.request (s := s) (w := w) (i := i) h he using 1
      simp [System.step, Setup.protocol, h, he, Call.eval, issue, Setup.kit,
        singleObjectKit, sharedObject, update_agrees]
      funext a
      cases a
      exact @update_self Unit (fun _ => History P V) (fun a b => Classical.propDecidable (a = b)) _ _ _
  | flag j js g =>
    convert Move.flag (s := s) (w := w) (i := i) h using 1
    simp [System.step,Setup.protocol,h,Call.eval,advance,update_agrees]
  | seek qs =>
    cases qs with
    | nil => exact (hd ⟨_,done.mpr (.inr (.inr ⟨h,rfl⟩))⟩).elim
    | cons j js =>
      convert Move.seek (s := s) (w := w) (i := i) h using 1
      simp [System.step,Setup.protocol,h,Call.eval,advance,update_agrees]
  | copy j d => exact (hd ⟨_,done.mpr (.inr (.inl ⟨j,h⟩))⟩).elim

end TruthMines.Results.FivePorts
