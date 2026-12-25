module

public import TruthMines.Results.FivePorts.Trace

/-!
# Per-process register and script invariants
-/

@[expose] public noncomputable section

namespace TruthMines.Results.FivePorts

open scoped Classical
open Finset Function

open Core.Distributed.LinearizableObjects Core.Distributed.SharedMemory
open Core.Distributed.WaitFreeSystems

variable {P V D : Type} {s : Setup P V} {w y : W s D} {i j : Actor}


def Posted (w : W s D) (i : Actor) := (w.pc i).phase ≠ .start

def Retired (w : W s D) (i : Actor) := (w.pc i).phase.retired

def slot (l : PC D) : Option (D × Bool) :=
  if l.phase = .start then none else some (l.input,decide l.phase.retired)

variable {u : Actor → D} {l : List Actor}

structure Row (s : Setup P V) (u : Actor → D) (l : List Actor) (w : W s D) (i : Actor) :
    Prop where
  input : (w.pc i).input = u i
  contents : w.mem.regs i = slot (w.pc i)
  active : Posted w i → i ∈ l
  virgin : (w.pc i).phase = .start → (w.pc i).issued = []
  split : (w.pc i).issued ++ (w.pc i).todo = s.plan.script i
  lost : Retired w i → (w.pc i).todo = [] ∧ ¬s.winner i (w.pc i).replies

theorem Move.pc (a : Move s w i y) (ne : j ≠ i) : y.pc j = w.pc j := by
  cases a <;> simp [advance,issue,write,ne]

theorem Move.reg (a : Move s w i y) (ne : j ≠ i) : y.mem.regs j = w.mem.regs j := by
  cases a <;> simp [advance,issue,write,ne]

theorem Row.pass (h : Row s u l w j) (a : Move s w i y) (ne : j ≠ i) :
    Row s u (l ++ [i]) y j := by
  have f := a.pc ne
  have g := a.reg ne
  constructor
  · rw [f,h.input]
  · rw [g,f,h.contents]
  · intro p
    rw [Posted,f] at p
    exact List.mem_append.mpr (.inl (h.active p))
  · rw [f]; exact h.virgin
  · rw [f,h.split]
  · rw [Retired,f]; exact h.lost

theorem Row.next (h : Row s u l w i) (a : Move s w i y) : Row s u (l ++ [i]) y i := by
  have d : i ∈ l ++ [i] := by simp
  have g := h.contents
  have split := h.split
  cases a with
  | stop => exact { h with active := fun _ => d }
  | post e =>
    constructor <;> simp [write,PC.set,slot,Phase.retired,h.input,d,split,Retired]
  | request e f =>
    rw [f] at split
    constructor <;> simp [issue,PC.answered,g,slot,e,d,h.input,split,Retired,Phase.retired]
  | mark e f n =>
    simp [f] at split
    constructor <;> simp [write,PC.set,slot,Phase.retired,h.input,d,split,Retired,f,n]
  | @flag j js good e =>
    have k := h.lost (by simp [Retired,e,Phase.retired])
    simp [k.1] at split
    cases js <;> constructor <;>
      simp [advance,PC.check,PC.advance,PC.set,slot,g,e,Phase.retired,h.input,d,split,Retired,k]
  | @seek j js e =>
    have k := h.lost (by simp [Retired,e,Phase.retired])
    simp [k.1] at split
    generalize er : w.mem.regs j = r
    cases r <;> constructor <;>
      simp [advance,PC.take,PC.set,slot,g,e,Phase.retired,h.input,d,split,Retired,k]

theorem rows (s : Setup P V) (u : Actor → D) (l : List Actor) (i : Actor) :
    Row s u l ((s.protocol D).run u l) i := by
  induction l using List.reverseRecOn with
  | nil =>
    constructor <;> simp [System.run,System.init,Setup.protocol,slot,Retired,Phase.retired,Posted]
  | append_singleton l j ih =>
    rw [System.run,List.foldl_append,List.foldl_cons,List.foldl_nil]
    by_cases ne : i = j
    · subst j; exact ih.next (moves s _ _)
    · exact ih.pass (moves s _ _) ne

end TruthMines.Results.FivePorts
