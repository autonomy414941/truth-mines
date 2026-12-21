module

public import TruthMines.FivePorts.Keeper
public import TruthMines.FivePorts.Replies
public import TruthMines.Core.Distributed.LinearizableObjects

/-!
# One instance, three local scripts and two collects
-/

@[expose] public noncomputable section

namespace TruthMines.FivePorts

open scoped Classical
open Finset Function

open Core.Distributed.LinearizableObjects Core.Distributed.SharedMemory
open Core.Distributed.WaitFreeSystems

structure Setup (P V : Type) where
  table : Table P V
  ports : Name ↪ P
  labels : Name ↪ V
  plan : Plan

variable {P V D : Type}

namespace Setup

variable (s : Setup P V)

abbrev response := rule s.table s.ports s.labels
abbrev op := call s.ports s.labels
abbrev kit := singleObjectKit s.table Actor (D × Bool)

def winner := Win s.response s.plan.init s.plan.script

end Setup

inductive Phase (D : Type)
  | start
  | work
  | flag (next : Actor) (tail includeList : List Actor)
  | seek (todo : List Actor)
  | copy (source : Actor) (val : D)

def Phase.retired : Phase D → Prop
  | .start | .work => False
  | _ => True

structure PC (D : Type) where
  input : D
  phase : Phase D
  issued : Word
  todo : Word
  replies : Word

abbrev W (s : Setup P V) (D : Type) := World Actor (s.kit (D := D)) (PC D)

namespace PC

variable (l : PC D)

def set (ph : Phase D) := { l with phase := ph }

def answered (x : Name) (xs : Word) (v : Name) :=
  { l with issued := l.issued ++ [x],todo := xs,replies := l.replies ++ [v] }

def advance (todo good : List Actor) : PC D :=
  match todo with
  | [] => l.set (.seek good)
  | j :: js => l.set (.flag j js good)

def check (i : Actor) (tail good : List Actor) (reg : Option (D × Bool)) :=
  l.advance tail (if reg.map Prod.snd = some true then good else i :: good)

def take (i : Actor) (tail : List Actor) : Option (D × Bool) → PC D
  | some (d,_) => l.set (.copy i d)
  | none => l.set (.seek tail)

end PC

namespace Setup

variable (s : Setup P V) (D : Type)

/-- Each process writes before its first object request. A winner leaves its
value and stops. A loser first sets a permanent flag in its own register.
It collects three flags, then looks for an input at a location whose flag
was not set in the collect. Inputs stay readable even after withdrawal. -/
def protocol : System Actor (s.kit (D := D)) (PC D) D where
  mem := ⟨fun _ => s.plan.init.map s.op, fun _ => none, fun _ => []⟩
  start i d := ⟨d,.start,[],s.plan.script i,[]⟩
  next i l :=
    match l.phase with
    | .start => .ask (.write i (some (l.input,false))) fun _ => l.set .work
    | .work =>
      match l.todo with
      | x :: xs => .ask (.use () (s.op x)) fun a => l.answered x xs (invFun s.labels a)
      | [] =>
        if s.winner i l.replies then .done l.input
        else .ask (.write i (some (l.input,true))) fun _ => l.set (.flag .main [.one,.two] [])
    | .flag j js g => .ask .read fun regs => l.check j js g (regs j)
    | .seek (j::js) => .ask .read fun regs => l.take j js (regs j)
    | .copy _ d => .done d
    | .seek [] => .done l.input

end Setup

end TruthMines.FivePorts
