module

public import TruthMines.SubConsensus.Power
public import Mathlib.Data.Fintype.Prod

/-!
# The pulse object with an independent DOR component
-/

@[expose] public section

namespace TruthMines.EqualPower

open Function
open scoped Classical
open Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus

/-- The six arguments 0 through 5 in Lo and Hadzilacos, Fig. 3. -/
inductive Ticket
  | t0 | t1 | t2 | t3 | t4 | t5
  deriving DecidableEq

instance : Fintype Ticket :=
  ⟨{.t0,.t1,.t2,.t3,.t4,.t5},by intro t; cases t <;> simp⟩

/-- Subscripts list the effective enrollments. -/
inductive Dor
  | fresh | dead | n0 | n01 | n02 | n012 | n013 | n014 | n023
  | n0123 | n0124 | n0134 | n0235 | n01234 | n01235 | n01245 | n012345
  deriving DecidableEq

instance : Fintype Dor :=
  ⟨{.fresh,.dead,.n0,.n01,.n02,.n012,.n013,.n014,.n023,.n0123,.n0124,
     .n0134,.n0235,.n01234,.n01235,.n01245,.n012345},
   by intro s; cases s <;> simp⟩

namespace Dor

def row (t : Ticket) (a b c d e f : Dor) :=
  match t with
  | .t0 => a
  | .t1 => b
  | .t2 => c
  | .t3 => d
  | .t4 => e
  | .t5 => f

/-- Rows in the order of the six tickets. Enrollments never report a result. -/
def add (t : Ticket) : Dor → Dor
  | .fresh => row t .n0 .dead .fresh .fresh .fresh .fresh
  | .dead => row t .dead .dead .dead .dead .dead .dead
  | .n0 => row t .dead .n01 .n02 .n013 .n014 .n0
  | .n01 => row t .dead .dead .n012 .n013 .n014 .n01
  | .n02 => row t .dead .n012 .dead .n023 .n0124 .n02
  | .n012 => row t .dead .dead .dead .n0123 .n0124 .n012
  | .n013 => row t .dead .dead .n0123 .dead .n0134 .n013
  | .n014 => row t .dead .dead .n0124 .n0134 .dead .n014
  | .n023 => row t .dead .n0123 .dead .dead .n01234 .n0235
  | .n0123 => row t .dead .dead .dead .dead .n01234 .n01235
  | .n0124 => row t .dead .dead .dead .n01234 .dead .n01245
  | .n0134 => row t .dead .dead .n01234 .dead .dead .n0134
  | .n0235 => row t .dead .n01235 .dead .dead .n012345 .dead
  | .n01234 => row t .dead .dead .dead .dead .dead .n012345
  | .n01235 => row t .dead .dead .dead .dead .n012345 .dead
  | .n01245 => row t .dead .dead .dead .n012345 .dead .dead
  | .n012345 => row t .dead .dead .dead .dead .dead .dead

def reveal : Dor → Letter
  | .n0134 | .n0235 | .n01234 | .n01235 | .n01245 | .n012345 => 0
  | _ => 1

end Dor

/-- Either act on the original instance, enroll, or reveal. All
operations are total and available without restrictions. -/
inductive Command
  | base (o : Op)
  | enroll (t : Ticket)
  | reveal
  deriving DecidableEq, Fintype

abbrev Cell := State × Dor

def step : Command → Cell → Cell × Letter
  | .base o, (s,t) => (((State.step o s).1,t),(State.step o s).2)
  | .enroll v, (s,t) => ((s,t.add v),0)
  | .reveal, (s,t) => ((s,t),t.reveal)

abbrev product : Object := ⟨Cell,Command,Letter,step⟩

abbrev kit (T : Object) (I K V : Type) : Kit := ⟨I,fun _ => T,K,V⟩
abbrev joint (I K V : Type) := kit product I K V

end TruthMines.EqualPower
