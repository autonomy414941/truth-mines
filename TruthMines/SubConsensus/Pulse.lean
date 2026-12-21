module

public import TruthMines.Core.Distributed.SharedMemory
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.DeriveFintype

/-!
# A finite object exposing one of two stored choices at a time
-/

@[expose] public section

namespace TruthMines.SubConsensus

open Function
open scoped Classical
open Core.Distributed.SharedMemory

abbrev Letter := Fin 3

inductive Op
  | mark (v : Letter)
  | pulse (v : Letter)
  | read
  deriving DecidableEq, Fintype

/-- In a full buffer the fields are the oldest mark and the minimum of
the oldest two. A first pulse seals the choices, a second exposes the
first, and all later pulses exchange the visible and hidden choices. -/
inductive State
  | empty
  | one (a : Letter)
  | full (a b : Letter)
  | sealed (a b : Letter)
  | live (a b : Letter)
  deriving DecidableEq, Fintype

namespace State

def mark (v : Letter) : State → State
  | .empty => .one v
  | .one a => .full a (min a v)
  | s => s

def pulse (v : Letter) : State → State
  | .empty => .sealed 0 v
  | .one a => .sealed a v
  | .full a b => .sealed a b
  | .sealed a b => .live a b
  | .live a b => .live b a

def read : State → Letter
  | .live a _ => a
  | _ => 0

def step : Op → State → State × Letter
  | .mark v, s => (s.mark v,0)
  | .pulse v, s => (s.pulse v,0)
  | .read, s => (s,s.read)

end State

def device : Object := ⟨State,Op,Letter,State.step⟩

/-- Any number of independently initialized instances and an array of
registers. The register names and message alphabet are arbitrary. -/
abbrev bank (I Key Msg : Type) : Kit := ⟨I,fun _ => device,Key,Msg⟩

end TruthMines.SubConsensus
