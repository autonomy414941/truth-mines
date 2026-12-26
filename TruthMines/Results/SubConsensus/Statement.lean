module

public import TruthMines.Core.Distributed.SharedMemory
public import TruthMines.Core.Distributed.WaitFreeSystems
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.DeriveFintype

/-!
# Statements for a fixed finite type of consensus number one and infinite two-set agreement number
-/

@[expose] public section

namespace TruthMines.Core.Distributed.WaitFreeSystems.System

open TruthMines.Core.Distributed.SharedMemory

/-- Wait-free, helper-free two-set agreement on an unrestricted shared-memory transition system. -/
structure SolvesTwo {P S D : Type} {K : Kit} (M : System P K S D) : Prop where
  live : M.WaitFree
  ordinary : M.Ordinary
  valid : M.Valid
  agree : M.Two

end TruthMines.Core.Distributed.WaitFreeSystems.System

namespace TruthMines.Results.SubConsensus

export Core.Distributed.WaitFreeSystems (Instruction System World)

namespace System
export Core.Distributed.WaitFreeSystems.System
  (init step run Decided Active WaitFree Valid Agrees Two Ordinary Narrow Solves SolvesTwo
   stopped other keep waitFree_of_measure)
end System

open Function
open scoped Classical
open Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems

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

namespace Lift

def next {P D : Type} {K : Kit} (_p : P) : Tree P K D → Instruction P K (Tree P K D) D
  | .done d => .done d
  | .ask c f => .ask c f

def system {P D : Type} {K : Kit} (m : Memory P K) (code : P → D → Tree P K D) :
    System P K (Tree P K D) D :=
  ⟨m,code,next⟩

end Lift

namespace Reduce

variable {P D : Type}

abbrev Triple (P : Type) := Letter → P
abbrev kit (P D : Type) := bank (Triple P) P (Option D)
abbrev Code (P D E : Type) := Tree P (kit P D) E
abbrev Cmd (P D : Type) := Call P (kit P D)

def act (g : Triple P) (o : Op) : Cmd P D := .use g o

def test (g : Triple P) (v : Letter) : Code P D P :=
  .ask (act g (.mark v)) fun _ =>
    .ask (act g (.pulse v)) fun _ =>
      .ask (act g (.pulse v)) fun _ =>
        .ask (act g .read) fun z => .done (g z)

/-- A process participates only if its current candidate belongs to the triple. -/
noncomputable def play (g : Triple P) (p : P) : Code P D P :=
  if h : ∃ v, g v = p then test g (Classical.choose h) else .done p

noncomputable def reduce : List (Triple P) → P → Code P D P
  | [], p => .done p
  | g :: l, p => (play g p).bind (reduce l)

def put (p : P) (v : D) : Code P D P := .ask (.write p (some v)) fun _ => .done p

def get (d : D) (p : P) : Code P D D :=
  .ask .read fun arr => .done ((arr p).getD d)

noncomputable def run (l : List (Triple P)) (p : P) (d : D) : Code P D D :=
  (put p d).bind fun i => (reduce l i).bind (get d)

def init (P D : Type) : Memory P (kit P D) :=
  ⟨fun _ => State.empty,fun _ => none,fun _ => []⟩

/-- All functions from three letters are used as indices. We do not
need an order on processes or a separate enumeration of injections. -/
noncomputable def all (P : Type) [Fintype P] : List (Triple P) :=
  Finset.univ.toList

noncomputable def algorithm (P D : Type) [Fintype P] : System P (kit P D) (Code P D D) D :=
  Lift.system (init P D) (run (all P))

end Reduce

/-- Solve one-process consensus and, for every finite nonempty process
set and every proposal type, two-set agreement. No bank, even with extra
proper-subset helpers, can solve binary consensus for two or more processes. -/
def Claim.power : Prop :=
  (Finite device.State ∧ Finite device.Op ∧ Finite device.Reply) ∧
  ((Reduce.algorithm Unit Bool).Solves ∧ (Reduce.algorithm Unit Bool).Ordinary) ∧
  (∀ (P : Type) [Fintype P] [Nontrivial P] (I K V S : Type)
    (M : System P (bank I K V) S Bool), ¬M.Solves) ∧
  (∀ (P D : Type) [Fintype P] [Nonempty P], (Reduce.algorithm P D).SolvesTwo)

end TruthMines.Results.SubConsensus
