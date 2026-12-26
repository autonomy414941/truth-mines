module

public import TruthMines.Results.TwoShot.Statement
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Sigma

/-!
# Statement for the Two-Shot Consensus Hierarchy Separation
-/

@[expose] public section

namespace TruthMines.Results.TwoShotSeparation

open TruthMines.Results.TwoShot
open Function
open scoped Classical

export Core.Distributed.SharedMemory (OrdinaryCall)
export Core.Distributed.SharedMemory.Tree (Ordinary)

/-- Wait-free consensus with register snapshots, blind writes, and at most
two calls per physical process per instance from the collection C. -/
def CanSolve (P : Type) (C : Set Object) : Prop :=
  ∃ K : Kit, (∀ i, K.obj i ∈ C) ∧ ∃ M : Protocol P K, M.Solves ∧ ∀ i u, Ordinary (M.code i u)

inductive Stage
  | empty
  | one (winner : Bool)
  | two (winner spoiled : Bool)
  | many (winner : Bool)
  deriving DecidableEq, Fintype

inductive Op
  | mark (team : Bool)
  | probe (side : Bool)
  deriving DecidableEq, Fintype

/-- All marks are silent. With two marks a false probe spoils subsequent
true probes. The third mark makes the original winner permanently visible. -/
def gateStep : Op → Stage → Stage × Bool
  | .mark b, .empty => (.one b, false)
  | .mark _, .one w => (.two w false, false)
  | .mark _, .two w _ => (.many w, false)
  | .mark _, .many w => (.many w, false)
  | .probe b, .empty => (.empty, b)
  | .probe b, .one w => (.one w, b)
  | .probe false, .two w _ => (.two w true, w)
  | .probe true, .two w h => (.two w h, if h then false else w)
  | .probe _, .many w => (.many w, w)

def gate : Object := ⟨Stage, Op, Bool, gateStep⟩

inductive Slot
  | free
  | held (v : Bool)
  | spent
  deriving DecidableEq, Fintype

/-- Only the first two callers receive the first argument. -/
def pairStep (v : Bool) : Slot → Slot × Bool
  | .free => (.held v, v)
  | .held u => (.spent, u)
  | .spent => (.spent, false)

def pair : Object := ⟨Slot, Bool, Bool, pairStep⟩

/-- Two fixed finite unrestricted types at levels one and two of the
two-shot hierarchy jointly solve consensus for every finite number of
processes. The bank size may depend on the process count. -/
def Claim.separation : Prop :=
  (CanSolve Unit {gate} ∧ ∀ (P : Type) [Fintype P], 1 < Fintype.card P → ¬CanSolve P {gate}) ∧
  (CanSolve Bool {pair} ∧ ∀ (P : Type) [Fintype P], 2 < Fintype.card P → ¬CanSolve P {pair}) ∧
  ∀ (P : Type) [Fintype P] [Nonempty P], CanSolve P {gate, pair}

end TruthMines.Results.TwoShotSeparation
