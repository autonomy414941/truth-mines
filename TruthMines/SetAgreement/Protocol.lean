module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Function.Basic

/-!
# One-shot set agreement with a fixed bank of registers

The bank is the only shared state. An instruction can inspect the whole
bank, or blindly replace one entry and continue in a prescribed state.
In particular its continuation after a write cannot inspect the old value.
An ordinary read of address a is an inspection whose continuation depends
only on the value at a. Private computation can ignore the bank.

The lower-bound problem can be tested on schedules in which every process
invokes before the first instruction. In this model the input assignment
is private and all invocations have already occurred. Each finite list
chooses the processes that take the next steps. A process may be absent
from this list, stop partway through it, or resume after any finite delay.
-/

@[expose] public section

namespace TruthMines.SetAgreement

variable {P A V S D : Type}

/-- Addresses, register contents, local states and decision values can
all have unrelated types. There is no effective-computation restriction. -/
inductive Instruction (A V S D : Type) where
  | inspect (resume : (A → V) → S)
  | write (address : A) (value : V) (resume : S)
  | decided (value : D)

structure Protocol (P A V S D : Type) where
  initial : A → V
  start : P → D → S
  next : S → Instruction A V S D

structure State (P A V S : Type) where
  mem : A → V
  pc : P → S

namespace Protocol

variable (M : Protocol P A V S D)

def init (input : P → D) : State P A V S :=
  ⟨M.initial, fun i => M.start i (input i)⟩

def Has (c : State P A V S) (d : D) : Prop :=
  ∃ i, M.next (c.pc i) = .decided d

variable [DecidableEq P] [DecidableEq A]

def tick (c : State P A V S) (i : P) : State P A V S :=
  match M.next (c.pc i) with
  | .inspect f => ⟨c.mem, Function.update c.pc i (f c.mem)⟩
  | .write a v t => ⟨Function.update c.mem a v, Function.update c.pc i t⟩
  | .decided _ => c

def run (c : State P A V S) : List P → State P A V S
  | [] => c
  | i :: w => run (M.tick c i) w

theorem run_append (c : State P A V S) (u v : List P) :
    M.run c (u ++ v) = M.run (M.run c u) v := by
  induction u generalizing c with
  | nil => rfl
  | cons i u ih => exact ih (M.tick c i)

def Reachable (c : State P A V S) : Prop :=
  ∃ input w, M.run (M.init input) w = c

def Solo (c : State P A V S) (i : P) : Prop :=
  ∃ n d, M.next ((M.run c (List.replicate n i)).pc i) = .decided d

/-- Each participating process can finish from every reachable state
when scheduled alone. No common bound on these solo lengths is imposed. -/
def ObstructionFree : Prop := ∀ c, M.Reachable c → ∀ i, M.Solo c i

/-- Agreement and validity are required at every finite prefix, even when
some processes have not yet decided. -/
def Safe (k : ℕ) : Prop :=
  ∀ (input : P → D) (w : List P), ∃ outputs : Finset D,
    outputs.card ≤ k ∧
    ∀ d, M.Has (M.run (M.init input) w) d → d ∈ outputs ∧ ∃ i, input i = d

end Protocol

/-- The assertion of the sharp register lower bound, with arbitrary
register and private state types and all processes invoked at the outset.
This definition makes no assumption that the bound holds. -/
def Sharp : Prop :=
  ∀ {n k r : ℕ} (_ : 0 < k) (_ : k < n) {V S : Type}
    (M : Protocol (Fin n) (Fin r) V S (Fin n)),
    M.Safe k → M.ObstructionFree → n - k + 1 ≤ r

end TruthMines.SetAgreement
