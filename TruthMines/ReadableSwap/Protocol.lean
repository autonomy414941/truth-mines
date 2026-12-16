module

public import TruthMines.SetAgreement.Protocol

/-!
# One-shot agreement using readable swap objects

Each operation can inspect the whole bank without changing it, or
atomically replace one entry and receive its old value. This includes
single-object reads. A worker can record its name at initialization.
All workers invoke before any instruction, with private proposals.
-/

@[expose] public section

namespace TruthMines.ReadableSwap

open SetAgreement (State)

variable {P A V S D : Type}

inductive Op (A V S D : Type) where
  | read (resume : (A → V) → S)
  | swap (address : A) (value : V) (resume : V → S)
  | decided (value : D)

structure Model (P A V S D : Type) where
  initial : A → V
  start : P → D → S
  next : S → Op A V S D

namespace Model

variable (M : Model P A V S D)

def init (input : P → D) : State P A V S :=
  ⟨M.initial, fun i => M.start i (input i)⟩

def Has (c : State P A V S) (d : D) : Prop :=
  ∃ i, M.next (c.pc i) = .decided d

variable [DecidableEq P] [DecidableEq A]

def tick (c : State P A V S) (i : P) : State P A V S :=
  match M.next (c.pc i) with
  | .read f => ⟨c.mem, Function.update c.pc i (f c.mem)⟩
  | .swap a v f => ⟨Function.update c.mem a v, Function.update c.pc i (f (c.mem a))⟩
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

/-- Each named worker can finish by running alone after every finite prefix. -/
def ObstructionFree : Prop := ∀ c, M.Reachable c → ∀ i, ∃ n d,
  M.next ((M.run c (List.replicate n i)).pc i) = .decided d

/-- Validity and the bound on distinct decisions hold at every finite prefix. -/
def Safe (k : ℕ) : Prop :=
  ∀ (input : P → D) (w : List P), ∃ outputs : Finset D,
    outputs.card ≤ k ∧
    ∀ d, M.Has (M.run (M.init input) w) d → d ∈ outputs ∧ ∃ i, input i = d

end Model

end TruthMines.ReadableSwap
