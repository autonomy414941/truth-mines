module

public import TruthMines.Results.SetAgreement.Statement

/-!
# Statements for space lower bound on readable swaps

Declares the one-shot readable-swap protocol model (`Op`, `Model`, `Model.init`, `Model.Has`,
`Model.tick`, `Model.run`, `Model.Reachable`, `Model.ObstructionFree`, `Model.Safe`) and the
space lower bound `Claim.lower`.
-/

@[expose] public section

namespace TruthMines.Results.ReadableSwap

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

/-- An n-process obstruction-free one-shot k-set agreement algorithm
on r readable swaps must satisfy n < (k+1)(k+3)(r+1)². -/
def Claim.lower : Prop :=
  ∀ {V S : Type} {n k r : ℕ} {D : Type} [Fintype D], k < Fintype.card D →
    ∀ (M : Model (Fin n) (Fin r) V S D), M.Safe k → M.ObstructionFree →
    n < (k + 1) * (k + 3) * (r + 1) ^ 2

end TruthMines.Results.ReadableSwap
