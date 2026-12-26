module

public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Function.Basic

/-!
# Deterministic shared-state protocol definitions

Each action chooses a deterministic transformation of the shared
state. Its label and private reply may depend on the pre-update memory.
-/

@[expose] public section

namespace TruthMines.Results.Interference

open Finset Function

inductive Action (D S U V : Type)
  | done (value : D)
  | act (update : V → U) (resume : V → S)

structure Protocol (P D S U V : Type) where
  initial : V
  change : U → V → V
  start : P → D → S
  next : P → S → Action D S U V

structure State (P D S V : Type) where
  input : P → D
  mem : V
  pc : P → S
  time : ℕ

namespace Protocol

variable {P D S U V : Type} [DecidableEq P] (M : Protocol P D S U V)

def init (u : P → D) : State P D S V := ⟨u,M.initial,fun i => M.start i (u i),0⟩

def step (i : P) (x : State P D S V) : State P D S V :=
  match M.next i (x.pc i) with
  | .done _ => x
  | .act a f => ⟨x.input,M.change (a x.mem) x.mem,update x.pc i (f x.mem),x.time+1⟩

inductive Exec : State P D S V → State P D S V → Prop
  | refl (x) : Exec x x
  | cons {x y} (i : P) : Exec (M.step i x) y → Exec x y

def Reach (x : State P D S V) : Prop := ∃ u, M.Exec (M.init u) x

def Returns (x : State P D S V) (d : D) : Prop := ∃ i, M.next i (x.pc i) = .done d

def Safe (k : ℕ) : Prop :=
  ∀ x, M.Reach x → ∀ O : Finset D, (∀ d ∈ O, M.Returns x d) →
    O.card ≤ k ∧ ∀ d ∈ O, ∃ i, x.input i = d

def WaitFree : Prop :=
  ∀ (u : P → D) (sched : ℕ → P) (x : ℕ → State P D S V),
    x 0 = M.init u → (∀ n, x (n+1) = M.step (sched n) (x n)) →
    ∀ i, (∀ n, ∃ t ≥ n, sched t = i) → ∃ n d, M.next i ((x n).pc i) = .done d

end Protocol

end TruthMines.Results.Interference
