module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Sum

/-!
# Statements for Linear-Space n-Valued Consensus Using Binary Registers

Formal specification of one-shot named `n`-process `n`-valued obstruction-free
consensus using individual single-bit read/write registers.
-/

@[expose] public section

namespace TruthMines.Results.CodedConsensus

abbrev Input (n : ℕ) := Fin n → Fin n

inductive Op (n : ℕ) (A S : Type)
  | read (address : A) (resume : Bool → S)
  | write (address : A) (value : Bool) (resume : S)
  | done (value : Fin n)

structure Protocol (n : ℕ) (A S : Type) where
  start : S
  next : Fin n → Fin n → S → Op n A S

structure State (n : ℕ) (A S : Type) where
  mem : A → Bool
  pc : Fin n → S

namespace Protocol

variable {n : ℕ} {A S : Type} [DecidableEq A] (P : Protocol n A S)

def step (input : Input n) (c : State n A S) (i : Fin n) : State n A S :=
  match P.next i (input i) (c.pc i) with
  | .read a k => ⟨c.mem, Function.update c.pc i (k (c.mem a))⟩
  | .write a v s => ⟨Function.update c.mem a v, Function.update c.pc i s⟩
  | .done _ => c

def run (input : Input n) (w : List (Fin n)) : State n A S :=
  w.foldl (P.step input) ⟨fun _ => false, fun _ => P.start⟩

def Returns (input : Input n) (w : List (Fin n)) (i d : Fin n) : Prop :=
  P.next i (input i) ((P.run input w).pc i) = .done d

/-- All returns, including those at earlier prefixes, agree. At return
time the proposal must already have a participating owner. -/
def Safe : Prop :=
  ∀ input w, ∃ d, ∀ u v, w = u ++ v → ∀ i e, P.Returns input u i e →
    e = d ∧ ∃ j ∈ u, input j = e

def ObstructionFree : Prop :=
  ∀ input w i, ∃ t d, P.Returns input (w ++ List.replicate t i) i d

end Protocol

/-- There are at most `26*n` shared bits, with no bound on private space. -/
def Linear (n : ℕ) : Prop :=
  ∃ (A S : Type) (_ : Fintype A) (_ : DecidableEq A) (P : Protocol n A S),
    Fintype.card A ≤ 26 * n ∧ P.Safe ∧ P.ObstructionFree

/-! ## Claims -/

/-- For every positive n, named n-process n-valued obstruction-free
consensus is solvable with at most 26n shared binary registers. -/
def Claim.linear : Prop :=
  ∀ (n : ℕ), 0 < n → Linear n

end TruthMines.Results.CodedConsensus
