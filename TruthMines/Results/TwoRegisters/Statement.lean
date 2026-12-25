module

public import Mathlib.Data.Fintype.Card

/-!
# Statements for Two-Register 2-Obstruction-Free 2-Set Agreement

Declares the three-process, two-register read/write shared-memory model
(`Name`, `Slot`, `Protocol`, `Protocol.Safe`, `Protocol.TwoFree`, `Protocol.Bounded`,
`TwoPossible`) and the refutation `Claim.counterexample`.
-/

@[expose] public section

namespace TruthMines.Results.TwoRegisters

inductive Name | red | green | blue
  deriving DecidableEq, Inhabited, Repr

inductive Slot | left | right
  deriving DecidableEq, Inhabited, Repr

instance : Fintype Name := ⟨{.red, .green, .blue}, fun i => by cases i <;> simp⟩
instance : Fintype Slot := ⟨{.left, .right}, fun i => by cases i <;> simp⟩

abbrev Bank (V : Type) := Slot → V
abbrev Schedule := ℕ → Option Name

variable {V S D : Type}

/-- Ordinary atomic read/write shared memory. -/
inductive Instruction (V S D : Type)
  | read (where_ : Slot) (resume : V → S)
  | write (where_ : Slot) (value : V) (resume : S)
  | done (value : D)

structure Protocol (V S D : Type) where
  initial : Bank V
  start : Name → D → S
  next : Name → S → Instruction V S D

structure State (V S : Type) where
  mem : Bank V
  pc : Name → S

def State.change (c : State V S) (i : Name) (s : S) (m : Bank V) : State V S :=
  ⟨m, Function.update c.pc i s⟩

namespace Protocol

variable (M : Protocol V S D)

def step (c : State V S) : Option Name → State V S
  | none => c
  | some i =>
    match M.next i (c.pc i) with
    | .read a k => c.change i (k (c.mem a)) c.mem
    | .write a v s => c.change i s (Function.update c.mem a v)
    | .done _ => c

def run (input : Name → D) (σ : Schedule) : ℕ → State V S
  | 0 => ⟨M.initial, fun i => M.start i (input i)⟩
  | n + 1 => M.step (run input σ n) (σ n)

/-- All returns in every finite prefix, with participation at return time. -/
def Safe (k : ℕ) : Prop :=
  ∀ input σ t, ∃ out : Finset D, out.card ≤ k ∧
    ∀ i d u, u ≤ t → M.next i ((M.run input σ u).pc i) = .done d →
      d ∈ out ∧ ∃ j v, v < u ∧ σ v = some j ∧ input j = d

/-- After an arbitrary prefix, at most two processes are scheduled.
Every one scheduled infinitely often must return. -/
def TwoFree : Prop :=
  ∀ input σ, (∃ i t, ∀ u ≥ t, σ u ≠ some i) →
    ∀ j, (∀ t, ∃ u ≥ t, σ u = some j) →
      ∃ t d, M.next j ((M.run input σ t).pc j) = .done d

/-- At most n further steps by nonterminal processes are possible
while the specified name is absent. -/
def Budget (absent : Name) : ℕ → State V S → Prop
  | 0, c => ∀ j, j ≠ absent → ∃ d, M.next j (c.pc j) = .done d
  | n + 1, c => ∀ j, j ≠ absent → (∀ d, M.next j (c.pc j) ≠ .done d) →
      Budget absent n (M.step c (some j))

/-- The budget can depend on the configuration reached by the prefix. -/
def Bounded : Prop :=
  ∀ input σ t absent, ∃ n, M.Budget absent n (M.run input σ t)

end Protocol

/-- Solvability for n = 3, k = x = 2.
There are exactly two fixed addresses. -/
def TwoPossible (D : Type) : Prop :=
  ∃ (V S : Type) (M : Protocol V S D), M.Safe 2 ∧ M.TwoFree ∧ M.Bounded

/-- The case n = 3, k = x = 2, for arbitrary proposal values.
The two registers have unbounded capacity. -/
def Claim.counterexample : Prop :=
  Fintype.card Name = 3 ∧ Fintype.card Slot = 2 ∧
  Fintype.card Slot < Fintype.card Name - 2 + 2 ∧
  ∀ D : Type, Nonempty D → TwoPossible D

end TruthMines.Results.TwoRegisters
