module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Anonymous binary consensus with readable binary swaps

Write n = k+1. The processes have names in schedules, but cannot
consult those names. Each has one private input bit. There are exactly
2k shared bits and no other shared storage. An instruction can read
a single bit or replace one bit and receive its former contents.
-/

@[expose] public section

namespace TruthMines.Results.BitConsensus

abbrev Worker (k : ℕ) := Fin (k+1)
abbrev Bit (k : ℕ) := Fin (2*k)
abbrev Word (k : ℕ) := Bit k → Bool
abbrev Input (k : ℕ) := Worker k → Bool
abbrev Schedule (k : ℕ) := ℕ → Worker k

inductive Op (k : ℕ) (S : Type)
  | read (x : Bit k) (resume : Bool → S)
  | swap (x : Bit k) (value : Bool) (resume : Bool → S)
  | done (value : Bool)

structure Protocol (k : ℕ) (S : Type) where
  initial : Word k
  start : Bool → S
  next : S → Op k S

structure State (k : ℕ) (S : Type) where
  mem : Word k
  pc : Worker k → S

namespace Protocol

variable {k : ℕ} {S : Type} (M : Protocol k S)

def step (c : State k S) (i : Worker k) : State k S :=
  match M.next (c.pc i) with
  | .read x f => ⟨c.mem, Function.update c.pc i (f (c.mem x))⟩
  | .swap x v f => ⟨Function.update c.mem x v, Function.update c.pc i (f (c.mem x))⟩
  | .done _ => c

def run (a : Input k) (σ : Schedule k) : ℕ → State k S
  | 0 => ⟨M.initial,fun i => M.start (a i)⟩
  | t+1 => M.step (run a σ t) (σ t)

def Returns (a : Input k) (σ : Schedule k) (t : ℕ) (i : Worker k) (v : Bool) : Prop :=
  M.next ((M.run a σ t).pc i) = .done v

/-- All returns in the schedule agree and come from participants
that took a step before the respective return. -/
def Safe : Prop :=
  ∀ a σ t i v, M.Returns a σ t i v →
    (∃ s < t, a (σ s) = v) ∧ ∀ u j w, M.Returns a σ u j w → v = w

/-- Every process eventually scheduled alone returns, even if it
starts or resumes after a prefix with arbitrary interference. -/
def ObstructionFree : Prop :=
  ∀ a σ t i, (∀ s ≥ t, σ s = i) → ∃ u ≥ t, ∃ v, M.Returns a σ u i v

end Protocol

def Possible (k : ℕ) : Prop :=
  ∃ (S : Type) (M : Protocol k S), M.Safe ∧ M.ObstructionFree

/-! ## Claims -/

/-- Anonymous obstruction-free binary consensus with `2n - 2`
readable binary swap objects, for all `n ≥ 2`. -/
def Claim.upper : Prop :=
  ∀ (n : ℕ), 2 ≤ n → Possible (n - 1)

end TruthMines.Results.BitConsensus
