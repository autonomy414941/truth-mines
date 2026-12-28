module

public import TruthMines.Results.SwapCodes.Statement

/-!
# Statements for Binary Swap-Only Consensus Upper and Order Bounds

Formal specification of consensus with binary swap-only objects and the
matching `Θ(n + log q)` order bound against `SwapCodes`.
-/

@[expose] public section

namespace TruthMines.Results.SwapUpper

open Function

variable {n q : ℕ}

abbrev Input (n q : ℕ) := Fin n → Fin q

inductive Op (n q : ℕ) (A S : Type)
  | swap (x : A) (b : Bool) (f : Bool → S)
  | signal (j : Fin n) (b : Bool) (f : Bool → S)
  | done (v : Fin q)

structure State (n : ℕ) (A S : Type) where
  mem : A → Bool
  flags : Fin n → Bool
  pc : Fin n → S

structure Protocol (n q : ℕ) (A S : Type) where
  start : S
  next : Fin n → Fin q → S → Op n q A S

namespace Protocol

variable {A S : Type} [DecidableEq A] (M : Protocol n q A S)

def step (a : Input n q) (c : State n A S) (i : Fin n) : State n A S :=
  match M.next i (a i) (c.pc i) with
  | .swap x b f => ⟨update c.mem x b,c.flags,update c.pc i (f (c.mem x))⟩
  | .signal j b f => ⟨c.mem,update c.flags j b,update c.pc i (f (c.flags j))⟩
  | .done _ => c

def run (a : Input n q) (w : List (Fin n)) :=
  w.foldl (M.step a) ⟨fun _ => false,fun _ => false,fun _ => M.start⟩

def Returns (a : Input n q) (w : List (Fin n)) (i : Fin n) (v : Fin q) :=
  M.next i (a i) ((M.run a w).pc i) = .done v

def Safe : Prop :=
  ∀ a w i v, M.Returns a w i v →
    (∃ j ∈ w, a j = v) ∧ ∀ u j d, M.Returns a (w ++ u) j d → d = v

def ObstructionFree : Prop :=
  ∀ a w i, ∃ t v, M.Returns a (w ++ List.replicate t i) i v

end Protocol

def Possible (n q m : ℕ) : Prop :=
  ∃ (A S : Type) (_ : Fintype A) (_ : DecidableEq A) (M : Protocol n q A S),
    Fintype.card A + n ≤ m ∧ M.Safe ∧ M.ObstructionFree

/-! ## Claims -/

/-- A deterministic obstruction-free consensus algorithm using
only binary swap objects, for every alphabet of size at most 2^h. -/
def Claim.upper : Prop :=
  ∀ (n q h : ℕ), q ≤ 2^h → Possible n q (25*n + 3*h + 1)

/-- A deterministic implementation using at most m binary swaps
exists for some m ≤ 25n + 3h + 1 when q proposals fit in h bits.
Every implementation on b bits must have 2b ≥ 3(n-1) and 2^b ≥ q+1,
even allowing private choices and existential solo termination. -/
def Claim.bounds : Prop :=
  ∀ (n q h : ℕ), 2 ≤ n → 2 ≤ q → q ≤ 2^h →
    (∃ (m : ℕ) (S : Type) (M : SwapCodes.Protocol n m 0 q S Unit),
      m ≤ 25*n + 3*h + 1 ∧ M.Safe ∧ M.SoloTerminating) ∧
    ∀ (b : ℕ) (S C : Type) (M : SwapCodes.Protocol n b 0 q S C),
      M.Safe → M.SoloTerminating → 3 * (n-1) ≤ 2*b ∧ q+1 ≤ 2^b

end TruthMines.Results.SwapUpper
