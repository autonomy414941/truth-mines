module

public import TruthMines.CodedConsensus.Distance

/-!
# Consensus with only binary swaps

The shared bits have two disjoint address ranges A and Fin n.
Their only operation atomically posts a bit and returns its
previous value. Both ranges start at zero. There is no separate
read or shared control. Local code can use a process name and
its fixed proposal from a q-element set.
-/

@[expose] public section

namespace TruthMines.SwapUpper

open Finset Function
open CodedConsensus
  (Bits gap errors gap_self gap_comm gap_triangle gap_change gap_correct mem_errors)

variable {n q l : ℕ} {i j : Fin n} {v d : Fin q}

noncomputable section

abbrev Input (n q : ℕ) := Fin n → Fin q

inductive Op (n q : ℕ) (A S : Type)
  | swap (x : A) (b : Bool) (f : Bool → S)
  | signal (j : Fin n) (b : Bool) (f : Bool → S)
  | done (v : Fin q)

structure State (n : ℕ) (A S : Type) where
  mem : Bits A
  flags : Bits (Fin n)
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

end

end TruthMines.SwapUpper
