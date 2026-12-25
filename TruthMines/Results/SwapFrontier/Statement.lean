module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Fin

/-!
# Statements for the Exact Swap-Only Space Complexity of k-Set Agreement

Declares the swap-only protocol model (`Action`, `Protocol`, `State`,
`Protocol.Safe`, `Protocol.ObstructionFree`, `Possible`) and the two claims
`Claim.frontier` and `Claim.sharp`.
-/

@[expose] public section

namespace TruthMines.Results.SwapFrontier

open Finset Function

inductive Action (m : ℕ) (S : Type)
  | internal (s : S)
  | swap (a : Fin m) (post : ℕ) (resume : ℕ → S)

structure Protocol (n m : ℕ) (S : Type) where
  initial : Fin m → ℕ
  start : Fin n → ℕ → S
  next : Fin n → S → Action m S
  output : Fin n → S → Option ℕ

structure State (n m : ℕ) (S : Type) where
  mem : Fin m → ℕ
  pc : Fin n → S

namespace Protocol

variable {n m : ℕ} {S : Type} (P : Protocol n m S)

def first (u : Fin n → ℕ) : State n m S := ⟨P.initial, fun i => P.start i (u i)⟩

def step (x : State n m S) (i : Fin n) : State n m S :=
  if P.output i (x.pc i) = none then
    match P.next i (x.pc i) with
    | .internal s => ⟨x.mem, update x.pc i s⟩
    | .swap a post f => ⟨update x.mem a post, update x.pc i (f (x.mem a))⟩
  else x

def run (u : Fin n → ℕ) (w : List (Fin n)) : State n m S :=
  w.foldl P.step (P.first u)

def result (u : Fin n → ℕ) (w : List (Fin n)) (i : Fin n) : Option ℕ :=
  P.output i ((P.run u w).pc i)

/-- All returns in every finite execution, with participation at return time. -/
def Safe (k : ℕ) : Prop :=
  ∀ u w, ∃ V : Finset ℕ, V.card ≤ k ∧
    ∀ a b, w = a ++ b → ∀ i d, P.result u a i = some d →
      d ∈ V ∧ ∃ j ∈ a, u j = d

def ObstructionFree : Prop :=
  ∀ u w i, ∃ t d, P.result u (w ++ List.replicate t i) i = some d

end Protocol

def Possible (n m k : ℕ) : Prop :=
  ∃ (S : Type) (P : Protocol n m S), P.Safe k ∧ P.ObstructionFree

/-- A bank of `m` swap objects suffices for deterministic obstruction-free
`k`-set agreement among `n` processes iff `n ≤ k * (m + 1)`. -/
def Claim.frontier : Prop :=
  ∀ {n m k : ℕ}, Possible n m k ↔ n ≤ k * (m + 1)

/-- The minimum space, in whole swap objects. -/
def Claim.sharp : Prop :=
  ∀ {n m k : ℕ}, 0 < n → 0 < k → (Possible n m k ↔ (n - 1) / k ≤ m)

end TruthMines.Results.SwapFrontier
