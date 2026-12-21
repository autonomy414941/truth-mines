module

public import TruthMines.Core.Distributed.WaitFreeSystems

/-!
# Linearizable sequential specifications and disjoint-port shared-object kits

This module provides sequential specifications for deterministic linearizable $k$-set agreement
objects (`History`, `Table`, `answers`, `DLSA`, `DLSA.first`), single-instance shared-memory
wrappers (`sharedObject`, `singleObjectKit`), and disjoint-port access predicates (`UsesPort`,
`DisjointPorts`).
-/

@[expose] public noncomputable section

namespace TruthMines.Core.Distributed.LinearizableObjects

open scoped Classical
open Finset Function
open TruthMines.Core.Distributed.SharedMemory
open TruthMines.Core.Distributed.WaitFreeSystems

/-- A call specifies both the port and the proposal. Histories put the newest call first. -/
abbrev History (P V : Type) := List (P × V)

/-- The reply at every prefix may depend on all preceding arguments and ports. -/
abbrev Table (P V : Type) := History P V → P × V → V

variable {P V I D S : Type} {k : ℕ}

/-- Set of all replies returned along a sequential call history. -/
def answers (f : Table P V) : History P V → Finset V
  | [] => ∅
  | a :: h => insert (f h a) (answers f h)

/-- Sequential specification of a deterministic linearizable $k$-set agreement object. -/
structure DLSA (f : Table P V) (k : ℕ) : Prop where
  valid : ∀ h a, f h a = a.2 ∨ ∃ b ∈ h, f h a = b.2
  bound : ∀ h, (answers f h).card ≤ k

/-- On an empty history, a valid linearizable set-agreement object echoes the caller's proposal. -/
theorem DLSA.first {f : Table P V} (hf : DLSA f k) (a : P × V) :
    f [] a = a.2 := by
  simpa using hf.valid [] a

/-- Deterministic `Object` realization of a sequential history-response table `f`. -/
abbrev sharedObject (f : Table P V) : Object where
  State := History P V
  Op := P × V
  Reply := V
  run a h := (a :: h, f h a)

/-- One shared instance of `f` paired with one `Option Msg` register per process in `I`. -/
abbrev singleObjectKit (f : Table P V) (I Msg : Type) : Kit :=
  ⟨Unit, fun _ => sharedObject f, I, Option Msg⟩

/-- Whether actor `p` is poised to invoke `a : P × V` on the single shared object after `l`. -/
def UsesPort {Msg : Type} (f : Table P V) (M : System I (singleObjectKit f I Msg) S D)
    (u : I → D) (l : List I) (p : I) (a : P × V) : Prop :=
  ∃ g, M.next p ((M.run u l).pc p) = .ask (.use () a) g

/-- Distinct actors never invoke the same port `.1`, even across distinct executions. -/
def DisjointPorts {Msg : Type} (f : Table P V)
    (M : System I (singleObjectKit f I Msg) S D) : Prop :=
  ∀ u v l r p q a b,
    UsesPort f M u l p a → UsesPort f M v r q b → a.1 = b.1 → p = q

end TruthMines.Core.Distributed.LinearizableObjects
