module

public import TruthMines.Core.Distributed.LinearizableObjects
public import TruthMines.Core.Distributed.WaitFreeSystems
public import Mathlib.Data.Fintype.EquivFin

/-!
# Statements for Extracting a Smaller Set Agreement Task from a Deterministic Object

Declares the deterministic linearizable set agreement extraction model (`Test`,
`Local`, `algorithm`, `Solves`) and `Claim.smaller`.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.AgreementExtraction

open scoped Classical
open Finset Function

open Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems
open Core.Distributed.LinearizableObjects

export Core.Distributed.LinearizableObjects (History Table answers DLSA)

namespace DLSA
export Core.Distributed.LinearizableObjects.DLSA (first)
end DLSA

/-- Only the actors in `active` call the instance. Other actors keep their inputs. -/
structure Test (P V I : Type) where
  init : History P V
  active : Finset I
  call : I → P × V
  apart : Set.InjOn (fun i => (call i).1) ↑active

/-- A winner keeps its input. A copier remembers which register supplied its value. -/
inductive Local (I D : Type)
  | start (x : D)
  | ready (x : D)
  | withdraw (x : D)
  | seek (x : D) (todo : List I)
  | win (x : D)
  | copy (q : I) (x : D)

abbrev shared {P V : Type} (f : Table P V) : Object := sharedObject f

/-- One initialized instance and one single-writer register per process. -/
abbrev kit {P V : Type} (f : Table P V) (I D : Type) : Kit := singleObjectKit f I D

abbrev W {P V : Type} (f : Table P V) (I D : Type) := World I (kit f I D) (Local I D)

def algorithm {P V I : Type} [Fintype I] (f : Table P V) (t : Test P V I) (D : Type) :
    System I (kit f I D) (Local I D) D where
  mem := ⟨fun _ => t.init, fun _ => none, fun _ => []⟩
  start _ d := .start d
  next p
    | .start d => .ask (.write p (some d)) fun _ =>
        if p ∈ t.active then .ready d else .win d
    | .ready d => .ask (.use () (t.call p)) fun a =>
        if a = f t.init (t.call p) then .win d else .withdraw d
    | .withdraw d => .ask (.write p none) fun _ => .seek d univ.toList
    | .seek d (q :: qs) => .ask .read fun r =>
        match r q with
        | some e => .copy q e
        | none => .seek d qs
    | .seek d [] => .done d
    | .win d | .copy _ d => .done d

abbrev Uses {P V I D S : Type} {f : Table P V} (M : System I (kit f I D) S D) (u : I → D)
    (l : List I) (p : I) (a : P × V) : Prop :=
  Core.Distributed.LinearizableObjects.UsesPort f M u l p a

/-- Different actors never use the same port, even in different executions. -/
abbrev DisjointPorts {P V I D S : Type} {f : Table P V} (M : System I (kit f I D) S D) : Prop :=
  Core.Distributed.LinearizableObjects.DisjointPorts f M

def AtMostOnce {P V I D S : Type} {f : Table P V} (M : System I (kit f I D) S D) : Prop :=
  ∀ u l p a, Uses M u l p a → ∀ r b, ¬Uses M u (l ++ p :: r) p b

/-- Each read uses exactly one specified location. -/
abbrev Narrow {P V I D : Type} {f : Table P V} (M : System I (kit f I D) (Local I D) D) : Prop :=
  M.Narrow

/-- The implementation can use any finite initialization. Registers must
start empty, there are no log calls, and all reads address a single register. -/
structure Solves {P V I D : Type} {f : Table P V}
    (M : System I (kit f I D) (Local I D) D) (j : ℕ) : Prop where
  registers : ∀ i, M.mem.regs i = none
  ordinary : M.Ordinary
  narrow : Narrow M
  once : AtMostOnce M
  disjoint : DisjointPorts M
  progress : M.WaitFree
  valid : ∀ u l p d, M.Decided (M.run u l) p d → ∃ q ∈ l, d = u q
  agree : ∀ u l, ∃ s : Finset D, s.card ≤ j ∧
    ∀ p d, M.Decided (M.run u l) p d → d ∈ s

/-- Every deterministic linearizable set agreement object with `n` ports,
at least `n` proposal values, and decision bound `k` permits `j`-set agreement
for `j + 1` processes if `0 < j < k` and `n ≥ (j + 1) · 2^(k - j)`.
One initialized instance and one register per process suffice. -/
def Claim.smaller : Prop :=
  ∀ {P V : Type} {f : Table P V} {j k : ℕ} [Fintype P],
    DLSA f k → (P ↪ V) → 0 < j → j < k → (j + 1) * 2 ^ (k - j) ≤ Fintype.card P →
    ∃ t : Test P V (Fin (j + 1)), t.init.length ≤ k - j ∧
      ∀ D : Type, Solves (algorithm f t D) j

end TruthMines.Results.AgreementExtraction
