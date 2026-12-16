module

public import TruthMines.Interference.Protocol

/-!
# Unrestricted writes with atomic observations along directed edges
-/

@[expose] public noncomputable section

namespace TruthMines.ReadNext

open scoped Classical
open Finset Function

open Interference

/-- Each instruction is a permanent return, a read without a write, or a
write to one vertex with a reply computed from its out-neighbors. -/
inductive Op {A : Type} (E : A → A → Prop) (W D S : Type)
  | done (result : D)
  | inspect (resume : (A → W) → S)
  | post (dst : A) (payload : W) (resume : ((b : A) → E dst b → W) → S)

structure Program (P D S : Type) {A : Type} (E : A → A → Prop) (W : Type) where
  initial : A → W
  start : P → D → S
  op : P → S → Op E W D S

abbrev Edit (A W : Type) := Option (A × W)
abbrev Event (P A W : Type) := P × Edit A W

variable {P A W D S : Type} {E : A → A → Prop}

def change [DecidableEq A] : Edit A W → (A → W) → A → W
  | none, m => m
  | some (a,v), m => update m a v

def Op.encode : Op E W D S → Action D S (Edit A W) (A → W)
  | .done d => .done d
  | .inspect f => .act (fun _ => none) f
  | .post a v f => .act (fun _ => some (a,v)) (fun m => f (fun b _ => m b))

def Program.machine [DecidableEq A] (M : Program P D S E W) :
    Protocol P D S (Edit A W) (A → W) where
  initial := M.initial
  start := M.start
  next i s := (M.op i s).encode
  change := change

/-- A short cycle is equivalently witnessed by a small nonempty finite
set with no sink in its induced subgraph. -/
def NoShort (E : A → A → Prop) (d : ℕ) :=
  ∀ s : Finset A, s.Nonempty → s.card < d → ∃ a ∈ s, ∀ b ∈ s, ¬ E a b

def advance {d : ℕ} (i : Fin d) : Fin d :=
  ⟨(i.val + 1) % d, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- An embedded directed cycle. Extra edges among its vertices are allowed. -/
structure Ring (E : A → A → Prop) (d : ℕ) where
  vertex : Fin d ↪ A
  edge : ∀ i, E (vertex i) (vertex (advance i))

structure Girth (E : A → A → Prop) (d : ℕ) : Prop where
  length : 2 ≤ d
  lower : NoShort E d
  attained : Nonempty (Ring E d)

end TruthMines.ReadNext
