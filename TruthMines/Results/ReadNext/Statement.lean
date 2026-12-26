module

public import TruthMines.Results.Interference.Statement.Protocol
public import Mathlib.Data.Fintype.Card

/-!
# Statements for the exact set agreement power of write-and-read-next objects

Declares the write-and-read-next graph model (`Op`, `Program`, `Edit`, `change`, `Op.encode`,
`Program.machine`, `NoShort`, `advance`, `Ring`, `Girth`, `Place`, `Bank`, `Next`,
`Instruction`, `Flags`, `Word`, `Instruction.expand`, `Flags.expand`, `places`, `Solves`,
`SolvesFlags`) and the headline theorems `Claim.sharp` and `Claim.power`.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.ReadNext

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

abbrev Place (L A J : Type) := (L × A) ⊕ J

/-- Left summands are vertices of the numbered copies. The right
summands are ordinary registers, with no neighbors. -/
def Bank (L J : Type) (E : A → A → Prop) : Place L A J → Place L A J → Prop
  | .inl (i,a), .inl (j,b) => i = j ∧ E a b
  | _, _ => False

def Next {d : ℕ} (i j : Fin d) := advance i = j

/-- A signal raises a bit and returns just one specified out-neighbor's
bit. The other instructions are ordinary register operations. -/
inductive Instruction (L J : Type) {A : Type} (E : A → A → Prop) (D S : Type)
  | done (v : D)
  | write (i : J) (v : D) (s : S)
  | load (i : J) (f : Option D → S)
  | signal (l : L) (a b : A) (edge : E a b) (f : Bool → S)

structure Flags (P D S L J : Type) {A : Type} (E : A → A → Prop) where
  start : P → D → S
  op : P → S → Instruction L J E D S

/-- All locations start empty. A raised flag contains `some none` and
a published proposal contains `some (some v)`. -/
abbrev Word (D : Type) := Option (Option D)

def Instruction.expand {L J : Type} : Instruction L J E D S → Op (Bank L J E) (Word D) D S
  | .done v => .done v
  | .write i v s => .post (.inr i) (some (some v)) (fun _ => s)
  | .load i f => .inspect (fun m => f (m (.inr i)).join)
  | .signal l a b h f =>
    .post (.inl (l,a)) (some none) (fun read => f (read (.inl (l,b)) ⟨rfl,h⟩).isSome)

def Flags.expand {L J : Type} (M : Flags P D S L J E) : Program P D S (Bank L J E) (Word D) where
  initial _ := none
  start := M.start
  op i s := (M.op i s).expand

def places (L A J : Type) : DecidableEq (Place L A J) := inferInstance

/-- Arbitrary copies and ordinary memory, arbitrary initial states.
Even a read of the entire bank, or a reply inspecting all outgoing
neighbors on a post, is allowed. -/
def Solves (P D : Type) [DecidableEq P] (E : A → A → Prop) (k : ℕ) : Prop :=
  ∃ (S W L J : Type) (M : Program P D S (Bank L J E) W),
    letI := places L A J
    M.machine.Safe k ∧ M.machine.WaitFree

/-- The weaker resource with permanently raised bits, one outgoing
observation per signal, and single-register loads and stores. -/
def SolvesFlags (P D : Type) [DecidableEq P] (E : A → A → Prop) (k : ℕ) : Prop :=
  ∃ (S L J : Type) (M : Flags P D S L J E),
    letI := places L A J
    M.expand.machine.Safe k ∧ M.expand.machine.WaitFree

/-- Exact agreement threshold on an arbitrary directed graph of girth d. -/
def Claim.sharp : Prop :=
  ∀ {P A D : Type} {E : A → A → Prop} {d k : ℕ} [Fintype P] [LinearOrder P] [Fintype D],
    Girth E d → k < Fintype.card D →
    (Solves P D E k ↔ Fintype.card P - Fintype.card P / d ≤ k) ∧
    (SolvesFlags P D E k ↔ Fintype.card P - Fintype.card P / d ≤ k)

/-- For unrestricted WRN_d and SRN_d the kth set agreement number is
k + ⌊k/(d−1)⌋. -/
def Claim.power : Prop :=
  ∀ {P D : Type} {d k : ℕ} [Fintype P] [LinearOrder P] [Fintype D],
    2 ≤ d → k < Fintype.card D →
    (Solves P D (@Next d) k ↔ Fintype.card P ≤ k + k / (d - 1)) ∧
    (SolvesFlags P D (@Next d) k ↔ Fintype.card P ≤ k + k / (d - 1))

end TruthMines.Results.ReadNext
