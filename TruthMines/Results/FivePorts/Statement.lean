module

public import TruthMines.Core.Distributed.LinearizableObjects
public import Mathlib.Data.Fintype.EquivFin

/-!
# Statements for Five-Port Three-Set Agreement Extraction

Declares the five-port script/protocol model (`Setup`, `Plan`, `Solves`) and the
main theorem statement `Claim.five`.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.FivePorts

open scoped Classical
open Finset Function
open Core.Distributed.LinearizableObjects Core.Distributed.SharedMemory
open Core.Distributed.WaitFreeSystems

/-- The selected ports each have their own distinct, fixed proposal.
A reply is encoded by the name of the port that made the proposal. -/
abbrev Name := Fin 5
abbrev Word := List Name
abbrev Rule := Word → Name

inductive Actor
  | main
  | one
  | two
deriving DecidableEq, Repr

instance : Fintype Actor := ⟨{.main, .one, .two}, by intro i; cases i <;> simp⟩

abbrev Hands := Actor → Word

/-- Within each hand, actions are listed in program order. -/
def hands (d x y : Word) : Hands
  | .main => d
  | .one => x
  | .two => y

def put (i : Actor) (x : Name) (q : Hands) : Hands :=
  fun j => if j = i then x :: q i else q j

def empty : Hands := fun _ => []

/-- Histories (unlike the scripts and the local reply sequences) have
the most recent operation at the front. The final history is recorded
to allow compositional reasoning about partial executions. -/
inductive Play (r : Rule) : Word → Hands → Hands → Word → Prop
  | done (p) : Play r p empty empty p
  | step {p u v e} (i x) : Play r (x :: p) u v e →
      Play r p (put i x u) (put i (r (x :: p)) v) e

def solo (r : Rule) (p : Word) : Word → Word
  | [] => []
  | x :: xs => r (x :: p) :: solo r (x :: p) xs

/-- Initialization may reuse ports. The concurrent scripts have disjoint
supports. The two shorter scripts have at most one call each. -/
structure Plan where
  init : Word
  script : Hands
  apart : ∀ i j x, x ∈ script i → x ∈ script j → i = j
  short : ∀ i, i ≠ .main → (script i).length ≤ 1

def trim (q : Hands) (b c : Bool) : Hands :=
  hands (q .main) (if b then q .one else []) (if c then q .two else [])

/-- Can the long script see this reply sequence with each of the
other two callers either absent or observing a changed reply? -/
def Witness (r : Rule) (p : Word) (q : Hands) (w : Word) : Prop :=
  ∃ (b c : Bool), ∃ v e, Play r p (trim q b c) v e ∧ v .main = w ∧
    (b = true → v .one ≠ solo r p (q .one)) ∧ (c = true → v .two ≠ solo r p (q .two))

def Win (r : Rule) (p : Word) (q : Hands) : Actor → Word → Prop
  | .main, w => Witness r p q w
  | .one, w => w = solo r p (q .one)
  | .two, w => w = solo r p (q .two)

def call {P V : Type} (a : Name ↪ P) (b : Name ↪ V) (x : Name) := (a x, b x)

def rule {P V : Type} (f : Table P V) (a : Name ↪ P) (b : Name ↪ V) : Rule
  | [] => 0
  | x :: p => invFun b (f (p.map (call a b)) (call a b x))

structure Setup (P V : Type) where
  table : Table P V
  ports : Name ↪ P
  labels : Name ↪ V
  plan : Plan

namespace Setup

variable {P V D : Type} (s : Setup P V)

abbrev response := rule s.table s.ports s.labels
abbrev op := call s.ports s.labels
abbrev kit := singleObjectKit s.table Actor (D × Bool)

def winner := Win s.response s.plan.init s.plan.script

end Setup

inductive Phase (D : Type)
  | start
  | work
  | flag (next : Actor) (tail includeList : List Actor)
  | seek (todo : List Actor)
  | copy (source : Actor) (val : D)

structure PC (D : Type) where
  input : D
  phase : Phase D
  issued : Word
  todo : Word
  replies : Word

namespace PC

variable {D : Type} (l : PC D)

def set (ph : Phase D) := { l with phase := ph }

def answered (x : Name) (xs : Word) (v : Name) :=
  { l with issued := l.issued ++ [x], todo := xs, replies := l.replies ++ [v] }

def advance (todo good : List Actor) : PC D :=
  match todo with
  | [] => l.set (.seek good)
  | j :: js => l.set (.flag j js good)

def check (i : Actor) (tail good : List Actor) (reg : Option (D × Bool)) :=
  l.advance tail (if reg.map Prod.snd = some true then good else i :: good)

def take (i : Actor) (tail : List Actor) : Option (D × Bool) → PC D
  | some (d, _) => l.set (.copy i d)
  | none => l.set (.seek tail)

end PC

namespace Setup

variable {P V : Type} (s : Setup P V) (D : Type)

/-- Each process writes before its first object request. A winner leaves its
value and stops. A loser first sets a permanent flag in its own register.
It collects three flags, then looks for an input at a location whose flag
was not set in the collect. Inputs stay readable even after withdrawal. -/
def protocol : System Actor (s.kit (D := D)) (PC D) D where
  mem := ⟨fun _ => s.plan.init.map s.op, fun _ => none, fun _ => []⟩
  start i d := ⟨d, .start, [], s.plan.script i, []⟩
  next i l :=
    match l.phase with
    | .start => .ask (.write i (some (l.input, false))) fun _ => l.set .work
    | .work =>
      match l.todo with
      | x :: xs => .ask (.use () (s.op x)) fun a => l.answered x xs (invFun s.labels a)
      | [] =>
        if s.winner i l.replies then .done l.input
        else .ask (.write i (some (l.input, true))) fun _ => l.set (.flag .main [.one, .two] [])
    | .flag j js g => .ask .read fun regs => l.check j js g (regs j)
    | .seek (j :: js) => .ask .read fun regs => l.take j js (regs j)
    | .copy _ d => .done d
    | .seek [] => .done l.input

end Setup

abbrev Narrow {P V D : Type} {s : Setup P V} (M : System Actor (s.kit (D := D)) (PC D) D) : Prop :=
  M.Narrow

abbrev DisjointPorts {P V : Type} (s : Setup P V) (D : Type) : Prop :=
  Core.Distributed.LinearizableObjects.DisjointPorts s.table (s.protocol D)

/-- A wait-free solution with disjoint ports and single-location register reads. -/
structure Solves {P V : Type} (s : Setup P V) (D : Type) : Prop where
  registers : ∀ i, (s.protocol D).mem.regs i = none
  ordinary : (s.protocol D).Ordinary
  narrow : Narrow (s := s) (s.protocol D)
  disjoint : DisjointPorts s D
  progress : (s.protocol D).WaitFree
  valid : ∀ u l p d, (s.protocol D).Decided ((s.protocol D).run u l) p d →
    ∃ q ∈ l, d = u q
  agree : (s.protocol D).Two

/-- Fix any five ports and five distinct labels. On one initialized
instance of the given table, three processes can solve (3,2) agreement,
over any input alphabet. The scripts use only the selected operations. -/
def Claim.five : Prop :=
  ∀ {P V : Type} {f : Table P V}, DLSA f 3 → ∀ (a : Fin 5 ↪ P) (b : Fin 5 ↪ V),
    ∃ (e : Name ≃ Name) (t : Plan), ∀ D : Type,
      Solves ⟨f, e.toEmbedding.trans a, e.toEmbedding.trans b, t⟩ D

end TruthMines.Results.FivePorts
