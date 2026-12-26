module

public import TruthMines.Core.Distributed.SharedMemory
public import Mathlib.Logic.Relation
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Fintype.Basic

/-!
# Statements for the Single-Instance Test for Two-Shot Consensus
-/

@[expose] public section

namespace TruthMines.Core.Distributed.SharedMemory.Config

/-- Every process accesses each shared object instance at most twice along every local branch. -/
def Twice {P : Type} {K : Kit} {D : Type} (x : Config P K D) : Prop :=
  ∀ p i, (x.pc p).Limit i 2

end TruthMines.Core.Distributed.SharedMemory.Config

namespace TruthMines.Core.Distributed.SharedMemory.Protocol

structure Solves {P : Type} {K : Kit} (M : Protocol P K) : Prop where
  bounded : ∃ n, ∀ u, (M.start u).Bound n
  twice : ∀ u, (M.start u).Twice
  safe : ∀ u, (M.start u).Safe
  valid : ∀ u d, (M.start u).Possible d → ∃ p, u p = d

end TruthMines.Core.Distributed.SharedMemory.Protocol

namespace TruthMines.Results.TwoShot

open Function
open scoped Classical

export Core.Distributed.SharedMemory (Object Kit Memory Call Tree Config Protocol)

namespace Protocol
export Core.Distributed.SharedMemory.Protocol (Solves)
end Protocol

inductive Tag (P : Type)
  | object
  | nomination
  | proposal
  | reply
  | order (w : P)
  | ready
  | vote (w : P)
  | notice (w : P)
  | side (j : ℕ)
  | edge (j : ℕ)
  | plan

inductive Data (P : Type) (T : Object)
  | blank
  | bit (b : Bool)
  | name (p : P)
  | answer (r : T.Reply)
  | orders (l : P → List P)
  | action (a : Option T.Op) (need : Set P)

def device (P : Type) (T : Object) : Kit :=
  ⟨Unit, fun _ => T, P × Tag P, Tag P × Data P T⟩

abbrev Queries (P : Type) (T : Object) := P → Option T.Op
abbrev Replies (P : Type) (T : Object) := P → T.Reply

def _root_.TruthMines.Core.Distributed.SharedMemory.Object.probe
    (T : Object) (s : T.State) : Option T.Op → T.State × Option T.Reply
  | none => (s, none)
  | some a => ((T.run a s).1, some (T.run a s).2)

namespace Object
export Core.Distributed.SharedMemory.Object (probe)
end Object

structure Contest (P : Type) (T : Object) where
  start : T.State
  first : P → T.Op
  team : P → Bool
  onto : Surjective team

/-- Some occurrence of j is at or before some occurrence of i. -/
def Before {P : Type} (l : List P) (j i : P) : Prop :=
  ∃ u v, l = u ++ j :: v ∧ i ∈ j :: v

namespace Contest

/-- Legal physical histories. F and S record the first and second actions
already taken. A prerequisite j of i requires j's first action before i's
second. The first action of the whole history determines b. -/
inductive Hist {P : Type} {T : Object} (x : Contest P T) (r : Replies P T) (q : Queries P T)
    (v : P → Option T.Reply) (need : P → P → Prop) (b : Bool) :
    Set P → Set P → T.State → Prop
  | nil : Hist x r q v need b ∅ ∅ x.start
  | first {F S : Set P} {s : T.State} (h : Hist x r q v need b F S s) (i : P) (fresh : i ∉ F)
      (wins : F = ∅ → x.team i = b) (resp : (T.run (x.first i) s).2 = r i) :
      Hist x r q v need b (insert i F) S (T.run (x.first i) s).1
  | second {F S : Set P} {s : T.State} (h : Hist x r q v need b F S s) (i : P) (issued : i ∈ F)
      (fresh : i ∉ S) (req : ∀ j, need j i → j ∈ F)
      (resp : (T.probe s (q i)).2 = v i) :
      Hist x r q v need b F (insert i S) (T.probe s (q i)).1

/-- With the advertised first replies and possible second actions, an
observer could see z as its second reply in a b-first history. Unannounced
first actions may occur anywhere. Any subset of the advertised second
actions can still be outstanding. -/
def CanSee {P : Type} {T : Object} (x : Contest P T) (A : Set P) (r : Replies P T) (q : Queries P T)
    (need : P → P → Prop) (p : P) (z : Option T.Reply) (b : Bool) : Prop :=
  ∃ F S s, ∃ (r' : Replies P T) (q' : Queries P T) (v : P → Option T.Reply),
    x.Hist r' q' v need b F S s ∧ A ⊆ F ∧ S ⊆ A ∧ p ∈ S ∧
    (∀ i ∈ A, r' i = r i) ∧ (∀ i ∈ S, q' i = q i) ∧ v p = z

def Clear {P : Type} {T : Object} (x : Contest P T) (A : Set P) (r : Replies P T) (q : Queries P T)
    (need : P → P → Prop) : Prop :=
  ∀ p z b c, x.CanSee A r q need p z b → x.CanSee A r q need p z c → b = c

/-- In the complete case all first actions precede every second action. -/
def Good {P : Type} {T : Object} (x : Contest P T) (r : Replies P T) (q : Queries P T) : Prop :=
  x.Clear Set.univ r q (fun _ _ => True)

/-- Each edge has a common coordinate. The others could agree on which
endpoint to use with a helper excluding that coordinate. -/
def Join {P : Type} {T : Object} (x : Contest P T) (r : Replies P T) (q q' : Queries P T) : Prop :=
  x.Good r q ∧ x.Good r q' ∧ ∃ i, q i = q' i

end Contest

/-- Entries already chosen on an ordered prefix cannot depend on the
suffix, including its replies. -/
structure Rule (P : Type) (T : Object) where
  pick : List P → Replies P T → Queries P T
  stable : ∀ {l l' : List P} {r r' : Replies P T}, l <+: l' → l'.Nodup →
    (∀ i ∈ l, r i = r' i) → ∀ i ∈ l, pick l r i = pick l' r' i

def Full {P : Type} (l : List P) : Prop := l.Nodup ∧ ∀ p, p ∈ l

structure Passes {P : Type} {T : Object} (x : Contest P T) (f : Rule P T) : Prop where
  early : ∀ l : List P, l.Nodup → ∀ r,
    x.Clear {i | i ∈ l} r (f.pick l r) (Before l)
  along : ∀ l m : List P, Full l → Full m → ∀ r,
    Relation.ReflTransGen (x.Join r) (f.pick l r) (f.pick m r)

def Pass (P : Type) (T : Object) : Prop := ∃ x : Contest P T, ∃ f, Passes x f

/-- Binary consensus with two calls per process per instance, snapshots,
writes and one log per excluded process. The bank may mix arbitrary types. -/
def Solvable (P : Type) (C : Set Object) : Prop :=
  ∃ K : Kit, (∀ i, K.obj i ∈ C) ∧ ∃ M : Protocol P K, M.Solves

/-- One instance, with the same register and proper-subset helper primitives. -/
def Single (P : Type) (T : Object) : Prop :=
  ∃ M : Protocol P (device P T), M.Solves

/-- The test depends only on the transition function of one type. -/
def Claim.single_iff : Prop :=
  ∀ {P : Type} {T : Object} [Fintype P] [Nontrivial P], Single P T ↔ Pass P T

/-- Necessity permits any number and mixture of instances. In the reverse
direction a bank consisting of just the witnessing instance suffices. -/
def Claim.criterion : Prop :=
  ∀ {P : Type} {C : Set Object} [Fintype P] [Nontrivial P],
    Solvable P C ↔ ∃ T ∈ C, Pass P T

/-- Relative robustness at every finite number of processes at least two. -/
def Claim.robustness : Prop :=
  ∀ {P : Type} {C : Set Object} [Fintype P] [Nontrivial P],
    Solvable P C ↔ ∃ T ∈ C, Single P T

end TruthMines.Results.TwoShot
