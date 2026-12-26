module

public import TruthMines.Results.Nonrobust.Geometry
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sigma

/-!
# Two unrestricted deterministic types and a voting initialization
-/

@[expose] public noncomputable section

namespace TruthMines.Results.Nonrobust

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems

/-- X checks commitments. Y distributes partial information. -/
inductive Kind | X | Y
  deriving DecidableEq

/-- All names and roles in these commands are freely chosen arguments. -/
inductive Op
  | mark (a : Actor)
  | reserve (r : Actor) (b : Label)
  | redeem (r : Actor) (u : Label) (d k : Bool)
  deriving Fintype

abbrev Reply := Bool × Label

abbrev Marks := Set Actor
abbrev Book := Set (Actor × Label)

inductive State
  | fresh
  | live (a : Actor) (m : Marks) (c : Book) (s : Marks)
  | broken
  | poll
  | voting (w : Bool) (v : Set Half)
  deriving Fintype

def Reserved (c : Book) (r : Actor) := ∃ b, (r,b) ∈ c

def Fits (c : Book) (x : Label) := ∀ j ∈ c, block j.1 x = j.2

def Accept (m : Marks) (c : Book) (d : Bool) (r : Actor) (u : Label) : Prop :=
  Reserved c r ∧ ∃ a ∈ m, Fits c a.rest.2.1 ∧ face r d a.rest.2.1 = u

def offer (K : Kind) (a r : Actor) : Reply :=
  match K, square r with
  | .X, some _ => (a.rest.1,0)
  | .X, none => (false,0)
  | .Y, some t => (a.rest.2.2 t,block r a.rest.2.1)
  | .Y, none => (false,block r a.rest.2.1)

def answer (K : Kind) (a : Actor) (m : Marks) (c : Book) (r : Actor) (u : Label)
    (d k : Bool) : Reply :=
  match K, square r with
  | .X, _ => (if Accept m c a.rest.1 r u then a.win else false,0)
  | .Y, none => (false,0)
  | .Y, some t => if k = a.rest.2.2 t then (false,face r d a.rest.2.1) else (false,0)

def fail : State × Reply := (.broken,false,0)

/-- Duplicates are legal. They break an instance and yield a fixed reply.
Before the first mark, nonmark operations leave the instance unchanged. -/
def applyOp (K : Kind) : Op → State → State × Reply
  | .mark a, .fresh => (.live a {a} ∅ ∅,false,0)
  | .mark a, .poll => (.voting a.win {a.rest},a.win,0)
  | .mark b, .voting w v =>
    if b.rest ∈ v then fail else (.voting w (insert b.rest v),w,0)
  | .mark b, .live a m c s =>
    if b ∈ m then fail else (.live a (insert b m) c s,false,0)
  | .reserve r l, .live a m c s =>
    if Reserved c r then fail else (.live a m (insert (r,l) c) s,offer K a r)
  | .redeem r u d k, .live a m c s =>
    if r ∈ s then fail else (.live a m c (insert r s),answer K a m c r u d k)
  | _, z => (z,false,0)

def device (K : Kind) : Object := ⟨State,Op,Reply,applyOp K⟩

abbrev bank (F : Type) (kind : F → Kind) (R V : Type) : Kit :=
  ⟨F,fun i => device (kind i),R,V⟩

abbrev hom (K : Kind) (I R V : Type) : Kit := bank I (fun _ => K) R V

abbrev Words (K : Kind) (I R V : Type) := Tree Actor (hom K I R V) Bool
abbrev Run (K : Kind) (I R V : Type) := Config Actor (hom K I R V) Bool

@[simp] theorem apply_broken (K : Kind) (o : Op) :
    applyOp K o .broken = fail := by cases o <;> rfl

@[simp] theorem has_insert (c : Book) (r j : Actor) (b : Label) :
    Reserved (insert (r,b) c) j ↔ j = r ∨ Reserved c j := by
  simp [Reserved,exists_or]

end TruthMines.Results.Nonrobust
