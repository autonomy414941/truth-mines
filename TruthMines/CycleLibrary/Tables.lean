module

public import TruthMines.CycleLibrary.Cover
public import TruthMines.EqualPower.Numbers
public import TruthMines.EqualPower.Race

/-!
# A family of total deterministic objects with cyclic menus
-/

@[expose] public noncomputable section

namespace TruthMines.CycleLibrary

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open Core.Distributed.SharedMemory.Config

abbrev Book := Set (Reader × Tag)
abbrev Trials := Set ((Pt × Hue) × Hue × Bool)

inductive Page
  | fresh
  | live (a : Name) (m : Set Name) (c : Book) (s : Trials)
  | dead

inductive Job
  | mark (a : Name)
  | reserve (r : Reader) (t : Tag)
  | trial (a : Pt) (j d : Hue) (k : Bool)

abbrev Reply := Bool × Set Pt

def Reserved (c : Book) (r : Reader) := ∃ t, (r,t) ∈ c
def Spent (s : Trials) (a : Pt) (j : Hue) := ∃ d k, ((a,j),d,k) ∈ s

structure Coherent (S : Set ℕ) (c : Book) : Prop where
  good : ∀ r t, (r,t) ∈ c → t.Good S
  near : ∀ r t q u, (r,t) ∈ c → (q,u) ∈ c → t.Adj u
  same : ∀ a i j t u, (copy a i,t) ∈ c → (copy a j,u) ∈ c → t = u

def offer (a : Name) (r : Reader) : Reply :=
  ((patch r).elim false a.key,block (patch r) a.x)

def tag (c : Book) (a : Pt) (j : Hue) : Tag :=
  if h : Reserved c (copy a j) then h.choose else ⟨0,0⟩

def Allows (s : Trials) (a : Pt) (d : Hue) (k : Bool) :=
  ∀ j e b, ((a,j),e,b) ∈ s → e = d ∧ b = k

def answer (S : Set ℕ) (b : Name) (c : Book) (s : Trials) (a : Pt) (j d : Hue)
    (k : Bool) : Reply :=
  if Coherent S c ∧ Reserved c (copy a j) ∧ k = b.key a ∧ Allows s a d k
  then (false,face (some a) (tag c a j).color d b.x)
  else (false,∅)

def failed : Page × Reply := (.dead,false,∅)

/-- The first mark wins. A duplicate mark, reservation or trial slot
permanently blanks this page. Any guess spends its slot. -/
def act (S : Set ℕ) : Job → Page → Page × Reply
  | .mark a, .fresh => (.live a {a} ∅ ∅,false,∅)
  | .mark b, .live a m c s =>
    if b ∈ m then failed else (.live a (insert b m) c s,false,∅)
  | .reserve r t, .live a m c s =>
    if Reserved c r then failed else (.live a m (insert (r,t) c) s,offer a r)
  | .trial r j d k, .live a m c s =>
    if Spent s r j then failed else
      (.live a m c (insert ((r,j),d,k) s),answer S a c s r j d k)
  | _, z => (z,false,∅)

inductive Command
  | base (o : Op)
  | job (o : Job)

abbrev Cell := State × Page
abbrev Output := Letter × Reply

def transition (S : Set ℕ) : Command → Cell → Cell × Output
  | .base o, (s,t) => (((State.step o s).1,t),(State.step o s).2,false,∅)
  | .job o, (s,t) => ((s,(act S o t).1),0,(act S o t).2)

/-- The pulse component supplies unrestricted two-set agreement. -/
abbrev library (S : Set ℕ) : Object := ⟨Cell,Command,Output,transition S⟩
abbrev kit (S : Set ℕ) (I R V : Type) := EqualPower.kit (library S) I R V

@[simp] theorem act_dead (S : Set ℕ) (o : Job) : act S o .dead = failed := by cases o <;> rfl

@[simp] theorem has_insert (c : Book) (r q : Reader) (t : Tag) :
    Reserved (insert (r,t) c) q ↔ q = r ∨ Reserved c q := by
  simp [Reserved,exists_or]

@[simp] theorem spent_insert (s : Trials) (a b : Pt) (j u d : Hue) (k : Bool) :
    Spent (insert ((a,j),d,k) s) b u ↔ b = a ∧ u = j ∨ Spent s b u := by
  simp [Spent,exists_or]

end TruthMines.CycleLibrary
