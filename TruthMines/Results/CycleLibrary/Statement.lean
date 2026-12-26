module

public import TruthMines.Results.SubConsensus.Statement
public import TruthMines.Results.EqualPower.Statement
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Statements for an entire inclusion order at one set agreement power
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CycleLibrary

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open Core.Distributed.SharedMemory.Config

abbrev Pt := Fin 31
abbrev Ix := Fin 6
abbrev Hue := Fin 3
abbrev F := ZMod 2

def diff : Ix → Pt
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 8
  | 4 => 12
  | _ => 18

def pt (r : Pt) (i : Ix) := r + diff i
def On (r x : Pt) := ∃ i : Ix, pt r i = x

instance (r x : Pt) : Decidable (On r x) := by unfold On; infer_instance

def row (a b c d e f : Ix) : Ix → Ix
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | _ => f

/-- All menus contain the edges of a common hexagon. -/
def mate (c : Hue) : Hue → Ix → Ix
  | 0 => row 1 0 3 2 5 4
  | 1 => row 5 2 1 4 3 0
  | _ => match c with
    | 0 => row 3 4 5 0 1 2
    | 1 => row 1 0 4 5 2 3
    | _ => row 1 0 5 4 3 2

abbrev Patch := Option Pt

def block (r : Patch) (x : Pt) : Set Pt :=
  match r with
  | none => {x}
  | some l => if On l x then {y | On l y} else {x}

def turn (r : Patch) (c d : Hue) (x : Pt) : Pt :=
  match r with
  | none => x
  | some l =>
    if h : On l x then pt l (mate c d h.choose) else x

def face (r : Patch) (c d : Hue) (x : Pt) : Set Pt := {x,turn r c d x}

abbrev Keys := Pt → Bool

structure Name where
  x : Pt
  key : Keys

instance : Finite Name := Finite.of_injective (fun a : Name => (a.x,a.key))
  (by rintro ⟨_,_⟩ ⟨_,_⟩ h; simpa using h)

instance : Fintype Name := Fintype.ofFinite _

abbrev Reader := Option Name

def markName (x : Pt) : Name := ⟨x,fun _ => false⟩

def bit (u : Hue) : Keys := fun r => decide (r.val = u.val)
def copy (a : Pt) (u : Hue) : Reader := some ⟨a,bit u⟩

def patch : Reader → Patch
  | none => none
  | some a => if ∃ u, a.key = bit u then some a.x else none

structure Tag where
  size : ℕ
  index : ℕ
  deriving DecidableEq

namespace Tag

def Good (S : Set ℕ) (a : Tag) : Prop := a.size ∈ S ∧ a.index < 3*a.size

def color (a : Tag) : Hue := ⟨a.index%3,Nat.mod_lt _ (by decide)⟩
def up (a : Tag) : Tag := if a.index + 1 = 3*a.size then ⟨a.size,0⟩ else ⟨a.size,a.index+1⟩

def Adj (a b : Tag) := a = b ∨ a.up = b ∨ b.up = a

end Tag

abbrev Pattern := Pt → Tag

structure Admissible (S : Set ℕ) (u : Pattern) : Prop where
  good : ∀ i, (u i).Good S
  near : ∀ i j, (u i).Adj (u j)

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
abbrev Request (P : Type) (S : Set ℕ) (I R V : Type) := Call P (kit S I R V)

def Only {P : Type} (A : Finset P) (l : List P) := ∀ p ∈ l, p ∈ A

def markers : Finset Reader := univ.erase none

abbrev Roles := Reader ≃ Reader

structure Test (b : ℕ) where
  role : Roles
  fixed : role none = none
  requests : Pattern
  valid : Admissible {b} requests

namespace Test
variable {b : ℕ} (e : Test b)

def index (p : Reader) : Pt := (patch (e.role p)).getD (if p = none then 1 else 0)

def vertex (p : Reader) := e.requests (e.index p)
def line (p : Reader) := patch (e.role p)

end Test

/-- Recover the slot from a special role. -/
def slot (r : Reader) (l : Pt) : Hue :=
  if h : ∃ j, r = copy l j then h.choose else 0

def firstJob (p : Reader) : Command := .job (.mark (p.getD (markName 0)))

def secondJob (r : Reader) (v : Tag) : Command := .job (.reserve r v)

/-- Ordinary clients do an ignored pulse-component read. Special
clients return the key bit they received, with a matching challenge. -/
def lastJob (r : Reader) (d : Hue) (o : Output) : Command :=
  match patch r with
  | none => .base .read
  | some l => .job (.trial l (slot r l) d o.2.1)

abbrev Report := Output × Output

/-- The first participant is specified separately. After its opening we
even drop precedence constraints between clients. Each recorded reply
comes from one actual application of the target transition. -/
inductive Serial (T : Set ℕ) {b : ℕ} (e : Test b) (d : Hue) (out : Reader → Report)
    (a : Name) : Set Name → Set Reader → Set Reader → Cell → Prop
  | first : Serial T e d out a {a} ∅ ∅ ((transition T (firstJob (some a)) (.empty,.fresh)).1)
  | mark {m c s z} (q : Name) : Serial T e d out a m c s z → q ∉ m →
      Serial T e d out a (insert q m) c s (transition T (firstJob (some q)) z).1
  | reserve {m c s z} (p : Reader) : Serial T e d out a m c s z → p ∉ c →
      (transition T (secondJob (e.role p) (e.vertex p)) z).2 = (out p).1 →
      Serial T e d out a m (insert p c) s
        (transition T (secondJob (e.role p) (e.vertex p)) z).1
  | trial {m c s z} (p : Reader) : Serial T e d out a m c s z → p ∈ c → p ∉ s →
      (transition T (lastJob (e.role p) d (out p).1) z).2 = (out p).2 →
      Serial T e d out a m c (insert p s)
        (transition T (lastJob (e.role p) d (out p).1) z).1

def Complete (T : Set ℕ) {b : ℕ} (e : Test b) (d : Hue) (out : Reader → Report) (a : Name) :=
  ∃ z, Serial T e d out a Set.univ Set.univ Set.univ z

/-- Private state persists between calls. A library sees only the
invocation at entry, and its own base responses while serving it. -/
structure Library (S : Set ℕ) (I R V U : Type) where
  mem : Memory Reader (kit S I R V)
  init : Reader → U
  enter : Reader → U → Command → U
  command : Reader → U → Request Reader S I R V
  ordinary : ∀ p u q v, command p u ≠ .post q v
  resume : ∀ p u, (command p u).Result → U × Option Output

inductive Local (U : Type)
  | idle (u : U)
  | busy (u : U)

inductive Phase (U : Type)
  | marking (z : Local U)
  | reserving (z : Local U)
  | testing (o : Output) (z : Local U)
  | over (o : Report)

abbrev Scene (S : Set ℕ) (I R V U : Type) := World Reader (kit S I R V) (Phase U)

namespace Library
variable {I R V U : Type} {S T : Set ℕ} {M : Library S I R V U} {b : ℕ}
variable (M)

def ask (p : Reader) : Local U → Request Reader S I R V
  | .idle _ => .read
  | .busy u => M.command p u

def after (p : Reader) (o : Command) :
    (z : Local U) → (M.ask p z).Result → Local U ⊕ (U × Output)
  | .idle u, _ => .inl (.busy (M.enter p u o))
  | .busy u, v =>
    match M.resume p u v with
    | (w,none) => .inl (.busy w)
    | (w,some a) => .inr (w,a)

def start (p : Reader) : Phase U :=
  if p = none then .reserving (.idle (M.init p)) else .marking (.idle (M.init p))

def perform (p : Reader) (o : Command) (z : Local U) (more : Local U → Phase U)
    (finish : U × Output → Phase U) : Instruction Reader (kit S I R V) (Phase U) Unit :=
  .ask (M.ask p z) (fun v => (M.after p o z v).elim more finish)

def machine (e : Test b) (d : Hue) : System Reader (kit S I R V) (Phase U) Unit where
  mem := M.mem
  start p _ := M.start p
  next p
    | .marking z => M.perform p (firstJob p) z .marking (fun a => .reserving (.idle a.1))
    | .reserving z => M.perform p (secondJob (e.role p) (e.vertex p)) z .reserving
        (fun a => .testing a.2 (.idle a.1))
    | .testing a z => M.perform p (lastJob (e.role p) d a) z (.testing a) (fun r => .over (a,r.2))
    | .over _ => .done ()

def play (e : Test b) (d : Hue) (l : List Reader) := (M.machine e d).run (fun _ => ()) l

def HasMark (z : Scene S I R V U) :=
  ∃ p ∈ markers, ∀ u, z.pc p ≠ .marking u

/-- Only complete executions are tested. Before activating the extra
reader we require a returned mark. For a solo prefix through that
return the first mark in any linearization is prescribed. -/
def Passes (T : Set ℕ) :=
  ∀ b ∈ T, ∀ (e : Test b) d,
    (M.machine e d).WaitFree ∧
    ∀ l, Only markers l → HasMark (M.play e d l) →
    ∀ r out, (∀ p, (M.play e d (l++r)).pc p = .over (out p)) →
      ∃ a : Name, Complete T e d out a ∧ ∀ p ∈ markers, Only {p} l → some a = p

end Library

/-- A necessary test for implementing even one initially empty target
from arbitrarily initialized copies of the source and registers. -/
def Supports (S T : Set ℕ) :=
  ∃ (I R V U : Type) (M : Library S I R V U), M.Passes T

def PrimeSet (S : Set ℕ) := ∀ p ∈ S, Nat.Prime p

/-- A one-step representation valid from every target state. -/
structure Simulation (T S : Object) where
  state : T.State → S.State
  send : T.Op → S.Op
  receive : S.Reply → T.Reply
  next : ∀ o z, (S.run (send o) (state z)).1 = state (T.run o z).1
  response : ∀ o z, receive (S.run (send o) (state z)).2 = (T.run o z).2

def Single {P U D : Type} {L : Kit} (M : System P L U D) :=
  ∀ input l p f, M.next p ((M.run input l).pc p) = .ask .read f →
    ∃ r : L.Key, ∀ a b, a r = b r → f a = f b

structure BoundSet {P U D : Type} {L : Kit} (M : System P L U D) (k : ℕ) : Prop where
  ordinary : M.Ordinary
  single : Single M
  wait : M.WaitFree
  valid : M.Valid
  agree : ∀ input l, ∃ s : Finset D, s.card ≤ k ∧ ∀ p d, M.Decided (M.run input l) p d → d ∈ s

/-- Process ids are the integers from zero through j−1. -/
def Permits (S : Object) (j k : ℕ) :=
  ∀ D : Type, ∃ (I R V U : Type) (M : System (Fin j) (EqualPower.kit S I R V) U D), BoundSet M k

/-- Equality of solvability for all integer process counts and
all positive set agreement parameters. -/
def SameProfile (S T : Object) :=
  ∀ j k : ℕ, 0 < j → 0 < k → (Permits S j k ↔ Permits T j k)

/-- All profiles agree. Inclusion is sufficient by a one-call simulation
of every transition, and necessary even for the much weaker library test. -/
structure Family where
  primes : Set ℕ → Set ℕ
  good : ∀ A, PrimeSet (primes A)
  order : ∀ A B, primes A ⊆ primes B ↔ A ⊆ B
  same : ∀ A B, SameProfile (library (primes A)) (library (primes B))

def Family.obj (f : Family) (A : Set ℕ) := library (f.primes A)

def Claim.family : Prop := Nonempty Family

def Claim.family_implements : Prop :=
  ∀ (f : Family) (A B : Set ℕ), Supports (f.primes B) (f.primes A) ↔ A ⊆ B

def Claim.family_atomic : Prop :=
  ∀ (f : Family) (A B : Set ℕ), Nonempty (Simulation (f.obj A) (f.obj B)) ↔ A ⊆ B

def Claim.family_inj : Prop :=
  ∀ (f : Family), Injective f.obj

/-- A continuum-sized antichain within a single set agreement profile.
The failure of implementation is witnessed at one fixed system size. -/
def Claim.antichain : Prop :=
  ∃ F : Set ℕ → Set ℕ,
    Injective (fun A => library (F A)) ∧
    (∀ A B, SameProfile (library (F A)) (library (F B))) ∧
    ∀ A B, Supports (F A) (F B) ↔ A = B

end TruthMines.Results.CycleLibrary
