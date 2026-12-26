module

public import TruthMines.Results.Interference.Statement.Protocol
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card

/-!
# Statements for simultaneous contention in wait-free set agreement

Declares the RMW program model (`RMW.Request`, `RMW.Instruction`, `RMW.Program`, `RMW.Test`,
`RMW.Race`, `RMW.Program.Reach`, `RMW.Program.Safe`, `RMW.Program.WaitFree`, `RMW.Program.Racing`,
`RMW.Program.Limited`, `RMW.Achievable`) and the headline theorems `Claim.simultaneous` and
`Claim.capacity`.
-/

@[expose] public section

namespace TruthMines.Results.Interference

open Finset Function

namespace RMW

structure Request (S A W : Type) where
  addr : A
  post : W → W
  reply : W → S

inductive Instruction (D S A W : Type)
  | done (value : D)
  | call (q : Request S A W)

structure Program (P D S A W : Type) where
  initial : A → W
  start : P → D → S
  op : P → S → Instruction D S A W

/-- Two different counts of unavoidable simultaneous contention. -/
inductive Test
  /-- Count only nonblind operations that would change memory right now. -/
  | changing
  /-- Count pairs that fail all three global commutation and overwrite identities. -/
  | algebraic

def Test.cost : Test → ℕ
  | .changing => 1
  | .algebraic => 2

variable {P D S A W : Type} [DecidableEq P] [DecidableEq A]

def Request.Blind (q : Request S A W) :=
  (∀ a b, q.post a = q.post b) ∧ (∀ a b, q.reply a = q.reply b)

def Request.Changes (q : Request S A W) (m : A → W) :=
  ¬q.Blind ∧ q.post (m q.addr) ≠ m q.addr

/-- The first transformation overwrites the second. -/
def Erases (f g : W → W) := ∀ w, f (g w) = f w

/-- One identity for the whole state space, chosen for this pair of updates. -/
def Interfere (f g : W → W) :=
  Function.Commute f g ∨ Erases f g ∨ Erases g f

def Race (t : Test) (m : A → W) (q r : Request S A W) :=
  q.addr = r.addr ∧
    match t with
    | .changing => q.Changes m ∧ r.Changes m
    | .algebraic => ¬ Interfere q.post r.post

namespace Program

variable (M : Program P D S A W)

def init (u : P → D) : State P D S (A → W) :=
  ⟨u,M.initial,fun i => M.start i (u i),0⟩

def step (i : P) (x : State P D S (A → W)) : State P D S (A → W) :=
  match M.op i (x.pc i) with
  | .done _ => x
  | .call c =>
    let w := x.mem c.addr
    ⟨x.input,update x.mem c.addr (c.post w),update x.pc i (c.reply w),x.time+1⟩

inductive Reach : State P D S (A → W) → Prop
  | init (u : P → D) : Reach (M.init u)
  | step {x : State P D S (A → W)} (i : P) : Reach x → Reach (M.step i x)

def Safe (k : ℕ) :=
  ∀ x, M.Reach x → ∀ O : Finset D,
    (∀ d ∈ O, ∃ i, M.op i (x.pc i) = .done d) →
      O.card ≤ k ∧ ∀ d ∈ O, ∃ i, x.input i = d

def WaitFree :=
  ∀ (u : P → D) (sched : ℕ → P) (x : ℕ → State P D S (A → W)),
    x 0 = M.init u → (∀ n, x (n+1) = M.step (sched n) (x n)) →
    ∀ i, (∀ n, ∃ t ≥ n, sched t = i) → ∃ n d, M.op i ((x n).pc i) = .done d

def Poised (x : State P D S (A → W)) (i : P) (q : Request S A W) :=
  M.op i (x.pc i) = .call q

def Clash (t : Test) (x : State P D S (A → W)) (i j : P) :=
  i ≠ j ∧ ∃ q r, M.Poised x i q ∧ M.Poised x j r ∧ Race t x.mem q r

/-- Every member of I has a rival in I on this location, for the
specified test. The next operation is fixed by the private state. -/
def Racing (M : Program P D S A W) (t : Test) (x : State P D S (A → W)) (a : A)
    (I : Finset P) :=
  ∀ i ∈ I, (∃ q, M.Poised x i q ∧ q.addr = a) ∧ ∃ j ∈ I, M.Clash t x i j

def Limited (M : Program P D S A W) (t : Test) (c : ℕ) :=
  ∀ x, M.Reach x → ∀ a I, M.Racing t x a I → I.card ≤ c

end Program

/-- Existence of a deterministic wait-free k-set agreement protocol
with at most c simultaneous racers at any one location. There is no
bound on the number of locations or the size of their state spaces. -/
def Achievable (P D : Type) [DecidableEq P] (k : ℕ) (t : Test) (c : ℕ) :=
  ∃ (S A W : Type) (_ : DecidableEq A) (M : Program P D S A W),
    M.Safe k ∧ M.WaitFree ∧ M.Limited t c

end RMW

/-- A common reachable state for all the races. At a given location
the group is a subset of the processes poised to access that location.
Consequently the groups are disjoint. -/
def Claim.simultaneous : Prop :=
  ∀ {P D S A W : Type} [Fintype P] [LinearOrder P] [Fintype D] [DecidableEq A]
    {M : RMW.Program P D S A W} {k : ℕ} (t : RMW.Test),
    M.Safe k → M.WaitFree → k < Fintype.card D →
    ∃ (x : State P D S (A → W)) (B : Finset A) (I : A → Finset P),
      M.Reach x ∧ B.card ≤ k ∧
      (∀ a ∈ B, 2 ≤ (I a).card ∧ M.Racing t x a (I a)) ∧
      Fintype.card P + t.cost * B.card ≤ (∑ a ∈ B, (I a).card) + t.cost * k

/-- The matching upper and lower bounds for both tests. -/
def Claim.capacity : Prop :=
  ∀ {P D : Type} [Fintype P] [LinearOrder P] [Fintype D]
    {k : ℕ}, k < Fintype.card D → ∀ (t : RMW.Test) (c : ℕ),
    RMW.Achievable P D k t c ↔ Fintype.card P ≤ k * max t.cost c

end TruthMines.Results.Interference
