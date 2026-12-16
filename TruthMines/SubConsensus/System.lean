module

public import TruthMines.TwoShot.Machine
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Unrestricted state machines and wait-freedom on infinite schedules
-/

@[expose] public section

namespace TruthMines.SubConsensus

open Function
open scoped Classical
open TwoShot

/-- No termination or branching condition on the code. Each transition
depends on the actor's current state and one atomic reply. -/
inductive Instruction (P : Type) (K : Kit) (S D : Type)
  | done (d : D)
  | ask (c : Call P K) (f : c.Result → S)

structure System (P : Type) (K : Kit) (S D : Type) where
  mem : Memory P K
  start : P → D → S
  next : P → S → Instruction P K S D

structure World (P : Type) (K : Kit) (S : Type) where
  mem : Memory P K
  pc : P → S

variable {P S D : Type} {K : Kit}

namespace System

variable (M : System P K S D)

def init (u : P → D) : World P K S := ⟨M.mem,fun p => M.start p (u p)⟩

noncomputable def step (x : World P K S) (p : P) : World P K S :=
  match M.next p (x.pc p) with
  | .done _ => x
  | .ask c f =>
    let r := c.eval p x.mem
    ⟨r.1,update x.pc p (f r.2)⟩

noncomputable def run (u : P → D) (l : List P) := l.foldl M.step (M.init u)

def Decided (x : World P K S) (p : P) (d : D) := M.next p (x.pc p) = .done d

def Active (x : World P K S) (p : P) := ∀ d, ¬M.Decided x p d

def WaitFree :=
  ∀ (u : P → D) (s : ℕ → P) (x : ℕ → World P K S),
    x 0 = M.init u → (∀ t, x (t+1) = M.step (x t) (s t)) →
    ∀ p, (∀ n, ∃ t ≥ n, s t = p) → ∃ t d, M.Decided (x t) p d

def Valid :=
  ∀ (u : P → D) (l : List P) (p : P) (d : D),
    M.Decided (M.run u l) p d → ∃ q, u q = d

def Agrees :=
  ∀ (u : P → D) (l : List P) (p q : P) (d e : D),
    M.Decided (M.run u l) p d → M.Decided (M.run u l) q e → d = e

def Two :=
  ∀ (u : P → D) (l : List P), ∃ a b, ∀ (p : P) (d : D),
    M.Decided (M.run u l) p d → d = a ∨ d = b

/-- Only register operations and object calls are used along executions. -/
def Ordinary :=
  ∀ (u : P → D) (l : List P) (p q : P) (m : K.Msg)
    (f : (Call.post (K := K) q m).Result → S),
    M.next p ((M.run u l).pc p) ≠ .ask (.post q m) f

structure Solves : Prop where
  live : M.WaitFree
  valid : M.Valid
  agree : M.Agrees

structure SolvesTwo : Prop where
  live : M.WaitFree
  ordinary : M.Ordinary
  valid : M.Valid
  agree : M.Two

variable {M} {x : World P K S} {p q : P} {d : D}

theorem stopped (h : M.Decided x p d) : M.step x p = x := by
  unfold Decided at h
  simp [step,h]

theorem other (M : System P K S D) (x : World P K S) (h : q ≠ p) :
    (M.step x p).pc q = x.pc q := by
  unfold step
  split
  · rfl
  · exact update_of_ne h _ _

theorem keep (h : M.Decided x p d) (q : P) : M.Decided (M.step x q) p d := by
  by_cases e : p = q
  · subst q; rwa [stopped h]
  · unfold Decided; rw [M.other x e]; exact h

end System

end TruthMines.SubConsensus
