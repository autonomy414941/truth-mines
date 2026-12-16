module

public import TruthMines.Interference.Order

/-!
# Deterministic shared-state protocols

Each action chooses a deterministic transformation of the shared
state. Its label and private reply may depend on the pre-update memory.
This encompasses private steps, read-only steps and arbitrary total
atomic operations on any collection of objects.
Only active steps count towards the length of an execution.
-/

@[expose] public section

namespace TruthMines.Interference

open Finset Function

inductive Action (D S U V : Type)
  | done (value : D)
  | act (update : V → U) (resume : V → S)

structure Protocol (P D S U V : Type) where
  initial : V
  change : U → V → V
  start : P → D → S
  next : P → S → Action D S U V

structure State (P D S V : Type) where
  input : P → D
  mem : V
  pc : P → S
  time : ℕ

namespace Protocol

variable {P D S U V : Type} [DecidableEq P] (M : Protocol P D S U V)

def init (u : P → D) : State P D S V := ⟨u,M.initial,fun i => M.start i (u i),0⟩

def step (i : P) (x : State P D S V) : State P D S V :=
  match M.next i (x.pc i) with
  | .done _ => x
  | .act a f => ⟨x.input,M.change (a x.mem) x.mem,update x.pc i (f x.mem),x.time+1⟩

inductive Exec : State P D S V → State P D S V → Prop
  | refl (x) : Exec x x
  | cons {x y} (i : P) : Exec (M.step i x) y → Exec x y

def Reach (x : State P D S V) : Prop := ∃ u, M.Exec (M.init u) x

def Returns (x : State P D S V) (d : D) : Prop := ∃ i, M.next i (x.pc i) = .done d

def Safe (k : ℕ) : Prop :=
  ∀ x, M.Reach x → ∀ O : Finset D, (∀ d ∈ O, M.Returns x d) →
    O.card ≤ k ∧ ∀ d ∈ O, ∃ i, x.input i = d

def WaitFree : Prop :=
  ∀ (u : P → D) (sched : ℕ → P) (x : ℕ → State P D S V),
    x 0 = M.init u → (∀ n, x (n+1) = M.step (sched n) (x n)) →
    ∀ i, (∀ n, ∃ t ≥ n, sched t = i) → ∃ n d, M.next i ((x n).pc i) = .done d

def Bounded : Prop := ∃ N, ∀ x, M.Reach x → x.time ≤ N

/-- An event names the caller and the update chosen by that caller. -/
def effect (e : P × U) : V → V := M.change e.2

def Poised (x : State P D S V) (e : P × U) : Prop :=
  ∃ a f, M.next e.1 (x.pc e.1) = .act a f ∧ a x.mem = e.2

theorem other (i j : P) (x : State P D S V) (ne : j ≠ i) :
    (M.step i x).pc j = x.pc j := by unfold step; split <;> simp [ne]

theorem input (i : P) (x : State P D S V) : (M.step i x).input = x.input := by
  unfold step; split <;> rfl

theorem stopped {x : State P D S V} {i : P} {d : D} (h : M.next i (x.pc i) = .done d) :
    M.step i x = x := by simp [step,h]

theorem preserves {x : State P D S V} {i : P} {d : D} (h : M.next i (x.pc i) = .done d)
    (j : P) : M.next i ((M.step j x).pc i) = .done d := by
  by_cases e : i = j
  · subst j; rwa [stopped M h]
  rwa [other _ _ _ _ e]

variable {M} {x y z : State P D S V} {e : P × U}

omit [DecidableEq P] in
theorem Poised.unique {b : P × U} (h : M.Poised x e) (g : M.Poised x b) (eq : e.1 = b.1) :
    e = b := by
  obtain ⟨a,f,h,h'⟩ := h
  obtain ⟨c,d,g,g'⟩ := g
  rw [eq,g] at h
  exact Prod.ext eq (by rw [← h',← g',(Action.act.inj h).1])

theorem Poised.perform (h : M.Poised x e) :
    (M.step e.1 x).mem = M.effect e x.mem ∧ (M.step e.1 x).time = x.time + 1 := by
  obtain ⟨a,f,h,he⟩ := h
  simp [step,h,effect,he]

theorem Exec.trans (h : M.Exec x y) (g : M.Exec y z) : M.Exec x z := by
  induction h with
  | refl => exact g
  | cons i _ ih => exact .cons i (ih g)

theorem Reach.step (h : M.Reach x) (i : P) : M.Reach (M.step i x) := by
  obtain ⟨u,hu⟩ := h
  exact ⟨u,hu.trans (.cons i (.refl _))⟩

end Protocol

/-- A plan can label an operation by what it would do in the present
memory. The label of a later event in a batch must survive each
permitted predecessor. -/
structure Plan {P D S U V : Type} (M : Protocol P D S U V) extends Rule M.effect where
  retains : ∀ {m i j}, compat m i j → ¬prior j i →
    ∀ q a f, M.next j.1 q = .act a f → a m = j.2 → a (M.effect i m) = j.2

end TruthMines.Interference
