module

public import TruthMines.Results.TwoRegisters.Statement
public import Mathlib.Data.Nat.Find

/-!
# Intermediate scan machine and schedule helpers
-/

@[expose] public section

namespace TruthMines.Results.TwoRegisters

variable {V S D : Type}

/-- The intermediate model. A scan can read both slots together. -/
inductive Command (V S D : Type)
  | scan (resume : Bank V → S)
  | post (where_ : Slot) (value : V) (resume : S)
  | done (value : D)

structure Machine (V S D : Type) where
  initial : Bank V
  start : Name → D → S
  next : Name → S → Command V S D

namespace Machine

variable (M : Machine V S D)

def step (c : State V S) : Option Name → State V S
  | none => c
  | some i =>
    match M.next i (c.pc i) with
    | .scan k => c.change i (k c.mem) c.mem
    | .post a v s => c.change i s (Function.update c.mem a v)
    | .done _ => c

def run (input : Name → D) (σ : Schedule) : ℕ → State V S
  | 0 => ⟨M.initial,fun i => M.start i (input i)⟩
  | n+1 => M.step (run input σ n) (σ n)

def Safe (k : ℕ) : Prop :=
  ∀ input σ t, ∃ out : Finset D, out.card ≤ k ∧
    ∀ i d, M.next i ((M.run input σ t).pc i) = .done d →
      d ∈ out ∧ ∃ j u, u < t ∧ σ u = some j ∧ input j = d

def TwoFree : Prop :=
  ∀ input σ, (∃ i t, ∀ u ≥ t, σ u ≠ some i) →
    ∀ j, (∀ t, ∃ u ≥ t, σ u = some j) →
      ∃ t d, M.next j ((M.run input σ t).pc j) = .done d

end Machine

/-- A name or an event occurs arbitrarily late. -/
def Often (p : ℕ → Prop) : Prop := ∀ t, ∃ u ≥ t, p u

theorem Often.later {p : ℕ → Prop} (h : ¬ Often p) : ∃ t, ∀ u ≥ t, ¬p u := by
  unfold Often at h
  push Not at h
  exact h

theorem combine {p : Name → ℕ → Prop} (h : ∀ i, ∃ t, ∀ u ≥ t, p i u) :
    ∃ t, ∀ i u, t ≤ u → p i u := by
  obtain ⟨a,ha⟩ := h .red
  obtain ⟨b,hb⟩ := h .green
  obtain ⟨c,hc⟩ := h .blue
  refine ⟨a+b+c,?_⟩
  intro i u hu
  cases i
  · exact ha u (by omega)
  · exact hb u (by omega)
  · exact hc u (by omega)

theorem Name.card : Fintype.card Name = 3 := by decide

end TruthMines.Results.TwoRegisters
