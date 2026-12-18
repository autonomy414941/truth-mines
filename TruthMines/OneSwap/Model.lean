module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Pairing

/-!
# Four processes and one swap object

A swap replaces the one shared natural number with a new number and
returns the old number. The new number depends only on the process's
name and state before the operation. There is no separate read.

Histories are finite lists of names in chronological order. Scheduling
a process after its return has no effect.
-/

@[expose] public section

namespace TruthMines.OneSwap

abbrev Name := Fin 4
abbrev Input := Name → ℕ

structure Protocol (S : Type) where
  initial : ℕ
  start : Name → ℕ → S
  send : Name → S → ℕ
  resume : Name → S → ℕ → S
  output : Name → S → Option ℕ

structure State (S : Type) where
  slot : ℕ
  localState : Name → S

namespace Protocol

variable {S : Type} (P : Protocol S)

def step (c : State S) (i : Name) : State S :=
  match P.output i (c.localState i) with
  | some _ => c
  | none => ⟨P.send i (c.localState i),
      Function.update c.localState i (P.resume i (c.localState i) c.slot)⟩

def run (input : Input) (w : List Name) : State S :=
  w.foldl P.step ⟨P.initial,fun i => P.start i (input i)⟩

theorem append (input : Input) (w : List Name) (i : Name) :
    P.run input (w ++ [i]) = P.step (P.run input w) i := by
  simp [run,List.foldl_append]

def result (input : Input) (w : List Name) (i : Name) : Option ℕ :=
  P.output i ((P.run input w).localState i)

/-- All returns in every finite execution, with participation at return time. -/
def Safe (k : ℕ) : Prop :=
  ∀ input w, ∃ values : Finset ℕ, values.card ≤ k ∧
    ∀ u v, w = u ++ v → ∀ i d, P.result input u i = some d →
      d ∈ values ∧ ∃ j ∈ u, input j = d

/-- After any prefix, three consecutive turns suffice for each process. -/
def ThreeSteps : Prop :=
  ∀ input w i, ∃ d, P.result input (w ++ [i,i,i]) i = some d

variable {P} {input : Input} {w : List Name} {i : Name} {d : ℕ}

theorem persists (h : P.result input w i = some d) (v : List Name) :
    P.result input (w ++ v) i = some d := by
  induction v using List.reverseRecOn with
  | nil => simpa
  | append_singleton v j ih =>
    unfold result at ih ⊢
    rw [← List.append_assoc,append]
    unfold step
    by_cases e : i = j
    · subst j; rw [ih]; exact ih
    split
    · exact ih
    simpa [e]

end Protocol

/-- The state type is private. Exactly one shared natural number is available. -/
def Possible : Prop := ∃ (S : Type) (P : Protocol S), P.Safe 2 ∧ P.ThreeSteps

end TruthMines.OneSwap
