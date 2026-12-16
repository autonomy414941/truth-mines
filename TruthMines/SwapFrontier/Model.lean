module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Fin

/-!
# One-shot set agreement with swap-only objects

There are n named processes and m objects holding natural numbers.
An active process chooses an address and a symbol before receiving
the displaced symbol. Pure private steps are also allowed. A return
is permanent. Proposal values can be arbitrary natural numbers.
-/

@[expose] public section

namespace TruthMines.SwapFrontier

open Finset Function

variable {n m k : ℕ} {S : Type}

inductive Action (m : ℕ) (S : Type)
  | internal (s : S)
  | swap (a : Fin m) (post : ℕ) (resume : ℕ → S)

structure Protocol (n m : ℕ) (S : Type) where
  initial : Fin m → ℕ
  start : Fin n → ℕ → S
  next : Fin n → S → Action m S
  output : Fin n → S → Option ℕ

structure State (n m : ℕ) (S : Type) where
  mem : Fin m → ℕ
  pc : Fin n → S

namespace Protocol

variable (P : Protocol n m S)

def first (u : Fin n → ℕ) : State n m S := ⟨P.initial,fun i => P.start i (u i)⟩

def step (x : State n m S) (i : Fin n) : State n m S :=
  if P.output i (x.pc i) = none then
    match P.next i (x.pc i) with
    | .internal s => ⟨x.mem,update x.pc i s⟩
    | .swap a post f => ⟨update x.mem a post,update x.pc i (f (x.mem a))⟩
  else x

def run (u : Fin n → ℕ) (w : List (Fin n)) := w.foldl P.step (P.first u)

def result (u : Fin n → ℕ) (w : List (Fin n)) (i : Fin n) :=
  P.output i ((P.run u w).pc i)

/-- All returns in every finite execution, with participation at return time. -/
def Safe (k : ℕ) : Prop :=
  ∀ u w, ∃ V : Finset ℕ, V.card ≤ k ∧
    ∀ a b, w = a ++ b → ∀ i d, P.result u a i = some d →
      d ∈ V ∧ ∃ j ∈ a, u j = d

def ObstructionFree : Prop :=
  ∀ u w i, ∃ t d, P.result u (w ++ List.replicate t i) i = some d

theorem append (u : Fin n → ℕ) (w : List (Fin n)) (i : Fin n) :
    P.run u (w ++ [i]) = P.step (P.run u w) i := by simp [run,List.foldl_append]

theorem other (x : State n m S) {i j : Fin n} (ne : j ≠ i) :
    (P.step x i).pc j = x.pc j := by
  unfold step
  split
  · split <;> simp [ne]
  rfl

variable {P} {u : Fin n → ℕ} {w : List (Fin n)} {i : Fin n} {d : ℕ}

theorem persists (h : P.result u w i = some d) (v : List (Fin n)) :
    P.result u (w ++ v) i = some d := by
  induction v using List.reverseRecOn with
  | nil => simpa
  | append_singleton v j ih =>
    unfold result at ih ⊢
    rw [← List.append_assoc,append]
    by_cases e : i = j
    · subst j; simp [step,ih]
    rw [other _ _ e,ih]

end Protocol

def Possible (n m k : ℕ) : Prop :=
  ∃ (S : Type) (P : Protocol n m S), P.Safe k ∧ P.ObstructionFree

end TruthMines.SwapFrontier
