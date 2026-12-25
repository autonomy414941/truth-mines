module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Pairing

/-!
# Statements for Four-Process 2-Set Agreement with One Swap Object

Declares the swap-only protocol model for four processes and one shared
natural-number swap object, together with `Claim.counterexample` refuting
the `n - k` lower-bound conjecture of Sean Ovens (DISC 2023, §5).
-/

@[expose] public section

namespace TruthMines.Results.OneSwap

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
  w.foldl P.step ⟨P.initial, fun i => P.start i (input i)⟩

def result (input : Input) (w : List Name) (i : Name) : Option ℕ :=
  P.output i ((P.run input w).localState i)

/-- All returns in every finite execution, with participation at return time. -/
def Safe (k : ℕ) : Prop :=
  ∀ input w, ∃ values : Finset ℕ, values.card ≤ k ∧
    ∀ u v, w = u ++ v → ∀ i d, P.result input u i = some d →
      d ∈ values ∧ ∃ j ∈ u, input j = d

/-- After any prefix, three consecutive turns suffice for each process. -/
def ThreeSteps : Prop :=
  ∀ input w i, ∃ d, P.result input (w ++ [i, i, i]) i = some d

end Protocol

/-- The state type is private. Exactly one shared natural number is available. -/
def Possible : Prop := ∃ (S : Type) (P : Protocol S), P.Safe 2 ∧ P.ThreeSteps

/-- For `n = 4` and `k = 2` a single swap object with natural-number
contents suffices. Three consecutive steps suffice from every prefix. -/
def Claim.counterexample : Prop :=
  Fintype.card Name = 4 ∧ 1 < Fintype.card Name - 2 ∧ Possible

end TruthMines.Results.OneSwap
