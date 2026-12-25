module

public import TruthMines.Core.Automata.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.FinCases

/-!
# Statements for Binary Reset Thresholds with a Sink

Declares the almost-permutation automaton with an attached path to an absorbing sink
(`Body`, `State`, `Place`, `engine`, `Body.machine`, `sink`) and the quadratic lower
bound `(n^2 + 10n - 127) / 4` (`Claim.binary_sink_threshold`).
-/

@[expose] public section

open Function TruthMines.Core.Automata

namespace TruthMines.Results.BinarySinkReset

structure Body (X : Type) extends Automaton (Option X) Bool where
  inj : ∀ b, Injective (fun x => step x b)
  fixed : step none true = none
  fourth : ∀ x, step (step (step (step x true) true) true) true = x

abbrev State (X : Type) (k : ℕ) := X ⊕ Fin (k + 1)

def home {X : Type} (k : ℕ) : Option X → State X k
  | none => .inr 0
  | some x => .inl x

def level {X : Type} {k : ℕ} (i : ℕ) (h : i ≤ k) : State X k := .inr ⟨i, by omega⟩

def sink (X : Type) (k : ℕ) : State X k := level k le_rfl

namespace Body

def machine {X : Type} (G : Body X) (k : ℕ) : Automaton (State X k) Bool where
  step s b := match s with
    | .inl x => home k (G.step (some x) b)
    | .inr i =>
      if h : i.val = k then sink X k
      else if b then level (i.val + 1) (by omega)
      else home k (G.step none false)

end Body

abbrev Place (m : ℕ) := Fin 8 ⊕ Fin (m + 1)
abbrev Slot (m : ℕ) := Option (Place m)

def core {m : ℕ} (i : Fin 8) : Slot m := some (.inl i)
def track {m : ℕ} (i : Fin (m + 1)) : Slot m := some (.inr i)

def shift {m : ℕ} : Slot m → Slot m
  | none => core 0
  | some (.inl i) => match i.val with
    | 0 => none
    | 2 => core 6
    | 4 => core 7
    | 6 => core 2
    | 7 => track 0
    | _ => core i
  | some (.inr i) => if h : i.val < m then track ⟨i.val + 1, by omega⟩ else core 4

def back {m : ℕ} : Slot m → Slot m
  | none => core 0
  | some (.inl i) => match i.val with
    | 0 => none
    | 2 => core 6
    | 4 => track (Fin.last m)
    | 6 => core 2
    | 7 => core 4
    | _ => core i
  | some (.inr i) => if i.val = 0 then core 7 else track ⟨i.val - 1, by omega⟩

def turn {m : ℕ} : Slot m → Slot m
  | none => none
  | some (.inl i) => match i.val with
    | 0 => core 3
    | 1 => core 0
    | 2 => core 1
    | 3 => core 2
    | 4 => core 5
    | 5 => core 7
    | 6 => core 4
    | _ => core 6
  | some (.inr i) => track i.rev

def engine (m : ℕ) : Body (Place m) where
  step x b := if b then turn x else shift x
  inj b := by
    cases b
    · exact LeftInverse.injective (f := shift) (g := back) fun x => by
        rcases x with _ | i | i
        · rfl
        · fin_cases i <;> rfl
        · rw [shift]
          split
          · simp [back, track]
          · have hi : Fin.last m = i := Fin.ext (by simp; omega)
            exact congrArg track hi
    · exact LeftInverse.injective (f := turn) (g := fun x => turn (turn (turn x))) fun x => by
        rcases x with _ | i | i
        · rfl
        · fin_cases i <;> rfl
        · simp [turn, track]
  fixed := rfl
  fourth x := by
    rcases x with _ | i | i
    · rfl
    · fin_cases i <;> rfl
    · simp [turn, track]

/-- At every n ≥ 14 there is a binary n-state synchronizing automaton
with a sink and reset threshold at least (n²+10n−127)/4. -/
def Claim.binary_sink_threshold : Prop :=
  ∀ (n : ℕ), 14 ≤ n →
    ∃ m k : ℕ, Fintype.card (State (Place m) k) = n ∧
      (∀ b, ((engine m).machine k).step (sink _ k) b = sink _ k) ∧
      ((engine m).machine k).IsSynchronizing ∧
      n ^ 2 + 10 * n ≤ 4 * ((engine m).machine k).resetThreshold + 127

end TruthMines.Results.BinarySinkReset
