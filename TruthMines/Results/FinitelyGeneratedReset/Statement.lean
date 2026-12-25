module

public import TruthMines.Core.Automata.Basic
public import Mathlib.Data.Fintype.Option

/-!
# Definitions and Claim for Finitely Generated Reset Languages Requiring `n` Letters

Defines the strongly connected binary family `dfa d` on `2 * d + 2` states and its explicit finite
generating set `generators d`, together with `Claim.finitely_generated_reset`.
-/

@[expose] public section

open Finset TruthMines.Core.Automata

namespace TruthMines.Results.FinitelyGeneratedReset

abbrev State (d : ℕ) := Option (Fin (2 * d + 1))

def middle (d : ℕ) : State d := some ⟨d, by omega⟩
def last (d : ℕ) : State d := some (Fin.last (2 * d))

def jump (d i : ℕ) : State d :=
  if i = 0 then middle d else if i ≤ d then last d else if i = d + 1 then none else middle d

def dfa (d : ℕ) : Automaton (State d) Bool where
  step x b := match x with
    | none => if b then last d else none
    | some i => if b then jump d i.val else some ⟨i.val - 1, by omega⟩

def runA (i : ℕ) := List.replicate i false
def gap (i : ℕ) := runA i ++ [true]
def two (j : ℕ) := [true] ++ gap j

def generators (d : ℕ) : Finset (List Bool) :=
  insert (gap d ++ runA (2 * d))
    (((range (d - 1)).image (fun j => two j ++ runA (2 * d))) ∪
      ((Ico d (2 * d)).image (fun j => two (d - 1) ++ gap j)))

/-- At every even order `n ≥ 4`, a strongly connected binary DFA whose
reset language is generated as a two-sided ideal by an explicit finite
set, with shortest reset word of length `n`. -/
def Claim.finitely_generated_reset : Prop :=
  ∀ (d : ℕ), 0 < d →
    Fintype.card (State d) = 2 * d + 2 ∧
    (dfa d).IsStronglyConnected ∧
    (∀ w, (dfa d).IsResetWord w ↔ ∃ g ∈ generators d, g <:+: w) ∧
    (dfa d).IsSynchronizing ∧
    (dfa d).resetThreshold = Fintype.card (State d)

end TruthMines.Results.FinitelyGeneratedReset
