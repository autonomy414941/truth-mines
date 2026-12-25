module

public import TruthMines.Core.Automata.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Statements for Quadratic Reset Lengths Without Involutions

Declares the ternary-position automaton with a path to an absorbing sink (`Posn`, `State`,
`machine`, `act`) and the involution-free quadratic reset lower bound
(`Claim.involution_free_reset`).
-/

@[expose] public section

open Function TruthMines.Core.Automata

namespace TruthMines.Results.OddPeriodReset

abbrev Posn (d : ℕ) := ZMod d → ZMod 3

def rotate {d : ℕ} (x : Posn d) : Posn d := fun i => x (i + 1)

def unitVec (d : ℕ) : Posn d := fun i => if i = 0 then 1 else 0

abbrev State (d k : ℕ) :=
  {p : Posn d × Fin (k + 1) // p.1 = 0 ∨ p.2.val = 0}

def loc {d k : ℕ} (x : State d k) := x.val.1
def level {d k : ℕ} (x : State d k) := x.val.2.val

def home {d k : ℕ} (u : Posn d) : State d k := ⟨(u, 0), .inr rfl⟩
def path (d : ℕ) {k : ℕ} (i : ℕ) (hi : i ≤ k) : State d k := ⟨(0, ⟨i, by omega⟩), .inl rfl⟩
def sink (d k : ℕ) : State d k := path d k le_rfl

def machine (d k : ℕ) [NeZero d] : Automaton (State d k) Bool :=
  ⟨fun x b =>
    if x = sink d k then sink d k
    else if b then home (loc x + unitVec d)
    else if loc x = 0 then path d (min k (level x + 1)) (min_le_left ..)
    else home (rotate (loc x))⟩

def act (d k : ℕ) [NeZero d] (w : List Bool) (x : State d k) := (machine d k).eval x w

/-- In each dimension d = 3^r, a binary example on n = 2·3^d states.
Every periodic point of every word is fixed by its (3d)-th power,
and the reset threshold is at least n²/4 + 3n/4 − 5/2. -/
def Claim.involution_free_reset : Prop :=
  ∀ (r : ℕ),
    let d := 3 ^ r
    Fintype.card (State d (3 ^ d)) = 2 * 3 ^ d ∧
    (machine d (3 ^ d)).IsSynchronizing ∧
    (∀ (w : List Bool) (x : State d (3 ^ d)),
      (machine d (3 ^ d)).eval ((machine d (3 ^ d)).eval x w) w = x →
        (machine d (3 ^ d)).eval x w = x) ∧
    (∀ (w : List Bool) (x : State d (3 ^ d)) (m : ℕ), 0 < m →
      IsPeriodicPt (act d (3 ^ d) w) m x → IsPeriodicPt (act d (3 ^ d) w) (3 * d) x) ∧
    3 ^ d * (2 * 3 ^ d + 3) ≤ 2 * (machine d (3 ^ d)).resetThreshold + 5

end TruthMines.Results.OddPeriodReset
