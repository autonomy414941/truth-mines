module

public import TruthMines.Results.TwoCycleReset.Statement
public import TruthMines.Core.Automata.Basic

/-!
# Statement for Bounded-Cycle Reset Threshold Bound

States the subcubic reset threshold bound `O_R(n^(3 - 1/exponent R))` for every
synchronizing complete deterministic automaton having a letter with at most `R`
directed cycles.
-/

@[expose] public section

open Finset TruthMines.Core.Automata TruthMines.Results.TwoCycleReset

namespace TruthMines.Results.BoundedCycleReset

def AtMostCycles {Q α : Type*} (A : Automaton Q α) (c : α) (R : ℕ) : Prop :=
  ∀ (m : ℕ) (X : Fin m → Finset Q), (∀ i, Closed A c (X i)) →
    (∀ i j, i ≠ j → Disjoint (X i) (X j)) → m ≤ R

def next (R a : ℕ) := (R+1)*(a+10)

def level (R : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => next R (level R i)

/-- The reciprocal of the power saving. -/
def exponent (R : ℕ) := level R R

def logPower (R : ℕ) := 2 * 4^R + 6

/-- A lower cutoff for the integer root in the choice of parameters. -/
def cutoff (R : ℕ) := 8+R^2+exponent R*logPower R

/-! ## Claims -/

/-- For each fixed R the reset threshold is O_R(n^(3−1/exponent R))
whenever a letter has at most R cycles. No connectivity hypothesis is
needed, and other letters and cycle lengths are unrestricted. -/
def Claim.bounded_cycles_subcubic.{u_1, u_2} : Prop :=
  ∀ {Q : Type u_1} {α : Type u_2} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : Automaton Q α) (c : α) (R : ℕ),
    0 < R → AtMostCycles A c R → A.IsSynchronizing →
    A.resetThreshold ^ exponent R * Fintype.card Q ≤
      ((cutoff R + 2*(2*R+8)) * Fintype.card Q^3) ^ exponent R

end TruthMines.Results.BoundedCycleReset
