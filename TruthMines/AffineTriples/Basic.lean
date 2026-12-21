module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Counting affine copies of {0,1,3} in an integer set -/

@[expose] public section

open Finset

namespace TruthMines.AffineTriples

/-- Both signs of the step are allowed. The first two points determine the third. -/
def copies (A : Finset ℤ) : ℕ :=
  ((A ×ˢ A).filter (fun (x,y) ↦ x ≠ y ∧ x + 3 * (y - x) ∈ A)).card

/-- Maximum in Green's problem 24, with the conventions of Formal Conjectures. -/
noncomputable def extremal (n : ℕ) : ℕ :=
  sSup {k | ∃ A : Finset ℤ, A.card = n ∧ k = copies A}

end TruthMines.AffineTriples
