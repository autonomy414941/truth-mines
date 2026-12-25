module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Lattice.Nat

/-! # Statements for the eventual exact maximum in Green's problem 24 -/

@[expose] public section

open Finset

namespace TruthMines.Results.AffineTriples

/-- Both signs of the step are allowed. The first two points determine the third. -/
def copies (A : Finset ℤ) : ℕ :=
  ((A ×ˢ A).filter (fun (x,y) ↦ x ≠ y ∧ x + 3 * (y - x) ∈ A)).card

/-- Maximum in Green's problem 24, with the conventions of Formal Conjectures. -/
noncomputable def extremal (n : ℕ) : ℕ :=
  sSup {k | ∃ A : Finset ℤ, A.card = n ∧ k = copies A}

/-- The diagonal contributes exactly the linear term in the finite extremal count.
Both signs of a nonzero step count, for arbitrary finite subsets of the integers. -/
def Claim.bounded_remainder : Prop :=
  ∀ n : ℕ, n ^ 2 ≤ 3 * (extremal n + n) ∧ 3 * (extremal n + n) ≤ n ^ 2 + 2 * 10 ^ 56

/-- Eventual exact maximum, including the rounding term at multiples of three. -/
def Claim.eventual_exact : Prop :=
  ∀ n : ℕ, 10 ^ 84 ≤ n → extremal n + n = n ^ 2 / 3 + 1

end TruthMines.Results.AffineTriples
