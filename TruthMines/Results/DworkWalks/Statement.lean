module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The doubling inequality for affine residue sums.

A signed jump list on a prime grid is an integer-valued function.
The unnormalized sum below is the prime times a centered height
when the jumps sum to zero. The arithmetic bound on missing letters
is used at the deepest Hodge step for Dwork pencils. This file
does not identify the sums with geometric Hodge indices. -/

@[expose] public section

namespace TruthMines.Results.DworkWalks

open Finset

variable {p : ℕ} [Fact p.Prime]

/-- Evaluate a finite affine transform with the given test function. -/
def transform (D f : ZMod p → ℤ) (u b : ZMod p) : ℤ :=
  ∑ i, D i * f (u * i + b)

/-- Least nonnegative residues, with values coerced to the integers. -/
def walk (D : ZMod p → ℤ) (u b : ZMod p) : ℤ :=
  transform D (fun x => x.val) u b

/-- All the sums on the grid have absolute value at most p times h. -/
def Bounded (D : ZMod p → ℤ) (h : ℤ) : Prop :=
  ∀ u b, |walk D u b| ≤ (p : ℤ) * h

/-- The half-grid shift on the odd grid. -/
def shift (p : ℕ) : ZMod p := ↑(p / 2)

/-- Positions of multiplicity zero when the multiplicities are D + 1. -/
def missing (D : ZMod p → ℤ) : Finset (ZMod p) := {i | D i = -1}

/-- The transform has an exact second moment for any test function. -/
def Claim.moment : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (D f : ZMod p → ℤ), (∑ i, D i) = 0 →
    (∑ u, ∑ b, transform D f u b ^ 2) =
      ((p : ℤ) * (∑ x, f x ^ 2) - (∑ x, f x) ^ 2) * ∑ i, D i ^ 2

/-- The specialization to least residues. -/
def Claim.residues : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (D : ZMod p → ℤ), (∑ i, D i) = 0 →
    12 * (∑ u, ∑ b, walk D u b ^ 2) =
      (p : ℤ) ^ 2 * ((p : ℤ) ^ 2 - 1) * ∑ i, D i ^ 2

/-- A doubled affine argument splits into two translates. -/
def Claim.doubling : Prop :=
  ∀ {p : ℕ} [Fact p.Prime], p ≠ 2 → ∀ (D : ZMod p → ℤ), (∑ i, D i) = 0 →
    ∀ u b, walk D (2 * u) (2 * b) = walk D u b + walk D u (b + shift p)

/-- The jump norm bound on odd prime grids. -/
def Claim.norm : Prop :=
  ∀ {p : ℕ} [Fact p.Prime], p ≠ 2 → ∀ (D : ZMod p → ℤ) (h : ℤ),
    (∑ i, D i) = 0 → Bounded D h →
      ((p : ℤ) + 1) * (∑ i, D i ^ 2) ≤ 8 * (p : ℤ) * h ^ 2

/-- Height at most one in the undoubled convention implies squared norm
at most six and at most three missing positions. The extremal case has
only simple nonzero jumps. -/
def Claim.levelOne : Prop :=
  ∀ {p : ℕ} [Fact p.Prime], p ≠ 2 → ∀ (D : ZMod p → ℤ),
    (∑ i, D i) = 0 → Bounded D 1 →
      (∑ i, D i ^ 2) ≤ 6 ∧ (missing D).card ≤ 3 ∧
        ((missing D).card = 3 → ∀ i, |D i| ≤ 1)

end TruthMines.Results.DworkWalks
