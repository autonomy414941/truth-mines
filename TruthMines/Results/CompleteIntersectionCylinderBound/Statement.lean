module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Order.Ring.Int

/-!
# The numerical bound for complete intersection cylinders

The coefficient function below is that of
`(1-z)^(-c-1) ∏ (1+z+⋯+z^(a-1))`, the Hilbert series of a complete
intersection of dimension `c` and multidegree `degrees`. The parameter dimension
subtracts the number of independent conditions for a form of degree `d`.

The cutoff here is the pointed or cylinder cutoff. It differs from the
generic existence cutoff for linear spaces. See Shimada, arXiv:math/0311180,
Theorem 7.2 and Ballico, Bik, Oneto, Ventura, arXiv:2102.11549, Section 3.
This package proves a Hilbert function comparison, not a statement about
the cohomology of a variety.
-/

@[expose] public section

namespace TruthMines.Results.CompleteIntersectionCylinderBound

/-- Coefficients outside nonnegative degrees are zero. -/
def hilbert (c : ℕ) : List ℕ → ℤ → ℤ
  | [], j => if 0 ≤ j then ((c + j.toNat).choose c : ℤ) else 0
  | a :: rest, j => ∑ i ∈ Finset.range a, hilbert c rest (j - i)

/-- The dimension count for complete intersections contained in a hypersurface. -/
def dimension (c d : ℕ) (degrees : List ℕ) : ℤ :=
  (degrees.map fun a : ℕ => hilbert c degrees a).sum - hilbert c degrees d

/-- The dimension count for linear spaces of the same dimension and codimension. -/
def planeDimension (c d r : ℕ) : ℤ :=
  (r : ℤ) * ((c : ℤ) + 1) - ((c + d).choose c : ℤ)

/-- Outside the plane cylinder range, a list of complementary minima gives
no larger parameter dimension than the all-linear list. Both counts are
strictly below the degree `(n-1)-2c` for `n = c + degrees.length`. -/
def Claim.cylinderBound : Prop :=
  ∀ (c d : ℕ) (degrees : List ℕ), 2 ≤ c → 3 ≤ d →
    (∀ a ∈ degrees, 1 ≤ a ∧ 2 * a ≤ d) →
    c * degrees.length + c + 1 < (c + d).choose c →
    dimension c d degrees ≤ planeDimension c d degrees.length ∧
      planeDimension c d degrees.length < (degrees.length : ℤ) - c - 1

/-- All cases of equality in the first comparison. The exceptional quartic
lists in projective seven-space have at most three quadratic entries. -/
def Claim.equalityCases : Prop :=
  ∀ (c d : ℕ) (degrees : List ℕ), 2 ≤ c → 3 ≤ d →
    (∀ a ∈ degrees, 1 ≤ a ∧ 2 * a ≤ d) →
    c * degrees.length + c + 1 < (c + d).choose c →
    (dimension c d degrees = planeDimension c d degrees.length ↔
      (∀ a ∈ degrees, a = 1) ∨
        (c = 2 ∧ d = 4 ∧ degrees.length = 5 ∧ degrees.count 2 ≤ 3))

end TruthMines.Results.CompleteIntersectionCylinderBound
