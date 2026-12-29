module

public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.LinearAlgebra.Span.Defs

/-!
# Normal derivatives of a pointed cubic along a seven-plane

Use seven coordinates `x i` indexed cyclically and a coordinate `z` at the point.
The pointed cubics have at least two factors from `x`. This package gives
sixteen explicit quadratic forms through the point whose products with those
seven coordinates span all pointed cubics. The assertion is universal in
commutative algebras, so in particular it applies to the polynomial ring.

This is the submersion calculation in the plane-through-a-node test for a
cubic in projective 23-space. For the geometric criterion see I. Shimada,
arXiv:math/0311180, Main Theorem and Theorem 7.2. The present package deals
only with the polynomial identity in that criterion.
-/

@[expose] public section

namespace TruthMines.Results.PointedCubic

variable {R : Type*} [CommRing R]

/-- The two last quadrics are the sums of pairs at distances two and three. -/
def cyclicPair (x : Fin 7 → R) (k : Fin 7) : R := ∑ i, x i * x (i + k)

/-- The cyclic list of normal derivatives. -/
def derivatives (x : Fin 7 → R) (z : R) : Set R :=
  {u | (∃ i, u = x i * x i) ∨ (∃ i, u = x i * (z + x (i + 1))) ∨
        u = cyclicPair x 2 ∨ u = cyclicPair x 3}

/-- First-order variations of the plane through the fixed point. -/
def variations (x : Fin 7 → R) (z : R) : Set R :=
  {u | ∃ i q, q ∈ derivatives x z ∧ u = x i * q}

/-- The monomials in the cube of the linear system with at least two
coordinates through the point. -/
def pointed (x : Fin 7 → R) (z : R) : Set R :=
  {u | ∃ i j, u = x i * (x j * z) ∨ ∃ k, u = x i * (x j * x k)}

/-- The plane differential surjects onto all pointed cubics, universally. -/
def Claim.cubicSpan : Prop :=
  ∀ {R : Type*} [CommRing R] [Algebra ℚ R] (x : Fin 7 → R) (z : R),
    Submodule.span ℚ (variations x z) = Submodule.span ℚ (pointed x z)

end TruthMines.Results.PointedCubic
