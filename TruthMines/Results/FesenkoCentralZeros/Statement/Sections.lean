module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.MordellWeil.Invariants

/-!
# Rational abscissae and the number of sections
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.FesenkoCentralZeros

open Filter Finset
open scoped Classical Topology

/-- An integral cubic model for a rational elliptic curve. -/
def curve (A B C : ℤ) : WeierstrassCurve ℚ := ⟨0, A, 0, B, C⟩

/-- The binary cubic b³ f(a/b). -/
def binary (A B C a b : ℤ) : ℤ :=
  a^3 + A*a^2*b + B*a*b^2 + C*b^3

/-- The radicand in the point with abscissa a/b. -/
def radicand (A B C a b : ℤ) : ℤ := b * binary A B C a b

/-- Number of rational sections used in the comparison. -/
def basisSections {K : Type*} [Field K] [DecidableEq K] (W : WeierstrassCurve K) : ℕ :=
  Module.finrank ℤ W.toAffine.Point + 1

/-- The size of the torsion subgroup. -/
def torsionSize {K : Type*} [Field K] [DecidableEq K] (W : WeierstrassCurve K) : ℕ :=
  Nat.card (AddCommGroup.torsion W.toAffine.Point)

/-- One projective slope at the prime p. -/
def reducesTo (r : ℕ → ℤ) (p : ℕ) (a b : ℤ) : Prop :=
  (p : ℤ) ∣ a - r p * b

/-- Simple roots with no nonzero lift of height at most 2. -/
def goodRoot (A B C : ℤ) (X : ℕ) (r : ℕ → ℤ) (p : ℕ) : Prop :=
  p.Prime ∧ X < p ∧ p ≤ 2*X ∧ (p : ℤ) ∣ binary A B C (r p) 1 ∧
  ¬(p : ℤ) ∣ 3*(r p)^2 + 2*A*r p + B ∧
  ∀ a b : ℤ, a.natAbs ≤ 2 → b.natAbs ≤ 2 → reducesTo r p a b → b = 0

/-- Two disjoint sets of prime directions. No rational root of the
cubic may reduce to both a chosen direction on the left and one on
the right, in integral coordinates with invertible denominator. -/
def directions (A B C : ℤ) (X : ℕ) (P Q : Finset ℕ) (r : ℕ → ℤ) : Prop :=
  Disjoint P Q ∧ (∀ p ∈ P ∪ Q, goodRoot A B C X r p) ∧
  ∀ p ∈ P, ∀ q ∈ Q, ∀ a b : ℤ, ¬(p : ℤ) ∣ b → ¬(q : ℤ) ∣ b →
    reducesTo r p a b → reducesTo r q a b → binary A B C a b ≠ 0

/-- Bound for |b³ f(a/b)| / X³ in the box of radius 2X. -/
def scale (A B C : ℤ) : ℕ :=
  8 * (1 + A.natAbs + B.natAbs + C.natAbs)

/-- The lower bound from prime pairs after discarding repeated roots
and allowing for the torsion subgroup. -/
def countBound (P Q : Finset ℕ) (t : ℕ) : ℕ :=
  (P.card * Q.card - 81*(P.card + Q.card)) / 4 - t

end TruthMines.Results.FesenkoCentralZeros
