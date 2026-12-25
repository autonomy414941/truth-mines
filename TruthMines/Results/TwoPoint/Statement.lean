module

public import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Statements for Projections of Remainders of Two-Point Sets

Declares two-point sets in the plane (`IsTwoPoint`), slope projections (`Projection.level`),
1-dimensional Hausdorff measure (`Projection.length`), and the two main claims
(`Claim.no_sigmaFinite_core`, `Claim.no_sigmaFinite_twoPoint`).
-/

@[expose] public noncomputable section

open scoped ENNReal
open Set MeasureTheory

namespace TruthMines.Results.TwoPoint

abbrev Plane := ℝ × ℝ

def AtMostTwo {α : Type*} (E : Set α) (f : α → ℝ) :=
  ∀ s ∈ E, ∀ t ∈ E, ∀ u ∈ E, f s = f t → f s = f u → s = t ∨ s = u ∨ t = u

def Twice {α : Type*} (E : Set α) (f : α → ℝ) (b : ℝ) :=
  ∃ s ∈ E, ∃ t ∈ E, s ≠ t ∧ f s = b ∧ f t = b

def proj (a b : ℝ) (p : Plane) := a * p.1 + b * p.2

def Sparse (S : Set Plane) :=
  ∀ a b, a ≠ 0 ∨ b ≠ 0 → AtMostTwo S (proj a b)

/-- Exactly two points on every real affine line. -/
def IsTwoPoint (S : Set Plane) :=
  Sparse S ∧ ∀ a b, a ≠ 0 ∨ b ≠ 0 → ∀ c, Twice S (proj a b) c

namespace Projection

def level (m : ℝ) (p : Plane) := p.2 - m * p.1

abbrev length : Measure Plane := μH[1]

end Projection

/-- For any two-point set, regardless of measurability, and any fixed
σ-finite Borel part, for almost every slope the omitted points project to
a set of positive outer length. -/
def Claim.no_sigmaFinite_core : Prop :=
  ∀ {S E : Set Plane}, IsTwoPoint S → MeasurableSet E → E ⊆ S →
    [SigmaFinite (Projection.length.restrict E)] →
    ∀ᵐ m : ℝ, 0 < volume (Projection.level m '' (S \ E))

/-- Any Borel set meeting each line in exactly two points has non-σ-finite
one-dimensional Hausdorff measure. -/
def Claim.no_sigmaFinite_twoPoint : Prop :=
  ∀ {S : Set Plane}, IsTwoPoint S → MeasurableSet S →
    ¬ SigmaFinite ((μH[1] : Measure Plane).restrict S)

end TruthMines.Results.TwoPoint
