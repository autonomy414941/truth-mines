module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# A polyaffine support along an entire flat row slice

A two-by-two real matrix is used without change of coordinates. No regularity of
the finite integrand and no homogeneity or isotropy is assumed. The two row
domains are independent open convex sets; the second row need not be free to
range over the full plane.
-/

@[expose] public noncomputable section
namespace TruthMines.Results.MorreyFlatRowSupport

abbrev Row := Fin 2 → ℝ
abbrev Mat₂ := Matrix (Fin 2) (Fin 2) ℝ

/-- Ordinary rank-one convexity restricted to the specified matrix domain:
on the line through each pair at rank at most one, take genuine convex
combinations of their function values. For square two-by-two differences,
singularity is equivalent to rank at most one. -/
def RankOneConvexOn (S : Set Mat₂) (F : Mat₂ → ℝ) : Prop :=
  ∀ A ∈ S, ∀ B ∈ S, (A - B).det = 0 →
    ∀ t ∈ Set.Icc (0 : ℝ) 1, F ((1 - t) • A + t • B) ≤ (1 - t) * F A + t * F B

/-- Matrices whose first and second rows vary in the specified sets. -/
def rowCylinder (P K : Set Row) : Set Mat₂ := {A | A 0 ∈ P ∧ A 1 ∈ K}

/-- Matrix with prescribed rows. -/
def rows (p q : Row) : Mat₂ := fun i j => if i = 0 then p j else q j

namespace Claim

/-- One polyaffine minorant simultaneously touches the entire affine slice;
the row domains may be arbitrary nonempty open convex sets. -/
def flatRowPolyaffineSupport : Prop :=
  ∀ (P K : Set Row) (F : Mat₂ → ℝ) (p₀ : Row) (c : ℝ) (b : Row →ₗ[ℝ] ℝ),
    IsOpen P → Convex ℝ P → p₀ ∈ P → IsOpen K → Convex ℝ K → K.Nonempty →
    RankOneConvexOn (rowCylinder P K) F →
    (∀ q ∈ K, F (rows p₀ q) = c + b q) →
    ∃ (a : Row →ₗ[ℝ] ℝ) (d : ℝ), ∀ p ∈ P, ∀ q ∈ K,
      c + b q + a (p - p₀) + d * (rows (p - p₀) q).det ≤ F (rows p q)

end Claim
end TruthMines.Results.MorreyFlatRowSupport
end
