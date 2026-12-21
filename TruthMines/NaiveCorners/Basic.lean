module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Order.BigOperators.Expect

/-! # Popular differences for naive corners in finite groups -/
@[expose] public section

noncomputable section
namespace TruthMines.NaiveCorners

open scoped BigOperators

variable {G : Type*} [Group G] [Fintype G]

/-- Every nonzero subrepresentation of the mean-zero complex regular representation
has dimension at least `D`. Equivalently, all nontrivial irreducibles have dimension at
least `D`, since each occurs in the regular representation. -/
def Quasirandom (G : Type*) [Group G] [Fintype G] (D : ℕ) : Prop :=
  ∀ W : Submodule ℂ (EuclideanSpace ℂ G), W ≠ ⊥ →
    (∀ v ∈ W, ∑ x, v x = 0) →
    (∀ g : G, ∀ v ∈ W, (WithLp.toLp 2 (fun x => v (g * x))) ∈ W) →
      D ≤ Module.finrank ℂ W

/-- Proportion of base points giving a naive corner with step `g`. -/
def corners [DecidableEq G] (A : Finset (G × G)) (g : G) : ℝ :=
  𝔼 x, 𝔼 y, if (x,y) ∈ A ∧ (g*x,y) ∈ A ∧ (x,g*y) ∈ A then 1 else 0

/-- Density in the square, with uniform probability normalization. -/
def density (A : Finset (G × G)) : ℝ := A.card / (Fintype.card G : ℝ)^2

end TruthMines.NaiveCorners
