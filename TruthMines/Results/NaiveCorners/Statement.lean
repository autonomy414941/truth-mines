module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Statements for Popular Differences for Naive Corners in Finite Groups

Declares `Quasirandom`, `corners`, `density`, `Claim.syndetic_bound`, and
`Claim.popular_naive_corners_syndetic` (resolving Austin's Question 1 for
all finite groups with polynomial covering bounds).
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.NaiveCorners

open scoped BigOperators

/-- Every nonzero subrepresentation of the mean-zero complex regular representation
has dimension at least `D`. Equivalently, all nontrivial irreducibles have dimension at
least `D`, since each occurs in the regular representation. -/
def Quasirandom (G : Type*) [Group G] [Fintype G] (D : ℕ) : Prop :=
  ∀ W : Submodule ℂ (EuclideanSpace ℂ G), W ≠ ⊥ →
    (∀ v ∈ W, ∑ x, v x = 0) →
    (∀ g : G, ∀ v ∈ W, (WithLp.toLp 2 (fun x => v (g * x))) ∈ W) →
      D ≤ Module.finrank ℂ W

/-- Proportion of base points giving a naive corner with step `g`. -/
def corners {G : Type*} [Group G] [Fintype G] [DecidableEq G] (A : Finset (G × G)) (g : G) : ℝ :=
  𝔼 x, 𝔼 y, if (x, y) ∈ A ∧ (g * x, y) ∈ A ∧ (x, g * y) ∈ A then 1 else 0

/-- Density in the square, with uniform probability normalization. -/
def density {G : Type*} [Group G] [Fintype G] (A : Finset (G × G)) : ℝ :=
  A.card / (Fintype.card G : ℝ) ^ 2

/-- Explicit parameters. The covering set has size at most `n³` as soon as the
quasirandomness is at least `n ≥ 5 (2 / ε)⁸`. -/
def Claim.syndetic_bound.{u} : Prop :=
  ∀ {G : Type u} [Group G] [Fintype G] {n : ℕ} [NeZero n] [DecidableEq G],
    Quasirandom G n → ∀ (A : Finset (G × G)) {ε : ℝ}, 0 < ε → 5 / (n : ℝ) ≤ (ε / 2) ^ 8 →
    ∃ H : Finset G, H.card ≤ n ^ 3 ∧ ∀ g : G, ∃ h ∈ H,
      density A ^ 3 - ε ≤ corners A (h * g)

/-- The good steps of Austin's Theorem B are uniformly left-syndetic.
For every `g`, one of the tested steps `h * g` is good, so the left translates
of the good set by the inverses of members of `H` cover the group. -/
def Claim.popular_naive_corners_syndetic.{u} : Prop :=
  ∀ (ε : ℝ), 0 < ε →
    ∃ D K : ℕ, ∀ (G : Type u) [Group G] [Fintype G] [DecidableEq G],
      Quasirandom G D → ∀ A : Finset (G × G), ∃ H : Finset G, H.card ≤ K ∧
        ∀ g : G, ∃ h ∈ H, density A ^ 3 - ε ≤ corners A (h * g)

end TruthMines.Results.NaiveCorners
