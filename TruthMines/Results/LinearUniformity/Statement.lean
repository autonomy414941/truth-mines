module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Statements for Superlinear Codimension in Linear Uniformity (Green's Problem 89)

Declares `F`, `Cube`, `density`, `Claim.superlinear`, and
`Claim.density_superlinear`.
-/

@[expose] public section

open Filter Module Finset
open scoped Classical Topology

noncomputable section

namespace TruthMines.Results.LinearUniformity

abbrev F := ZMod 2
abbrev Cube (n : ℕ) := Fin n → F

def density {n : ℕ} (A : Set (Cube n)) (V : Submodule F (Cube n)) : ℝ :=
  (∑ x : V, if (x : Cube n) ∈ A then (1 : ℝ) else 0) / Nat.card V

/-- A nonzero binary linear form tests the deviation of the density on its
kernel from the density on the subspace. The sum is left unnormalized. -/
def Claim.superlinear : Prop :=
  ∀ (C : ℕ),
    ∀ᶠ T : ℕ in atTop, ∃ (n : ℕ) (A : Set (Fin n → F)),
      ∀ V : Submodule F (Fin n → F), n ≤ finrank F V + C * T →
        ∃ φ : V →ₗ[F] F, φ ≠ 0 ∧
          (Nat.card V : ℝ) / T <
            |∑ x : V, if (x : Fin n → F) ∈ A then
              (if φ x = 0 then (1 : ℝ) else -1) else 0|

/-- For every positive `C` and every sufficiently small positive `ε` some set
has a density change exceeding `ε` inside every linear restriction of
codimension at most `C / ε`. -/
def Claim.density_superlinear : Prop :=
  ∀ (C : ℝ), 0 < C →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ (n : ℕ) (A : Set (Cube n)),
      ∀ V : Submodule F (Cube n), ((n - finrank F V : ℕ) : ℝ) ≤ C / ε →
        ∃ W ≤ V, finrank F W + 1 = finrank F V ∧ ε < |density A W - density A V|

end TruthMines.Results.LinearUniformity
