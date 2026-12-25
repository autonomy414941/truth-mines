module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Analysis.Real.Sqrt

/-!
# Statement: Simultaneous Hamming balance in arbitrary binary bases

States `Claim.simultaneous_balance`: for every `k : ℕ` and `c > 0`, a uniform
positive fraction of the `n`-dimensional binary cube lies within `c * √n` of
distance `n / 2` in `k` arbitrary invertible binary linear coordinate systems.
-/

@[expose] public section

namespace TruthMines.Results.MixedBasisBalance

open Finset Real
open scoped Classical

abbrev F := ZMod 2
abbrev Cube (n : ℕ) := Fin n → F

/-- Hamming distance in the displayed coordinates. -/
def dist {n : ℕ} (x y : Cube n) : ℕ :=
  (Finset.univ.filter fun i => x i ≠ y i).card

/-- No fixed number of translated Hamming balls of radius
`n / 2 - c * √n` in arbitrary separate bases covers the binary cube in large
dimension. Even after including all the antipodal balls, a positive proportion
is missed. The bases and centers can depend on the dimension. -/
def Claim.simultaneous_balance : Prop :=
  ∀ (k : ℕ) (c : ℝ), 0 < c →
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n ≥ N,
      ∀ (L : Fin k → Cube n ≃ₗ[ZMod 2] Cube n) (b : Fin k → Cube n),
        δ * (Fintype.card (Cube n) : ℝ) ≤
          ((Finset.univ.filter fun x : Cube n =>
            ∀ i, |(dist (L i x) (b i) : ℝ) - n / 2| < c * Real.sqrt n).card : ℝ)

end TruthMines.Results.MixedBasisBalance
