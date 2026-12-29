module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Geometry.Local

/-!
# Statement: The Subspace Theorem for values of rational Taylor exponential sums

Specification for the Archimedean Subspace Theorem, `IntegerProduct` interface,
and membership of rational exponentials and symmetric pairs in `exponentialField`.
-/

@[expose] public section
noncomputable section

namespace TruthMines.ExponentialSubspace

open Finset

/-- The generating values. The nth derivative at zero must be rational
for every n, including n = 0. -/
def exponentialValues : Set ℂ :=
  {x | ∃ (s : Finset ℂ) (c : s → ℂ),
    (∀ n : ℕ, ∃ q : ℚ, (q : ℂ) = ∑ z : s, c z * z.val ^ n) ∧
    x = ∑ z : s, c z * Complex.exp z.val}

/-- The field of rational expressions in the generating values. -/
def exponentialField : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ exponentialValues

/-- The subring of rational integers inside `ℚ`. -/
def integers : Subring ℚ := (Int.castRingHom ℚ).range

end TruthMines.ExponentialSubspace

namespace TruthMines.Results.ExponentialSubspace

open Matrix
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods
open TruthMines.ExponentialSubspace

def Claim.subspace_theorem : Prop :=
  ∀ {ι : Type} [Fintype ι] {M : Matrix ι ι ℂ},
    2 ≤ Fintype.card ι → LinearIndependent ℂ M.row →
    (∀ i j, M i j ∈ exponentialField) →
    ∀ {ε : ℝ}, 0 < ε →
    ∃ W : Finset (Submodule ℚ (ι → ℚ)), (∀ w ∈ W, w ≠ ⊤) ∧
      ∀ x : ι → ℤ, x ≠ 0 → (∏ i, ‖(M *ᵥ fun j => x j) i‖) ≤ ‖x‖ ^ (-ε) →
        ∃ w ∈ W, (fun j => (x j : ℚ)) ∈ w

def Claim.integerProduct : Prop :=
  IntegerProduct ∅ exponentialField (P := fun _ => ℚ) (fun _ => ⊥)

def Claim.exp_rat_mem : Prop :=
  ∀ q : ℚ, Complex.exp (q : ℂ) ∈ exponentialField

def Claim.symmetric_pair_mem : Prop :=
  ∀ {z : ℂ} {q : ℚ}, z ^ 2 = (q : ℂ) →
    (Complex.exp z + Complex.exp (-z)) / 2 ∈ exponentialField

end TruthMines.Results.ExponentialSubspace
