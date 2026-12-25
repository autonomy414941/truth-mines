module

public import TruthMines.Core.Algebra.TensorStrength
public import TruthMines.Core.FieldTheory.InseparableGeneration
public import TruthMines.Results.InseparableSlice.Statement

/-!
# Statements for Characteristic-Two Classification of Trilinear Slice-Rank Stability
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.SliceBoundary

open TruthMines.Results.InseparableSlice
  TruthMines.Core.Algebra.TensorStrength
  TruthMines.Core.FieldTheory.InseparableGeneration

noncomputable section

/-- A single comparison constant for all finite cubic formats over `K`. -/
def Stable (K : Type) [Field K] : Prop :=
  ∃ C : ℕ, ∀ (ι : Type) [Fintype ι] (T : Table ι K),
    sliceRank T ≤ C * sliceRank (changeField T : Table ι (AlgebraicClosure K))

def Claim.uniform : Prop :=
  ∀ {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] {ι : Type} [Fintype ι]
    (b : List K), Generates p b → ∀ (T : Table ι K),
      sliceRank T ≤ 3 ^ (b.length + 1) * sliceRank (changeField T : Table ι (AlgebraicClosure K))

def Claim.failure : Prop :=
  ∀ {K : Type} [Field K] [CharP K 2],
    (¬ ∃ b : List K, Generates 2 b) → ∀ (C : ℕ),
      ∃ (n : ℕ) (T : Table (Word n) K),
        C * sliceRank (changeField T : Table (Word n) (AlgebraicClosure K)) < sliceRank T

/-- A field of characteristic two has a uniform trilinear slice-rank
comparison with its algebraic closure if and only if a finite list
generates the field over its squares. -/
def Claim.classification : Prop :=
  ∀ (K : Type) [Field K] [CharP K 2],
    Stable K ↔ ∃ b : List K, Generates 2 b

end

end TruthMines.Results.SliceBoundary
