module

public import TruthMines.Core.Algebra.SliceRank
public import TruthMines.Results.CyclicCover.Statement
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Statements for the Sharp Slice-Rank Loss under Scalar Extension
-/

@[expose] public noncomputable section

namespace TruthMines.Results.SharpSlice

open Module TruthMines.Core.Algebra.SliceRank

/-- The same order-`d` scalar tensor works for algebraically closed extensions
and for all finite extensions of degree divisible by `L`. -/
def Claim.examples : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] {d n L : ℕ} [NeZero d], L = d * n → 2 ≤ d → 0 < n →
    ∃ T : (Fin d → CyclicCover.Input L) → F,
      L ^ 2 ≤ d * L + sliceRank T ∧
      (∀ (E : Type) [Field E] [Algebra F E] [IsAlgClosed E],
        sliceRank (change E T) ≤ L * (2 * n + 1)) ∧
      (∀ (E : Type) [Field E] [Algebra F E] [Finite E],
        L ∣ finrank F E → sliceRank (change E T) ≤ L * (2 * n + 1))

/-- No smaller nonnegative real constant than `d/2` works, even for one
prescribed finite field `F` and one prescribed algebraic closure. -/
def Claim.sharp : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (E : Type) [Field E] [Algebra F E]
    [IsAlgClosed E] {d : ℕ} [NeZero d], 2 ≤ d → ∀ {c : ℝ}, 0 ≤ c → 2 * c < d →
    ∃ (n : ℕ) (T : (Fin d → CyclicCover.Input (d * n)) → F),
      c * sliceRank (change E T) < sliceRank T

end TruthMines.Results.SharpSlice
