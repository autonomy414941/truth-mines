module

public import Mathlib.NumberTheory.MahlerMeasure

/-!
# Statement for the Inverse-Cubic Mahler Gap for Sparse Irreducible Polynomials
-/

@[expose] public noncomputable section

namespace TruthMines.Results.SparseLehmer

open Polynomial Finset

/-- **Sparse Mahler gap.** For monic irreducible `P` of measure larger than
one, the gap is bounded below by the inverse cube of its number of terms,
uniformly over degrees and coefficient heights. -/
def Claim.sparse_mahler_gap : Prop :=
  ∀ {P : ℤ[X]}, P.Monic → Irreducible P →
    1 < (P.map (Int.castRingHom ℂ)).mahlerMeasure →
    1 + 1 / (10 ^ 17 * (#P.support : ℝ) ^ 3) ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure

end TruthMines.Results.SparseLehmer
