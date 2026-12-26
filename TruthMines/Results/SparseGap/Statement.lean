module

public import Mathlib.NumberTheory.MahlerMeasure

/-!
# Statement for the Inverse-Sixth-Power Mahler Gap for General Sparse Polynomials
-/

@[expose] public noncomputable section

namespace TruthMines.Results.SparseGap

open Polynomial Finset

/-- Every integer polynomial of Mahler measure greater than one is separated
from one by an inverse polynomial in its number of nonzero coefficients. -/
def Claim.sparse_polynomial_gap : Prop :=
  ∀ {P : ℤ[X]}, 1 < (P.map (Int.castRingHom ℂ)).mahlerMeasure →
    1 + 1 / (10^19 * (#P.support : ℝ)^6) ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure

end TruthMines.Results.SparseGap
