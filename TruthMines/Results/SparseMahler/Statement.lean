module

public import Mathlib.NumberTheory.MahlerMeasure

/-!
# Statement for the Singly Exponential Mahler Gap for General Sparse Polynomials
-/

@[expose] public noncomputable section

namespace TruthMines.Results.SparseMahler

open Polynomial Finset

/-- A Mahler measure gap in terms of the number of nonzero coefficients.
Arbitrary integer polynomials, including those with cyclotomic factors,
multiple roots and zero constant coefficient, are allowed. -/
def Claim.sparse_mahler_general : Prop :=
  ∀ {P : ℤ[X]}, 1 < (P.map (Int.castRingHom ℂ)).mahlerMeasure →
    1 + 1 / (2 : ℝ) ^ (32768 * (#P.support) ^ 4) ≤
      (P.map (Int.castRingHom ℂ)).mahlerMeasure

end TruthMines.Results.SparseMahler
