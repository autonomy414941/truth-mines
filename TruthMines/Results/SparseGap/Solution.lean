module

public import TruthMines.Results.SparseGap.Statement
import TruthMines.Results.SparseGap.Polynomial

/-!
# Solution for the Inverse-Sixth-Power Mahler Gap for General Sparse Polynomials
-/

namespace TruthMines.Results.SparseGap

public theorem sparse_polynomial_gap : Claim.sparse_polynomial_gap :=
  fun h => sparse_polynomial_gap_proof h

end TruthMines.Results.SparseGap
