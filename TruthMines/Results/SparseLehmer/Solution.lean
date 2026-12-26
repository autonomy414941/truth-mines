module

public import TruthMines.Results.SparseLehmer.Statement
import TruthMines.Results.SparseLehmer.Mahler

/-!
# Solution for the Inverse-Cubic Mahler Gap for Sparse Irreducible Polynomials
-/

namespace TruthMines.Results.SparseLehmer

public theorem sparse_mahler_gap : Claim.sparse_mahler_gap :=
  fun hm hi h => sparse_mahler_gap_proof hm hi h

end TruthMines.Results.SparseLehmer
