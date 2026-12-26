module

public import TruthMines.Results.SparseMahler.Statement
import TruthMines.Results.SparseMahler.General

/-!
# Solution for the Singly Exponential Mahler Gap for General Sparse Polynomials
-/

namespace TruthMines.Results.SparseMahler

public theorem sparse_mahler_general : Claim.sparse_mahler_general :=
  fun h => sparse_mahler_general_proof h

end TruthMines.Results.SparseMahler
