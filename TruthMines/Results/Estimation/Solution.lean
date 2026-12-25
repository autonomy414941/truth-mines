module

public import TruthMines.Results.Estimation.Statement
import TruthMines.Results.Estimation.Mitter

namespace TruthMines.Results.Estimation

public theorem solvable_of_affine_test.{u, v} :
    Claim.solvable_of_affine_test.{u, v} :=
  fun L hL h _ ha ht => solvable_of_affine_test_proof L hL h ha ht

public theorem affine_of_test.{u, v} :
    Claim.affine_of_test.{u, v} :=
  fun L hL h _ ha ht g hg => affine_of_test_proof L hL h ha ht g hg

public theorem mitter_of_levine.{u, v} :
    Claim.mitter_of_levine.{u, v} :=
  fun f h _ ha hl g hg => mitter_of_levine_proof f h ha hl g hg

end TruthMines.Results.Estimation
