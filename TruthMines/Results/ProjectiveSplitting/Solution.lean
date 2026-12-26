module

public import TruthMines.Results.ProjectiveSplitting.Statement
import TruthMines.Results.ProjectiveSplitting.Bound

/-!
# Solutions for Uniform Upper Bounds on Totally p-adic Algebraic Numbers
-/

namespace TruthMines.Results.ProjectiveSplitting

public theorem projective_height_bound : Claim.projective_height_bound :=
  fun p => projective_height_bound_proof p

end TruthMines.Results.ProjectiveSplitting
