module

public import TruthMines.Results.CubicSurfaces.Statement
import TruthMines.Results.CubicSurfaces.TaxicabBound

/-!
# Proofs for Rational Points off the Lines on Smooth Cubic Surfaces
-/

namespace TruthMines.Results.CubicSurfaces

public theorem manin_upper : Claim.manin_upper :=
  @manin_upper_proof

public theorem equal_sums_of_cubes : Claim.equal_sums_of_cubes :=
  @equal_sums_of_cubes_proof

end TruthMines.Results.CubicSurfaces
