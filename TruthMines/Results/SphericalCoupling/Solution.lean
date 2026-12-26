module

public import TruthMines.Results.SphericalCoupling.Statement
import TruthMines.Results.SphericalCoupling.Endpoint

/-!
# Solution: Uniform coupling from oriented spherical slices
-/

noncomputable section

namespace TruthMines.Results.SphericalCoupling

public theorem endpoint.{u} : Claim.endpoint.{u} :=
  TruthMines.SphericalCoupling.endpoint

end TruthMines.Results.SphericalCoupling
