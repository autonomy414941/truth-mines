module

public import TruthMines.Results.ThreeAdic.Statement
import TruthMines.Results.ThreeAdic.Separation

/-!
# Solutions for Strict Separation of the Three Height Infima at p = 3
-/

namespace TruthMines.Results.ThreeAdic

public theorem separation_bounds : Claim.separation_bounds :=
  separation_bounds_proof

public theorem totally_padic_separation : Claim.totally_padic_separation :=
  totally_padic_separation_proof

end TruthMines.Results.ThreeAdic
