module

public import TruthMines.Results.CuspidalDensity.Statement
import TruthMines.Results.CuspidalDensity.Lengths

/-! # Uniform zero density for families with positive semidefinite Euler logarithms -/

namespace TruthMines.Results.CuspidalDensity

public theorem cuspidalDensity : Claim.cuspidalDensity := uniform_density

end TruthMines.Results.CuspidalDensity
