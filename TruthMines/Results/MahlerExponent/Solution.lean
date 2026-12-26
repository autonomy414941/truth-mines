module

public import TruthMines.Results.MahlerExponent.Statement
import TruthMines.Results.MahlerExponent.Exponent

/-!
# Solution for the Growth Exponent of Bounded Mahler Measure Polynomials
-/

namespace TruthMines.Results.MahlerExponent

public theorem growth_exponent : Claim.growth_exponent :=
  fun T hT => growth_exponent_proof T hT

public theorem level_exponent : Claim.level_exponent :=
  fun m hm => level_exponent_proof m hm

end TruthMines.Results.MahlerExponent
