module

public import TruthMines.Results.MahlerCount.Statement
import TruthMines.Results.MahlerCount.Subexponential

/-!
# Solution for Counting Integer Polynomials of Bounded Mahler Measure
-/

namespace TruthMines.Results.MahlerCount

public theorem subexponential : Claim.subexponential :=
  fun T hT ε he => subexponential_proof T hT ε he

public theorem subexponential_upTo : Claim.subexponential_upTo :=
  fun T hT ε he => subexponential_upTo_proof T hT ε he

end TruthMines.Results.MahlerCount
