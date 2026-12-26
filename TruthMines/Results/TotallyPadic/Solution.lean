module

public import TruthMines.Results.TotallyPadic.Statement
import TruthMines.Results.TotallyPadic.Asymptotic

/-!
# Solutions for Sharp Large-Prime Height Asymptotics over Totally p-adic Fields
-/

namespace TruthMines.Results.TotallyPadic

public theorem extrema_bounds : Claim.extrema_bounds :=
  fun p {_} hn => extrema_bounds_proof p hn

public theorem relative_height_asymptotic : Claim.relative_height_asymptotic :=
  fun n hn hsmall => relative_height_asymptotic_proof n hn hsmall

end TruthMines.Results.TotallyPadic
