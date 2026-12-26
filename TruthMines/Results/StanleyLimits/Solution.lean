module

public import TruthMines.Results.StanleyLimits.Statement
import TruthMines.Results.StanleyLimits.Eventual

/-!
# Solutions for Limiting Stanley Depths from Compact Faces
-/

namespace TruthMines.Results.StanleyLimits

public theorem lower_all : Claim.lower_all :=
  fun {_ _ _} hG {_} hd {_} ha => lower_all_proof hG hd ha

public theorem eventual_depths : Claim.eventual_depths :=
  fun G hG h₀ => eventual_depths_proof G hG h₀

end TruthMines.Results.StanleyLimits
