module

public import TruthMines.Results.RuskaiAudenaert.Statement
import TruthMines.Results.RuskaiAudenaert.Decomposition

/-!
# Solutions for Equal-Weight Low-Rank Channel Decompositions (Ruskai–Audenaert)
-/

namespace TruthMines.Results.RuskaiAudenaert

public theorem dyadic_decomposition : Claim.dyadic_decomposition :=
  fun hm hp ht k h => dyadic_decomposition_proof hm hp ht k h

public theorem linear_equal_weight_bound : Claim.linear_equal_weight_bound :=
  fun hm hp ht => linear_equal_weight_bound_proof hm hp ht

end TruthMines.Results.RuskaiAudenaert
