module

public import TruthMines.Results.FiniteSums.Statement
import TruthMines.Results.FiniteSums.Theorem

/-!
# Solutions for Dimension-Free Rényi Comparison for Independent Finite Sums
-/

namespace TruthMines.Results.FiniteSums

public theorem dyadic_comparison : Claim.dyadic_comparison :=
  fun {_} _ {_} ps hd hp k => Law.dyadic_comparison ps hd hp k

public theorem entropy_comparison : Claim.entropy_comparison :=
  fun {_} _ {_} {_} ps hd hp k hk ha => Law.entropy_comparison ps hd hp k hk ha

public theorem dimension_free : Claim.dimension_free :=
  fun {_} {_} ha hd => Law.dimension_free ha hd

end TruthMines.Results.FiniteSums
