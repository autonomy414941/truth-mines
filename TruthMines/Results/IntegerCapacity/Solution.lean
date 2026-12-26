module

public import TruthMines.Results.IntegerCapacity.Statement
import TruthMines.Results.IntegerCapacity.Growth
import TruthMines.Results.IntegerCapacity.Classification

/-!
# Solutions for Strict Growth of Fraction-Graph Capacity Above Every Integer
-/

namespace TruthMines.Results.IntegerCapacity

public theorem code : Claim.code :=
  fun hk hq h => code_proof hk hq h

public theorem strict_growth : Claim.strict_growth :=
  fun hk hq h => strict_growth_proof hk hq h

public theorem strict_iff : Claim.strict_iff :=
  fun hq hp => strict_iff_proof hq hp

end TruthMines.Results.IntegerCapacity
