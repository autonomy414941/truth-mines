module

public import TruthMines.Results.LowComplexityNumbers.Statement
import TruthMines.Results.LowComplexityNumbers.Main

/-!
# Solution: Joint algebraic independence for arbitrary irrational low-complexity expansions
-/

noncomputable section

namespace TruthMines.Results.LowComplexityNumbers

open TruthMines.LowComplexityNumbers

public theorem joint : Claim.joint :=
  fun ha hi hx hw => TruthMines.LowComplexityNumbers.joint ha hi hx hw

public theorem over_product_field : Claim.over_product_field :=
  fun hK ha hi hx hw => TruthMines.LowComplexityNumbers.over_product_field hK ha hi hx hw

public theorem over_periods : Claim.over_periods :=
  fun ha hi hx hw => TruthMines.LowComplexityNumbers.over_periods ha hi hx hw

public theorem over_e_values : Claim.over_e_values :=
  fun ha hi hx hw => TruthMines.LowComplexityNumbers.over_e_values ha hi hx hw

end TruthMines.Results.LowComplexityNumbers
