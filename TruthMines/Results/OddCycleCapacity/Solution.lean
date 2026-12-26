module

public import TruthMines.Results.OddCycleCapacity.Statement
import TruthMines.Results.OddCycleCapacity.Main

/-!
# Solutions for Odd-Cycle Complement Shannon Capacity Excess
-/

namespace TruthMines.Results.OddCycleCapacity

public theorem capacity_lower : Claim.capacity_lower :=
  fun hk => capacity_lower_proof hk

public theorem capacity_comparison : Claim.capacity_comparison :=
  fun hk => capacity_comparison_proof hk

end TruthMines.Results.OddCycleCapacity
