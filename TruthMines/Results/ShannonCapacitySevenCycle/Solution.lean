module

public import TruthMines.Results.ShannonCapacitySevenCycle.Statement
import TruthMines.Results.ShannonCapacitySevenCycle.MainTheorem

/-!
# Solution for the Seven-Cycle Shannon Capacity Cross-Decomposition Lower Bound

Proves both settled `Claim.*` theorems declared in
`TruthMines.Results.ShannonCapacitySevenCycle.Statement` from the pure-kernel
`700`-coordinate cross-decomposition DAG certificate reduction in `MainTheorem`.
-/

set_option autoImplicit false

namespace TruthMines.Results.ShannonCapacitySevenCycle

/-- Proof of `Claim.exists_sevenCycle_sevenHundred_indepSet`. -/
public theorem exists_sevenCycle_sevenHundred_indepSet :
    Claim.exists_sevenCycle_sevenHundred_indepSet :=
  TruthMines.ShannonCapacitySevenCycle.exists_sevenCycle_sevenHundred_indepSet

/-- Proof of `Claim.shannonCapacity_sevenCycle_gt_crossDecomposition`. -/
public theorem shannonCapacity_sevenCycle_gt_crossDecomposition :
    Claim.shannonCapacity_sevenCycle_gt_crossDecomposition :=
  TruthMines.ShannonCapacitySevenCycle.shannonCapacity_sevenCycle_gt_crossDecomposition

end TruthMines.Results.ShannonCapacitySevenCycle
