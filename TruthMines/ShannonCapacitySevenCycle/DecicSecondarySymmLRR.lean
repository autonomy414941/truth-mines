import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.DecicSecondaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem decicSecondary_symm_LRR_ok :
    checkFastSymmBlockBatch 1309 decicSecondarySepByA [(3, 3), (4, 0), (4, 1)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
