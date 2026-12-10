import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.DecicSecondaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem decicSecondary_symm_RLL_ok :
    checkFastSymmBlockBatch 1309 decicSecondarySepByA [(4, 2), (4, 3), (4, 4)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
