import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.DecicSecondaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem decicSecondary_symm_RRL_ok :
    checkFastSymmBlockBatch 1309 decicSecondarySepByA [(5, 3), (5, 4), (5, 5)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
