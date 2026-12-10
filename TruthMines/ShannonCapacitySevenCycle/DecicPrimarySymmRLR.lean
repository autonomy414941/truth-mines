import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.DecicPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem decicPrimary_symm_RLR_ok :
    checkFastSymmBlockBatch 1295 decicPrimarySepByA [(5, 0), (5, 1), (5, 2)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
