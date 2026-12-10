import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.DecicPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem decicPrimary_symm_LRR_ok :
    checkFastSymmBlockBatch 1295 decicPrimarySepByA [(3, 3), (4, 0), (4, 1)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
