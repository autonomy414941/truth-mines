import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.DecicPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem decicPrimary_symm_RLL_ok :
    checkFastSymmBlockBatch 1295 decicPrimarySepByA [(4, 2), (4, 3), (4, 4)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
