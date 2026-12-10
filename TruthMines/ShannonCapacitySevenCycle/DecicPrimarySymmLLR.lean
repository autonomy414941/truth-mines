import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.DecicPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem decicPrimary_symm_LLR_ok :
    checkFastSymmBlockBatch 1295 decicPrimarySepByA [(2, 0), (2, 1), (2, 2)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
