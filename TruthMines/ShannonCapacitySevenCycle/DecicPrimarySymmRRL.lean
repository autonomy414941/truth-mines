import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.DecicPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem decicPrimary_symm_RRL_ok :
    checkFastSymmBlockBatch 1295 decicPrimarySepByA [(5, 3), (5, 4), (5, 5)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
