import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem trigesimalPrimary_symm_LRR_ok :
    checkFastSymmBlockBatch 1229 trigesimalPrimarySepByA [(3, 3), (4, 0), (4, 1)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
