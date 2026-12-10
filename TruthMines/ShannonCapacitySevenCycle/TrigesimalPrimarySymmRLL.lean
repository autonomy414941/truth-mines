import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem trigesimalPrimary_symm_RLL_ok :
    checkFastSymmBlockBatch 1229 trigesimalPrimarySepByA [(4, 2), (4, 3), (4, 4)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
