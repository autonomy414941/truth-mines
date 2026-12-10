import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem trigesimalPrimary_symm_LRL_ok :
    checkFastSymmBlockBatch 1229 trigesimalPrimarySepByA [(3, 0), (3, 1), (3, 2)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
