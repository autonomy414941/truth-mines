import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalPrimary_symm_RLRLLL_ok :
    checkFastSymmBlockBatch 4728 vigesimalPrimarySepByA [(15, 2), (15, 3), (15, 4), (15, 5)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
